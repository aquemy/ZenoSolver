"""The price bound (Proposition 3.8 of doc/theory/exact-front.md), computed and verified as a checker would.

At a level M, prices mu >= 0 on the flights and a denominator q >= 1 give the weights
w(a, b) = q c(b) - mu(a, b). If V is a walk bound for w up to M and rho a route bound for mu, every
feasible plan of makespan at most M costs at least ceil((p V(M, C_G) + t rho(C_G)) / q)
(`Feasible.price_bound_ceil`). Here, at every level:

1. real prices mu are the duals of the coupling rows (passengers <= planes on every flight) of the LP
   that keeps the planes' walks in time and the passengers untimed (GLOP); at a level where no plan
   exists, of the same LP with a slack on every coupling row and the slacks as the objective;
2. for a common denominator q, the integer prices round(q mu); V by dynamic programming over time,
   with Bellman-Ford rounds inside a time layer for the flights of duration 0, and rho by Bellman-Ford;
3. every inequality of `Network.IsWalkBound` and `Network.IsRouteBound` is VERIFIED in integers by a
   separate function, on all the flights of the Lean network (every ordered pair of locations but the
   two hubs, self-loops `dc i i` included); a failed verification stops the run;
4. the bound is compared with the least cost of a plan of makespan at most M (flowplan.py, CP-SAT). A
   bound above it, or an infeasibility certificate at a level where a plan exists, stops the run.

The denominators tried are QS, in order, until the bound reaches the LP value rounded up. Every bound
computed on the way is compared with the true cost. For instances under (T), the same is done on the
least table that (T) allows, max(|d_i - d_j|, |dbar_i - dbar_j|) (`Network.triLower`): a bound
verified there holds for every central table under (T) (`Feasible.price_bound_hub2`).

usage: python3 price_bound.py sample <count> <seed> [processes]
           <count> random crossed and <count> random aligned instances (seeded): n in {2, 3}, hub
           durations in 1..5, costs in 1..9, t in 2..4, p in 1..3 (p >= 2 if t >= 3), a symmetric
           central table max(1, triLower) + {0, 1, 2} (so (T) holds); every level from
           ceil(s min_i (d_i + dbar_i) / p) - 2 up to the first level where the least cost is s c_min,
           at most 30 levels
       python3 price_bound.py named [processes]
           Example 5.10, and Proposition 5.7 with the least central table allowed by (A1-NS)
CP-SAT runs with one worker per process. Needs ortools. Exit status 1 on any error.
"""
import math
import os
import random
import sys
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import flowplan as fp  # noqa: E402

QS = (1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 60, 120)
TIME_LIMIT = 300


class CheckError(AssertionError):
    pass


# ---------------------------------------------------------------- the network of the Lean model

def flights(d, db, D):
    """The flights (a, b, duration) of `Network.duration`: 0 = C_I, 1..n central, n+1 = C_G."""
    n = len(d)
    G = n + 1
    out = []
    for i in range(1, n + 1):
        out += [(0, i, d[i - 1]), (i, 0, d[i - 1]), (G, i, db[i - 1]), (i, G, db[i - 1])]
        out += [(i, j, D[i - 1][j - 1]) for j in range(1, n + 1)]
    return out


def tri_lower(d, db):
    """`Network.triLower`: the least central table that (T) allows."""
    n = len(d)
    return [[max(abs(d[i] - d[j]), abs(db[i] - db[j])) for j in range(n)] for i in range(n)]


def sat_T(d, db, D):
    L = tri_lower(d, db)
    return all(L[i][j] <= D[i][j] for i in range(len(d)) for j in range(len(d)))


def land(c, b):
    return c[b - 1] if 1 <= b <= len(c) else 0


# ---------------------------------------------------------------- prices from an LP (GLOP)

def lp_prices(d, db, c, D, t, p, M, feasibility=False):
    """(value, mu) of the LP: p plane units in the time-expanded network from (C_I, 0) to (C_G, M),
    t untimed passenger units from C_I to C_G, passengers <= planes on every flight. With
    feasibility, a slack on every coupling row, no landing cost, and the slacks as objective.
    mu is the dual of the coupling rows, real and >= 0. None if the LP is infeasible."""
    from ortools.linear_solver import pywraplp
    n = len(d)
    G = n + 1
    arcs = {(a, b): dl for (a, b, dl) in flights(d, db, D) if a != b}
    s = pywraplp.Solver.CreateSolver("GLOP")
    inf = s.infinity()
    x = {(a, tau): s.NumVar(0, inf, "") for a, dl in arcs.items() for tau in range(M + 1) if tau + dl <= M}
    wait = {(v, tau): s.NumVar(0, inf, "") for v in range(n + 2) for tau in range(M)}
    z = {a: s.NumVar(0, inf, "") for a in arcs}
    out_x, in_x = {}, {}
    for (a, tau), var in x.items():
        out_x.setdefault((a[0], tau), []).append(var)
        in_x.setdefault((a[1], tau + arcs[a]), []).append(var)
    for v in range(n + 2):
        for tau in range(M + 1):
            out = out_x.get((v, tau), []) + ([wait[v, tau]] if tau < M else [])
            inn = in_x.get((v, tau), []) + ([wait[v, tau - 1]] if tau > 0 else [])
            rhs = p if (v, tau) == (0, 0) else (-p if (v, tau) == (G, M) else 0)
            s.Add(sum(out) - sum(inn) == rhs)
        zout = [z[a] for a in arcs if a[0] == v]
        zin = [z[a] for a in arcs if a[1] == v]
        s.Add(sum(zout) - sum(zin) == (t if v == 0 else -t if v == G else 0))
    slack = {a: s.NumVar(0, inf, "") for a in arcs} if feasibility else {}
    cap = {}
    for a in arcs:
        planes = sum(x[a, tau] for tau in range(M + 1) if (a, tau) in x)
        cap[a] = s.Add(z[a] - planes - (slack[a] if feasibility else 0) <= 0)
    if feasibility:
        s.Minimize(sum(slack.values()))
    else:
        s.Minimize(sum(land(c, a[1]) * var for (a, tau), var in x.items()))
    if s.Solve() != pywraplp.Solver.OPTIMAL:
        return None
    return s.Objective().Value(), {a: max(0.0, -cap[a].dual_value()) for a in arcs}


# ---------------------------------------------------------------- the checker's side, in integers

def walk_dp(n, fl, M, w):
    """V[tau][x], None for top: the least weight of a walk from (C_I, 0) in x at tau. None if a cycle of
    flights of duration 0 has negative weight (then no walk bound exists for these weights)."""
    L = n + 2
    pos = [(a, b, dl) for (a, b, dl) in fl if dl > 0]
    zero = [(a, b) for (a, b, dl) in fl if dl == 0]
    V = []
    for tau in range(M + 1):
        row = list(V[tau - 1]) if tau else [None] * L
        if tau == 0:
            row[0] = 0
        for a, b, dl in pos:
            if dl <= tau and V[tau - dl][a] is not None:
                val = V[tau - dl][a] + w[a, b]
                if row[b] is None or val < row[b]:
                    row[b] = val
        for _ in range(L + 1):
            changed = False
            for a, b in zero:
                if row[a] is not None and (row[b] is None or row[a] + w[a, b] < row[b]):
                    row[b] = row[a] + w[a, b]
                    changed = True
            if not changed:
                break
        else:
            return None
        V.append(row)
    return V


def route_dp(n, fl, mu):
    """rho[x]: the least price of a route of flights from C_I to x (Bellman-Ford; prices are >= 0)."""
    rho = [None] * (n + 2)
    rho[0] = 0
    for _ in range(n + 2):
        for a, b, _dl in fl:
            if rho[a] is not None and (rho[b] is None or rho[a] + mu[a, b] < rho[b]):
                rho[b] = rho[a] + mu[a, b]
    return rho


def le_top(x, y):
    """x <= y in WithTop Z, None being top."""
    return y is None or (x is not None and x <= y)


def verify(n, fl, M, w, V, mu, rho):
    """The hypotheses of `Feasible.price_bound`, checked one inequality at a time."""
    L = n + 2
    assert all(isinstance(m, int) and m >= 0 for m in mu.values()), "prices must be natural numbers"
    if not le_top(V[0][0], 0):
        return False
    for tau in range(M):
        for x in range(L):
            if not le_top(V[tau + 1][x], V[tau][x]):
                return False
    for a, b, dl in fl:
        for tau in range(M + 1 - dl):
            if not le_top(V[tau + dl][b], None if V[tau][a] is None else V[tau][a] + w[a, b]):
                return False
    if any(r is None for r in rho) or rho[0] > 0:
        return False
    return all(rho[b] <= rho[a] + mu[a, b] for a, b, _dl in fl)


def ceil_div(B, q):
    return -((-B) // q)


def certificate(d, db, c, D, t, p, M, mu_real, q, costs=True):
    """Integer prices round(q mu), V and rho by DP, every inequality verified. Returns the cost bound
    ceil((p V(M, C_G) + t rho(C_G)) / q), or 'top' if V(M, C_G) is top; with costs=False (weights -mu,
    Proposition 3.8(b)), the value p V(M, C_G) + t rho(C_G) itself (> 0: no plan of makespan <= M)."""
    n = len(d)
    G = n + 1
    fl = flights(d, db, D)
    mu = {(a, b): (max(0, round(q * mu_real[a, b])) if (a, b) in mu_real else 0) for a, b, _dl in fl}
    w = {(a, b): (q * land(c, b) if costs else 0) - mu[a, b] for a, b, _dl in fl}
    V = walk_dp(n, fl, M, w)
    if V is None:
        return None
    rho = route_dp(n, fl, mu)
    if not verify(n, fl, M, w, V, mu, rho):
        raise CheckError("the DP produced bounds that fail verification")
    if V[M][G] is None:
        return "top"
    B = p * V[M][G] + t * rho[G]
    return ceil_div(B, q) if costs else B


# ---------------------------------------------------------------- comparison

def lemma35(d, db, c, t, p, M):
    """L_e(floor(M/2)) of Lemma 3.5, e = min(d, dbar); None for infinity."""
    n, s, T = len(d), 2 * t - p, M // 2
    e = [min(a, b) for a, b in zip(d, db)]
    INF = math.inf
    Gt = [[0 if m == 0 else INF for _ in range(T + 1)] for m in range(s + 1)]
    for m in range(1, s + 1):
        for cap in range(T + 1):
            Gt[m][cap] = min([c[i] + Gt[m - 1][cap - e[i]] for i in range(n) if e[i] <= cap] or [INF])
    best = [INF] * (s + 1)
    best[0] = 0
    for _ in range(p):
        nxt = [INF] * (s + 1)
        for used in range(s + 1):
            if best[used] < INF:
                for m in range(1, s - used + 1):
                    nxt[used + m] = min(nxt[used + m], best[used] + Gt[m][T])
        best = nxt
    return None if best[s] == INF else best[s]


def level(inst, M, table):
    """The best certified bound at level M on a table (the instance's or the (T)-lower one), the q
    that reached it, and the LP value; for an infeasible level, whether it is certified."""
    d, db, c, t, p = inst["d"], inst["db"], inst["c"], inst["t"], inst["p"]
    lp = lp_prices(d, db, c, table, t, p, M)
    if lp is None:
        lpf = lp_prices(d, db, c, table, t, p, M, feasibility=True)
        if lpf is None:  # the planes alone cannot reach C_G by M: V(M, C_G) = top for any weights
            r = certificate(d, db, c, table, t, p, M, {}, 1, costs=False)
            return dict(feasible_lp=False, certified=(r == "top"), how="top", q=1)
        for q in QS:
            r = certificate(d, db, c, table, t, p, M, lpf[1], q, costs=False)
            if r == "top" or (r is not None and r > 0):
                return dict(feasible_lp=False, certified=True, how="prices", q=q, slack=lpf[0])
        return dict(feasible_lp=False, certified=False, slack=lpf[0])
    value, mu = lp
    target = math.ceil(value - 1e-6)
    tried = []
    for q in QS:
        r = certificate(d, db, c, table, t, p, M, mu, q)
        tried.append((q, r))
        if r not in (None, "top") and r >= target:
            break
    good = [r for _q, r in tried if r not in (None, "top")]
    best = max(good) if good else None
    q_reach = next((q for q, r in tried if r not in (None, "top") and r >= target), None)
    return dict(feasible_lp=True, lp=value, target=target, best=best, q=q_reach, tried=tried)


def run_instance(inst):
    d, db, c, D, t, p = inst["d"], inst["db"], inst["c"], inst["D"], inst["t"], inst["p"]
    s = 2 * t - p
    lowT = tri_lower(d, db) if sat_T(d, db, D) else None
    floor_cost = s * min(c)
    rows = []
    for M in inst["levels"]:
        try:
            r = fp._solve_cpsat(d, db, c, D, t, p, M, TIME_LIMIT, workers=1)
        except RuntimeError:  # CP-SAT did not finish: the level is reported, not compared
            rows.append(dict(M=M, truth="unknown"))
            continue
        truth = None if r is None else r[0]
        row = dict(M=M, truth=truth, L35=lemma35(d, db, c, t, p, M), inst=level(inst, M, D))
        if lowT is not None:
            row["low"] = level(inst, M, lowT)
        for key in ("inst", "low"):
            b = row.get(key)
            if b is None:
                continue
            if b["feasible_lp"]:
                for q, val in b["tried"]:
                    if truth is None:
                        continue
                    if val == "top" or (val is not None and val > truth):
                        raise CheckError(f"{inst['name']} M={M} {key} q={q}: bound {val} above the least cost {truth}")
            elif b["certified"] and truth is not None:
                raise CheckError(f"{inst['name']} M={M} {key}: infeasibility certified but a plan of cost {truth} exists")
            if truth is None and b["feasible_lp"] is True and b["best"] is not None:
                pass  # a finite bound at an infeasible level is sound (no plan to compare with)
        rows.append(row)
        if inst.get("stop_at_floor") and truth == floor_cost:
            break
    return inst, rows


# ---------------------------------------------------------------- instances

def random_instance(rng, family, k):
    while True:
        n = rng.choice((2, 2, 3))
        d = [rng.randint(1, 5) for _ in range(n)]
        db = [rng.randint(1, 5) for _ in range(n)]
        crossed = any(d[i] < d[j] and db[j] < db[i] for i in range(n) for j in range(n))
        if crossed != (family == "crossed"):
            continue
        c = [rng.randint(1, 9) for _ in range(n)]
        t = rng.randint(2, 4)
        p = rng.randint(1 if t == 2 else 2, min(t, 3))  # one plane and t >= 3: CP-SAT is slow
        low = tri_lower(d, db)
        D = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                D[i][j] = D[j][i] = max(1, low[i][j]) + rng.randint(0, 2)
        s = 2 * t - p
        W = -(-(s * min(a + b for a, b in zip(d, db))) // p)
        return dict(name=f"{family}{k}", family=family, d=d, db=db, c=c, D=D, t=t, p=p, W=W,
                    levels=list(range(max(1, W - 2), W + 30)), stop_at_floor=True)


def named_instances():
    ex510 = dict(name="ex510", family="named", d=[1, 3], db=[3, 1], c=[6, 1], D=[[0, 2], [2, 0]], t=3, p=2,
                 W=8, levels=list(range(5, 14)), stop_at_floor=False)
    d, db = [3, 19], [3, 11]
    D = [[min(d[i] + d[j], db[i] + db[j]) for j in range(2)] for i in range(2)]  # least table under (A1-NS)
    p57 = dict(name="prop57", family="named", d=d, db=db, c=[5, 1], D=D, t=7, p=4, W=15,
               levels=list(range(13, 200)), stop_at_floor=True)
    return [ex510, p57]


# ---------------------------------------------------------------- report

def summarize(results):
    tot = dict(instances=0, levels=0, infeasible_levels=0, infeasible_certified=0, infeasible_from_W=0,
               infeasible_from_W_certified=0, lp_eq_truth=0,
               tight=0, reach_lp=0, above_L35=0, q_hist={}, low_levels=0, low_tight=0, never=[], unknown=0)
    for inst, rows in results:
        tot["instances"] += 1
        for r in rows:
            if r["truth"] == "unknown":
                tot["unknown"] += 1
                continue
            b = r["inst"]
            if r["truth"] is None:
                cert = bool(not b["feasible_lp"] and b["certified"])
                tot["infeasible_levels"] += 1
                tot["infeasible_certified"] += cert
                if r["M"] >= inst["W"]:  # not already excluded by the work bound (Proposition 3.7)
                    tot["infeasible_from_W"] += 1
                    tot["infeasible_from_W_certified"] += cert
                continue
            tot["levels"] += 1
            tot["lp_eq_truth"] += (b["target"] == r["truth"])
            tot["tight"] += (b["best"] == r["truth"])
            tot["reach_lp"] += (b["q"] is not None)
            tot["q_hist"][b["q"]] = tot["q_hist"].get(b["q"], 0) + 1
            tot["above_L35"] += (b["best"] is not None and (r["L35"] is None or b["best"] > r["L35"]))
            if b["q"] is None:
                tot["never"].append((inst["name"], r["M"], b["target"], b["best"]))
            if "low" in r and r["low"]["feasible_lp"]:
                tot["low_levels"] += 1
                tot["low_tight"] += (r["low"]["best"] == r["truth"])
    return tot


def show(inst, rows):
    print(f"{inst['name']}: d={inst['d']} dbar={inst['db']} c={inst['c']} D={inst['D']} t={inst['t']} p={inst['p']}")
    for r in rows:
        if r["truth"] == "unknown":
            print(f"   M={r['M']:<3} truth unknown (CP-SAT did not finish in {TIME_LIMIT} s)")
            continue
        b = r["inst"]
        if b["feasible_lp"]:
            low = r.get("low")
            lowtxt = f" (T)-table={low['best']}" if low and low["feasible_lp"] else ""
            print(f"   M={r['M']:<3} truth={r['truth']!s:<5} LP={b['lp']:.3f} bound={b['best']!s:<5} q={b['q']!s:<4}"
                  f" Lemma3.5={r['L35']}{lowtxt}")
        else:
            print(f"   M={r['M']:<3} truth={r['truth']!s:<5} no LP plan; infeasibility certified={b['certified']}"
                  f" ({b.get('how', '-')}, q={b.get('q', '-')})")


def main():
    if len(sys.argv) < 2 or sys.argv[1] not in ("sample", "named"):
        print(__doc__)
        sys.exit(2)
    if sys.argv[1] == "sample":
        count, seed = int(sys.argv[2]), int(sys.argv[3])
        workers = int(sys.argv[4]) if len(sys.argv) > 4 else os.cpu_count()
        rng = random.Random(seed)
        insts = [random_instance(rng, fam, k) for fam in ("crossed", "aligned") for k in range(count)]
    else:
        workers = int(sys.argv[2]) if len(sys.argv) > 2 else 2
        insts = named_instances()
    results = []
    try:
        with Pool(workers) as pool:
            for inst, rows in pool.imap_unordered(run_instance, insts, chunksize=1):
                results.append((inst, rows))
                if sys.argv[1] == "named":
                    show(inst, rows)
                else:
                    print(inst["name"], summarize([(inst, rows)]), flush=True)
    except CheckError as e:
        print("ERROR:", e)
        sys.exit(1)
    for fam in sorted({i["family"] for i in insts}):
        print(fam, summarize([(i, r) for i, r in results if i["family"] == fam]))
    print("all", summarize(results))
    print("no bound above the least cost, every certificate verified")


if __name__ == "__main__":
    main()
