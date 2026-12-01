"""Numerical checks of doc/theory/general-crossed.md (crossed instances under (AΔ): the relay conjecture
refuted, forward relays, chain covers).

  refute    Propositions 1.1 and 1.2 (line instances): every line configuration within the level enumerated
            (line_checks.all_configs), the forced plane with its 2k separated pieces and their only order; the
            canonical template of every configuration built (line_checks.template) and simulated by
            flowplan.simulate; with ortools (instances with at most 6 cities), F one level below (no plan), the
            classes R, R2, A2 (no plan at the level and one above, a plan two above) and FW (a plan at the level)
  highs     (needs highspy; its own process) the lower bounds of `refute` by HiGHS without presolve
  cover     Lemma 3.1 (chain covers) on random chain systems of tiny instances: the least number of planes
            flying them (a minimum flow with lower bounds, by a residual max-flow) against the largest number
            of chains that leave a region U_T by a flight, over every front T (brute force); and on the
            passengers of plans of the flow model (at most p)
  sweep     (needs ortools) line instances of a range, costs 0: the least makespan of all plans, and at it the
            classes R, FW, FW without template order (`fwd`), template order alone (`tmpl`), `exact`
            (passengers on forward flights only and every forward flight full) and `exactFW` (exact, in
            template order)
  random    (needs ortools) the same on random crossed instances under (AΔ) (the relay paper's generator)
  near      (needs ortools) the same on near-line instances: cities at points of the plane with the L1 distance
            (C_I and C_G on the axis); the line instances where R misses the least makespan, with one or two cities
            added off the line, and random small point sets
  fronts    (needs ortools) fronts with costs (divide and conquer on the level, flowplan's CP-SAT model) and the
            least costs of R and FW at every front point
  own       (needs ortools) Example 4.2 (its plan simulated, the forward max-flow of its planes, the least makespan
            and the largest number of rides that are not forward there); then plans of the least makespan, and
            of two more, with as many passengers as possible on central flights that are not forward (proved
            optimal); whether the plan's own planes can carry every passenger on forward flights (a max-flow)

Classes are those of relay_checks.py (layered CP-SAT model, one worker per solve): R = split crossings and
shuttles with forward passengers in template order (Conjecture 6.1 of the relay paper); R2 = relays alternating
between two cities, same restrictions; A2 = relays alternating between two cities; FW = every word, forward
passengers, template order (Conjecture 2.1). `exact` and `exactFW` add equality constraints (passengers =
planes) on the forward flights (Conjecture 2.4).

Locations: 0 = C_I, 1..n central, n+1 = C_G. Tables symmetric without diagonal (flowplan's convention).

usage: python3 general_checks.py refute [kmax]
       python3 general_checks.py highs [kmax]
       python3 general_checks.py cover <trials> <seed>
       python3 general_checks.py sweep <p> <nmin> <nmax> <Lmax> <tmax> [processes]
       python3 general_checks.py random <count> <seed> [nmax pmax tmax dmax processes]
       python3 general_checks.py near <count> <seed> [processes]
       python3 general_checks.py fronts <count> <seed> [processes]
       python3 general_checks.py own <count> <seed> [processes]
"""
import itertools
import json
import math
import os
import random
import sys
import time
from collections import Counter, deque

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import flowplan as FP  # noqa: E402
import relay_checks as RC  # noqa: E402
import line_checks as LC  # noqa: E402

need = LC.need


# --- instances -----------------------------------------------------------------------------------------


def line(L, pos, t, p, c=None):
    """The line instance with cities at pos (flowplan's format)."""
    n = len(pos)
    return dict(d=list(pos), db=[L - a for a in pos], c=list(c) if c else [0] * n,
                D=[[abs(pos[i] - pos[j]) if i != j else 0 for j in range(n)] for i in range(n)], t=t, p=p)


def zero(inst):
    return dict(inst, c=[0] * len(inst["d"]))


def prop11():
    """Proposition 1.1: L = 12, cities 1, 4, 8, 11, p = 2, t = 3; level 24, forced pieces [1,4], [8,11]."""
    return 12, [1, 4, 8, 11], 3, 2, 6, [(1, 4), (8, 11)]


def family(k):
    """Proposition 1.2: L = k(k+2), cities i(k+1)-1 and i(k+1) (i = 1..k), p = k+2, t = k+3, loads k."""
    pos = []
    for i in range(1, k + 1):
        pos += [i * (k + 1) - 1, i * (k + 1)]
    return k * (k + 2), pos, k + 3, k + 2, k, [(pos[2 * i], pos[2 * i + 1]) for i in range(k)]


# --- classes and the layered model with equality constraints -------------------------------------------


def fwd_flight(inst):
    """Forward flights: C_I -> x, x -> C_G, and x -> y with x before y."""
    d, db = inst["d"], inst["db"]
    n = len(d)

    def f(a, b):
        if a == 0:
            return 1 <= b <= n
        if b == n + 1:
            return 1 <= a <= n
        return 1 <= a <= n and 1 <= b <= n and RC.before(d, db, a, b)
    return f


def classes(inst, names):
    """(name, grammar, options) for the layered model; `tight` flights carry as many passengers as planes."""
    d, db = inst["d"], inst["db"]
    n = len(d)
    fwd = (lambda a, b: RC.before(d, db, a, b))
    W = RC.Grammar("walk", d, db)
    allc = {
        "R": (RC.Grammar("split+shuttle", d, db), dict(pax_ok=fwd, phases=True)),
        "R2": (RC.Grammar("alt", d, db), dict(pax_ok=fwd, phases=True)),
        "A2": (RC.Grammar("alt", d, db), {}),
        "FW": (W, dict(pax_ok=fwd, phases=True)),
        "fwd": (W, dict(pax_ok=fwd)),
        "tmpl": (W, dict(phases=True)),
        "exact": (W, dict(pax_ok=fwd, tight=fwd_flight(inst))),
        "exactFW": (W, dict(pax_ok=fwd, tight=fwd_flight(inst), phases=True)),
    }
    return [(k,) + allc[k] for k in names]


def solve(inst, M, g, limit=600.0, pax_ok=None, phases=False, tight=None, plan=True):
    """relay_checks.solve with `tight(a, b)`: on those flights, passengers == planes. None, or (cost, routes,
    journeys); a plan is decomposed, simulated by flowplan.simulate, and its segments checked against g."""
    if tight is None:
        return RC.solve(inst, M, g, limit=limit, pax_ok=pax_ok, phases=phases, plan=plan)
    from ortools.sat.python import cp_model
    d, db, c, D, t, p = inst["d"], inst["db"], inst["c"], inst["D"], inst["t"], inst["p"]
    n = len(d)
    G = n + 1
    arcs, parcs, SRC, SNK, zub = RC.layered(inst, M, g, pax_ok, phases)
    m = cp_model.CpModel()
    y = [m.NewIntVar(0, p, "") for _ in parcs]
    z = [m.NewIntVar(0, ub, "") for ub in zub]
    proj, po, pi = {}, {}, {}
    for k, (u, v, f, w) in enumerate(parcs):
        if f is not None:
            proj.setdefault(f, []).append(k)
        po.setdefault(u, []).append(k)
        pi.setdefault(v, []).append(k)
    for node in set(po) | set(pi):
        rhs = p if node == SRC else (-p if node == SNK else 0)
        m.Add(sum(y[k] for k in po.get(node, [])) - sum(y[k] for k in pi.get(node, [])) == rhs)
    zo, zi = {}, {}
    for k, (a, ta, b, tb, fl) in enumerate(arcs):
        zo.setdefault((a, ta), []).append(k)
        zi.setdefault((b, tb), []).append(k)
    for node in set(zo) | set(zi):
        rhs = t if node == (0, 0) else (-t if node == (G, M) else 0)
        m.Add(sum(z[k] for k in zo.get(node, [])) - sum(z[k] for k in zi.get(node, [])) == rhs)
    for f, ks in proj.items():
        if tight(arcs[f][0], arcs[f][2]):
            m.Add(z[f] == sum(y[k] for k in ks))
        else:
            m.Add(z[f] <= sum(y[k] for k in ks))
    cost_expr = sum(w * y[k] for k, (u, v, f, w) in enumerate(parcs) if w)
    m.Minimize(cost_expr)
    sv = cp_model.CpSolver()
    sv.parameters.num_workers = 1
    sv.parameters.max_time_in_seconds = limit
    st = sv.Solve(m)
    if st == cp_model.INFEASIBLE:
        return None
    if st != cp_model.OPTIMAL:
        raise RC.Unfinished(f"CP-SAT did not finish (M = {M})")
    cost = sum(w * sv.Value(y[k]) for k, (u, v, f, w) in enumerate(parcs) if w)
    if not plan:
        return cost, None, None
    rem = [sv.Value(v) for v in y]
    routes = []
    for _ in range(p):
        node, legs = SRC, []
        while node != SNK:
            k = next(k for k in po[node] if rem[k] > 0)
            rem[k] -= 1
            u, v, f, w = parcs[k]
            if f is not None:
                legs.append(tuple(arcs[f][i] for i in (0, 2, 1, 3)))
            node = v
        routes.append(legs)
    flying = {}
    for q, legs in enumerate(routes):
        for j, leg in enumerate(legs):
            flying.setdefault(leg, []).append((q, j))
    remz, used, journeys = [sv.Value(v) for v in z], set(), []
    for _ in range(t):
        node, legs = (0, 0), []
        while True:
            k = next(k for k in zo[node] if remz[k] > 0)
            remz[k] -= 1
            a, ta, b, tb, fl = arcs[k]
            if fl:
                pick = next(x for x in flying[(a, b, ta, tb)] if x not in used)
                used.add(pick)
                legs.append(pick)
                if b == G:
                    break
            node = (b, tb)
        journeys.append(legs)
    cc, mm = FP.simulate(list(d), list(db), list(c), D, t, p, routes, journeys)
    need(cc == cost and mm <= M, "a plan of the model does not simulate")
    for q, legs in enumerate(routes):  # the equality constraints, read on the plan
        for j, (a, b, ta, tb) in enumerate(legs):
            if tight(a, b):
                need(any((q, j) in jr for jr in journeys), "an empty tight flight")
            if pax_ok is not None and 1 <= a <= n and 1 <= b <= n and any((q, j) in jr for jr in journeys):
                need(pax_ok(a, b), "a passenger on a forbidden central flight")
    for legs in routes:  # every segment in the grammar, every plane in template order (as relay_checks.solve)
        segs = RC.route_segments(n, legs)
        for hin, hout, body in segs:
            st = g.start(hin, body[0])
            for x in body[1:]:
                st = g.step(st, x)
                need(st is not None, "a segment outside the grammar")
            need(g.accept(st, hout), "a segment outside the grammar")
        if phases:
            ph = [{("I", "I"): 0, ("G", "G"): 2}.get((hi, ho), 1) for hi, ho, _ in segs]
            need(ph == sorted(ph), "a plane out of template order")
    return cost, routes, journeys


def feasible(inst, M, name, limit=600.0):
    """Is there a plan of the class `name` ('all' for flowplan's model) with makespan <= M (costs 0)?"""
    z = zero(inst)
    if name == "all":
        return RC.full(z, M, limit) is not None
    (_, g, kw), = classes(z, [name])
    return solve(z, M, g, limit=limit, plan=True, **kw) is not None


def work_lb(inst):
    t, p = inst["t"], inst["p"]
    P = min(a + b for a, b in zip(inst["d"], inst["db"]))
    return max(P, math.ceil((2 * t - p) * P / p))


def least(feas, lo):
    """Least M >= lo with feas(M) (feas monotone): doubling, then bisection."""
    if feas(lo):
        return lo
    step, a = 1, lo
    while True:
        b = a + step
        if feas(b):
            break
        a, step = b, step * 2
    while b - a > 1:
        m = (a + b) // 2
        if feas(m):
            b = m
        else:
            a = m
    return b


# --- refute: Propositions 1.1 and 1.2 ------------------------------------------------------------------


def check_forced(L, pos, t, p, K, forced):
    """Every line configuration with loads <= K has a plane with exactly the forced pieces, and the only order of
    these pieces (the line paper's Definition 0.5: the bottom of a piece below the top of the next) is the
    increasing one, whose walk turns at v1, u1, v2, u2, ...; the canonical template of every configuration,
    simulated, has makespan L + 2K and a plane flying one segment that lands exactly there."""
    need(p * K == (t - p) * L, "the level does not force exact cover")
    I = LC.Line(L, pos, [0] * len(pos))
    cfgs = LC.all_configs(I, t, p, K)
    need(cfgs, "no configuration")
    want = [z for (u, v) in sorted(forced) for z in (v, u)]
    orders = [o for o in itertools.permutations(forced) if LC.valid_order(list(o))]
    need(len(set(orders)) == 1 and list(orders[0]) == sorted(forced), "the order of the forced pieces", orders)
    for cfg in cfgs:
        need(any(sorted(pc) == sorted(forced) for pc in cfg), "a configuration without the forced plane", cfg)
        need(all(q[0] > 0 and q[1] < L for q in forced), "a forced piece at a hub")
        ords = [LC.canonical_order(I, pc) for pc in cfg]
        need(LC.late_links(I, ords) == 0, "a late link")
        tpl = LC.template(I, t, p, ords)
        need(tpl is not None, "a cyclic template")
        routes, journeys, mk = tpl
        d, db, D = I.flow_instance()
        cc, mm = FP.simulate(d, db, [0] * len(pos), D, t, p, routes, journeys)
        need(mm == mk == L + 2 * K, "template makespan", mm, mk)
        found = False
        for r in routes:  # a plane flying one segment C_I ... C_G that lands at v1, u1, v2, u2, ...
            inner = [b for (a, b, s, e) in r][:-1]
            if r[0][0] == 0 and r[-1][1] == len(pos) + 1 and 0 not in inner and len(pos) + 1 not in inner:
                found = found or [pos[x - 1] for x in inner] == want
        need(found, "the forced plane's walk in a template")
    return len(cfgs), L + 2 * K, want


def main_refute(kmax):
    specs = [("Proposition 1.1", prop11())] + [(f"Proposition 1.2, k = {k}", family(k)) for k in range(2, kmax + 1)]
    ortools = _has_ortools()
    for name, (L, pos, t, p, K, forced) in specs:
        ncfg, M, walk = check_forced(L, pos, t, p, K, forced)
        print(f"{name}: L = {L}, cities {pos}, p = {p}, t = {t}: {ncfg} line configuration(s) with loads <= {K}, "
              f"each with a plane of pieces {forced} (one segment landing at {walk}); canonical template simulated, "
              f"makespan {M}", flush=True)
        if not ortools or len(pos) > 6:
            continue
        inst = line(L, pos, t, p)
        need(not feasible(inst, M - 1, "all"), "a plan below the level")
        need(feasible(inst, M, "all"), "no plan at the level")
        got = {}
        for cname in ("R", "R2", "A2"):
            for MM in (M, M + 1):
                need(not feasible(inst, MM, cname), f"{cname} has a plan at {MM}")
            need(feasible(inst, M + 2, cname), f"{cname} has no plan at {M + 2}")
            got[cname] = least(lambda m: feasible(inst, m, cname), M + 2)
        need(feasible(inst, M, "FW"), "FW has no plan at the level")
        print(f"   CP-SAT: no plan at {M - 1}; at {M}: a plan, and one of FW; R, R2, A2: no plan at {M} and {M + 1}, "
              f"least makespans {got}", flush=True)
    return 0


def main_highs(kmax):
    """The lower bounds of `refute` by HiGHS without presolve (relay_checks.solve_highs; its own process)."""
    specs = [("Proposition 1.1", prop11())] + [(f"Proposition 1.2, k = {k}", family(k)) for k in range(2, kmax + 1)]
    for name, (L, pos, t, p, K, forced) in specs:
        inst = line(L, pos, t, p)
        d, db = inst["d"], inst["db"]
        M = L + 2 * K
        walk = RC.Grammar("walk", d, db)
        need(RC.solve_highs(inst, M - 1, walk) is None, "HiGHS: a plan below the level")
        need(RC.solve_highs(inst, M, walk) is not None, "HiGHS: no plan at the level")
        for cname in ("R", "R2", "A2"):
            (_, g, kw), = classes(inst, [cname])
            need(RC.solve_highs(inst, M + 1, g, **kw) is None, f"HiGHS: {cname} at {M + 1}")
        print(f"{name} (HiGHS): no plan at {M - 1}, a plan at {M}; R, R2, A2: no plan at {M + 1}", flush=True)
    return 0


# --- cover: Lemma 3.1 ----------------------------------------------------------------------------------


def maxflow(nodes, edges, s, t):
    """Edmonds-Karp; edges (u, v, capacity)."""
    idx = {v: i for i, v in enumerate(nodes)}
    g = [[] for _ in nodes]
    to, cap = [], []
    for u, v, c in edges:
        a, b = idx[u], idx[v]
        g[a].append(len(to)); to.append(b); cap.append(c)
        g[b].append(len(to)); to.append(a); cap.append(0)
    S, T = idx[s], idx[t]
    flow = 0
    while True:
        prev = [-1] * len(nodes)
        prev[S] = -2
        q = deque([S])
        while q and prev[T] == -1:
            x = q.popleft()
            for e in g[x]:
                if cap[e] > 0 and prev[to[e]] == -1:
                    prev[to[e]] = e
                    q.append(to[e])
        if prev[T] == -1:
            return flow
        f, x = float("inf"), T
        while x != S:
            e = prev[x]
            f = min(f, cap[e])
            x = to[e ^ 1]
        x = T
        while x != S:
            e = prev[x]
            cap[e] -= f
            cap[e ^ 1] += f
            x = to[e ^ 1]
        flow += f


def chain_counts(chains, M, G):
    """Flight arcs (a, b, dep, arr) and waiting arcs (x, tau) of chains (lists of legs (a, b, dep, arr))."""
    C, W = Counter(), Counter()
    for legs in chains:
        tau = 0
        for (a, b, s, r) in legs:
            for u in range(tau, s):
                W[(a, u)] += 1
            C[(a, b, s, r)] += 1
            tau = r
        for u in range(tau, M):
            W[(G, u)] += 1
    return C, W


def min_planes(n, arcs, M, chains):
    """The least number of paths (C_I, 0) -> (C_G, M) whose numbers on the flight arcs are at least the chains':
    start from the chains themselves and push a maximum flow back from the sink to the source in the residual
    network (any arc may be increased; only waiting, which has lower bound 0, may be decreased)."""
    G = n + 1
    C, W = chain_counts(chains, M, G)
    nodes, edges = set(), []
    for (a, ta, b, tb, fl) in arcs:
        nodes.add((a, ta))
        nodes.add((b, tb))
        edges.append(((a, ta), (b, tb), 10 ** 6))
        if not fl and W[(a, ta)]:
            edges.append(((b, tb), (a, ta), W[(a, ta)]))
    return len(chains) - maxflow(sorted(nodes), edges, (G, M), (0, 0))


def fronts_max(n, dur, M, chains):
    """The largest number of chains that leave U_T by a flight, over every front T with T(C_I) >= 0 and
    T(C_G) <= M - 1 (brute force over T)."""
    G = n + 1
    locs = range(n + 2)
    pairs = [(a, b, dur(a, b)) for a in locs for b in locs if dur(a, b) is not None]
    rngs = [range(0, M + 1) if x == 0 else (range(-1, M) if x == G else range(-1, M + 1)) for x in locs]
    best = 0
    for T in itertools.product(*rngs):
        if any(T[b] > T[a] + w for a, b, w in pairs):
            continue
        cnt = sum(1 for legs in chains if any(s <= T[a] and r > T[b] for (a, b, s, r) in legs))
        best = max(best, cnt)
    return best


def random_chain(rng, n, dur, M, distG, pwait):
    """A random chain: a path (C_I, 0) -> (C_G, M) on waiting arcs and passenger arcs."""
    G = n + 1
    x, tau, legs = 0, 0, []
    while x != G:
        opts = [(b, dur(x, b)) for b in range(1, n + 2) if dur(x, b) is not None and tau + dur(x, b) + distG[b] <= M]
        if tau + 1 + distG[x] <= M and (not opts or rng.random() < pwait):
            tau += 1
            continue
        b, w = rng.choice(opts)
        legs.append((x, b, tau, tau + w))
        x, tau = b, tau + w
    return legs


def dist_to(n, dur, goal):
    dist = [10 ** 9] * (n + 2)
    dist[goal] = 0
    for _ in range(n + 2):
        for a in range(n + 2):
            for b in range(n + 2):
                w = dur(a, b)
                if w is not None and dist[b] + w < dist[a]:
                    dist[a] = dist[b] + w
    return dist


def main_cover(trials, seed):
    rng = random.Random(seed)
    hist = Counter()
    for _ in range(trials):
        while True:
            n = rng.choice([1, 2, 2])
            d = [rng.randint(1, 4) for _ in range(n)]
            db = [rng.randint(1, 4) for _ in range(n)]
            D = RC.central(rng, d, db, rng.random() < 0.5) if n == 2 else [[0]]
            if D is not None and (n == 1 or RC.atri_sym(d, db, D)):
                break
        dur = FP.durations(d, db, D)
        M = rng.randint(min(a + b for a, b in zip(d, db)), 11 if n == 2 else 14)
        arcs = FP.build_arcs(n, dur, M)
        distG = dist_to(n, dur, n + 1)
        chains = [random_chain(rng, n, dur, M, distG, rng.random()) for _ in range(rng.randint(1, 6))]
        a, b = min_planes(n, arcs, M, chains), fronts_max(n, dur, M, chains)
        need(a == b, "Lemma 3.1 fails", d, db, D, M, chains, a, b)
        hist[a] += 1
    # the passengers of plans of the flow model: at most p planes
    plans = 0
    for _ in range(trials // 10):
        inst = RC.draw_crossed(rng, ns=(2,), tmax=4, dmax=4, pmax=3)
        d, db, D, t, p = inst["d"], inst["db"], inst["D"], inst["t"], inst["p"]
        dur = FP.durations(d, db, D)
        M0 = least(lambda m: RC.full(zero(inst), m) is not None, work_lb(inst))
        if M0 > 11:
            continue
        r = FP._solve_cpsat(d, db, [0] * 2, D, t, p, M0, 300, workers=1) if _has_ortools() else None
        if r is None:
            continue
        routes, journeys = r[1], r[2]
        chains = [[routes[q][j] for (q, j) in jr] for jr in journeys]
        arcs = FP.build_arcs(2, dur, M0)
        a, b = min_planes(2, arcs, M0, chains), fronts_max(2, dur, M0, chains)
        need(a == b <= p, "Lemma 3.1 on a plan", inst, a, b)
        plans += 1
    print(f"cover, seed {seed}: {trials} random chain systems, least number of planes = largest number of chains "
          f"leaving a front by a flight on all (by planes: {dict(sorted(hist.items()))}); {plans} plans of the flow "
          f"model: the same, at most p")
    return 0


# --- sweeps --------------------------------------------------------------------------------------------


NAMES_LINE = ["R", "FW", "fwd", "tmpl", "exact", "exactFW"]
NAMES_RAND = ["R", "FW", "fwd", "tmpl", "exact", "exactFW"]


def least_one(args):
    inst, names = args
    t0 = time.time()
    try:
        M = least(lambda m: feasible(inst, m, "all", 300), work_lb(inst))
        res = {nm: feasible(inst, M, nm, 300) for nm in names}
    except RC.Unfinished as e:
        return dict(inst=inst, err=str(e))
    return dict(inst=inst, M=M, res=res, sec=round(time.time() - t0, 1))


def run_least(insts, names, procs, label):
    from concurrent.futures import ProcessPoolExecutor
    miss, done, unfinished = Counter(), 0, 0
    with ProcessPoolExecutor(max_workers=procs) as ex:
        for r in ex.map(least_one, [(x, names) for x in insts], chunksize=2):
            if "err" in r:
                unfinished += 1
                continue
            done += 1
            for k, v in r["res"].items():
                if not v:
                    miss[k] += 1
            bad = [k for k, v in r["res"].items() if not v]
            if bad and (bad != ["R"] or miss["R"] <= 5):  # every miss of another class; the first misses of R
                i = r["inst"]
                print(f"   {i['d']} {i['db']} {i['D']} t = {i['t']} p = {i['p']}: least makespan {r['M']}; no plan "
                      f"there in {bad}", flush=True)
    print(f"{label}: {done} instances ({unfinished} left out, a solve not finished); classes without a plan at the least "
          f"makespan: {dict(miss) or 'none'} (classes tested: {names})")
    return 0


def main_sweep(p, nmin, nmax, Lmax, tmax, procs):
    insts = []
    for L in range(3, Lmax + 1):
        for n in range(nmin, nmax + 1):
            for pos in itertools.combinations(range(1, L), n):
                if tuple(L - a for a in pos[::-1]) < pos:
                    continue  # the mirror image is the same instance
                for t in range(p + 1, tmax + 1):
                    insts.append(line(L, list(pos), t, p))
    return run_least(insts, NAMES_LINE, procs, f"line sweep p = {p}, {nmin} <= n <= {nmax}, L <= {Lmax}, t <= {tmax}")


def draw_random(rng, nmax, pmax, tmax, dmax):
    while True:
        inst = RC.draw_crossed(rng, ns=tuple(range(2, nmax + 1)), tmax=tmax, dmax=dmax, pmax=pmax)
        return zero(inst)


def main_random(count, seed, nmax, pmax, tmax, dmax, procs):
    rng = random.Random(seed)
    insts = [draw_random(rng, nmax, pmax, tmax, dmax) for _ in range(count)]
    return run_least(insts, NAMES_RAND, procs, f"random crossed (AΔ) instances, seed {seed}")


def front_one(args):
    inst, names = args
    d, db, c, t, p = inst["d"], inst["db"], inst["c"], inst["t"], inst["p"]
    n = len(d)
    try:
        lo = least(lambda m: feasible(inst, m, "all", 300), work_lb(inst)) - 1
        H = max(lo + 2, min((2 * math.ceil(t / p) - 1) * (d[i] + db[i]) for i in range(n) if c[i] == min(c)))
        front = RC.steps(lambda M: RC.full(inst, M, 300), lo, H)
        need(front[-1][1] == (2 * t - p) * min(c), "the front does not reach (2t - p) c_min")
        out = []
        for M, F in front:
            vals = {}
            for name, g, kw in classes(inst, names):
                r = solve(inst, M, g, limit=300, **kw)
                vals[name] = None if r is None else r[0]
                need(vals[name] is None or vals[name] >= F, "a class below F")
            out.append((M, F, vals))
    except RC.Unfinished as e:
        return dict(inst=inst, err=str(e))
    return dict(inst=inst, front=out)


def main_fronts(count, seed, procs):
    """Line instances with random costs: the instances of Propositions 1.1 and 1.2 (k = 2), the line
    instances of the sweeps where R misses the least makespan, and random line instances."""
    from concurrent.futures import ProcessPoolExecutor
    rng = random.Random(seed)
    base = [prop11()[:4], family(2)[:4], (11, [1, 3, 6, 8], 4, 3), (11, [3, 5, 6, 8], 4, 3), (12, [1, 4, 5, 8], 3, 2),
            (12, [2, 3, 5, 10], 3, 2), (12, [2, 5, 7, 10], 3, 2)]
    insts = []
    for (L, pos, t, p) in base:
        for _ in range(2):
            insts.append(line(L, pos, t, p, [rng.randint(0, 9) for _ in pos]))
    while len(insts) < len(base) * 2 + count:
        L = rng.randint(6, 12)
        n = rng.randint(3, min(5, L - 1))
        pos = sorted(rng.sample(range(1, L), n))
        p = rng.randint(2, 3)
        t = rng.randint(p + 1, p + 2)
        insts.append(line(L, pos, t, p, [rng.randint(0, 9) for _ in pos]))
    names = ["R", "FW"]
    pts, miss, unfinished, rfirst, rlater = 0, Counter(), 0, 0, 0
    with ProcessPoolExecutor(max_workers=procs) as ex:
        for r in ex.map(front_one, [(x, names) for x in insts]):
            if "err" in r:
                unfinished += 1
                continue
            for i, (M, F, vals) in enumerate(r["front"]):
                pts += 1
                for k, v in vals.items():
                    if v != F:
                        miss[k] += 1
                if vals["R"] != F:
                    if i == 0:
                        rfirst += 1
                    else:
                        rlater += 1
                        if rlater <= 3:
                            print(f"   R costs {vals['R']} > F = {F} at M = {M} (least makespan {r['front'][0][0]}):",
                                  r["inst"], flush=True)
                if vals["FW"] != F:
                    print("FW MISSES A FRONT POINT", r["inst"], M, F, vals, flush=True)
    print(f"fronts, seed {seed}: {len(insts) - unfinished} line instances ({unfinished} left out), {pts} front points; "
          f"points where the class costs more than F: {dict(miss) or 'none'} (R: {rfirst} at the least makespan, "
          f"{rlater} above it)")
    return 0 if miss["FW"] == 0 else 1


def plane_inst(L, pts, t, p):
    """Cities at points (u, v) of the plane, 0 <= v <= L, C_I at (0, 0) and C_G at (0, L), every duration the L1
    distance: d = u + v, dbar = u + L - v, d_c = |u - u'| + |v - v'| (an instance under (AΔ); u = 0 is a line)."""
    n = len(pts)
    d = [u + v for u, v in pts]
    db = [u + L - v for u, v in pts]
    D = [[abs(pts[i][0] - pts[j][0]) + abs(pts[i][1] - pts[j][1]) if i != j else 0 for j in range(n)] for i in range(n)]
    return dict(d=d, db=db, c=[0] * n, D=D, t=t, p=p)


def main_near(count, seed, procs):
    """Near-line instances: the line instances of section 1 and §2 where R misses the least makespan, with one or
    two cities added off the line (60%), and random small sets of points of the plane (40%)."""
    rng = random.Random(seed)
    base = [(12, [1, 4, 8, 11], 3, 2), (12, [1, 4, 5, 8], 3, 2), (12, [2, 3, 5, 10], 3, 2), (11, [1, 3, 6, 8], 4, 3),
            (8, [2, 3, 5, 6], 5, 4), (14, [1, 4, 9, 13], 3, 2)]
    insts = []
    while len(insts) < count:
        if rng.random() < 0.6:
            L, pos, t, p = rng.choice(base)
            pts = [(0, a) for a in pos]
            for _ in range(rng.randint(1, 2)):
                while True:
                    q = (rng.randint(1, 3), rng.randint(1, L - 1))
                    if q not in pts:
                        break
                pts.append(q)
            pts.sort(key=lambda q: (q[1], q[0]))
        else:
            L = rng.randint(6, 12)
            n = rng.randint(3, 5)
            pts = set()
            while len(pts) < n:
                pts.add((rng.randint(0, 3), rng.randint(1, L - 1)))
            pts = sorted(pts, key=lambda q: (q[1], q[0]))
            p = rng.randint(2, 3)
            t = rng.randint(p + 1, p + 2)
        inst = plane_inst(L, pts, t, p)
        if len(set(zip(inst["d"], inst["db"]))) < len(pts) or not RC.atri_sym(inst["d"], inst["db"], inst["D"]):
            continue
        if any(x <= 0 for x in inst["d"] + inst["db"]):
            continue
        insts.append(inst)
    return run_least(insts, NAMES_LINE, procs, f"near-line instances, seed {seed}")


# --- own: can a plan's own planes carry its passengers forward? ----------------------------------------


def plan_nonforward(inst, M, rng, limit=120.0):
    """A plan of makespan <= M with as many passengers as possible on central flights that are not forward
    (the largest number, proved optimal; then random weights on the flights among those plans). None if a solve
    does not finish. Returns (arcs, plane counts, number of such rides, routes, journeys)."""
    from ortools.sat.python import cp_model
    d, db, D, t, p = inst["d"], inst["db"], inst["D"], inst["t"], inst["p"]
    n, arcs, out_arcs, in_arcs, nodes = FP._structure(d, db, D, t, p, M)
    G = n + 1
    m = cp_model.CpModel()
    y = [m.NewIntVar(0, p, "") for _ in arcs]
    z = [m.NewIntVar(0, 0 if fl and (b == 0 or a == G) else t, "") for (a, ta, b, tb, fl) in arcs]
    for var, units in ((y, p), (z, t)):
        for node in nodes:
            rhs = units if node == (0, 0) else (-units if node == (G, M) else 0)
            m.Add(sum(var[k] for k in out_arcs.get(node, [])) - sum(var[k] for k in in_arcs.get(node, [])) == rhs)
    tie, back = [], []
    for k, (a, ta, b, tb, fl) in enumerate(arcs):
        if fl:
            m.Add(z[k] <= y[k])
            if 1 <= a <= n and 1 <= b <= n and not RC.before(d, db, a, b):
                back.append(k)
            tie.append(rng.randint(0, 3) * y[k])
    sv = cp_model.CpSolver()
    sv.parameters.num_workers = 1
    sv.parameters.max_time_in_seconds = limit
    m.Maximize(sum(z[k] for k in back))  # first the largest number of such rides, proved optimal
    if sv.Solve(m) != cp_model.OPTIMAL:
        return None
    best = round(sv.ObjectiveValue())
    m.Add(sum(z[k] for k in back) == best)  # then random weights among those plans, to vary the plans drawn
    m.Minimize(sum(tie))
    if sv.Solve(m) not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None
    Y = [sv.Value(v) for v in y]
    Z = [sv.Value(v) for v in z]
    routes, journeys = FP.decompose(n, arcs, Y, Z, p, t, M)
    FP.simulate(d, db, [0] * n, D, t, p, routes, journeys)
    return arcs, Y, sum(Z[k] for k in back), routes, journeys


def forward_within(inst, M, arcs, Y):
    """The largest number of passengers that the planes Y carry on forward flights (a max-flow)."""
    G = len(inst["d"]) + 1
    fa = fwd_flight(inst)
    nodes, edges = set(), []
    for k, (a, ta, b, tb, fl) in enumerate(arcs):
        nodes.add((a, ta))
        nodes.add((b, tb))
        if not fl:
            edges.append(((a, ta), (b, tb), 10 ** 6))
        elif fa(a, b) and Y[k] > 0:
            edges.append(((a, ta), (b, tb), Y[k]))
    return maxflow(sorted(nodes), edges, (0, 0), (G, M))


def example42():
    """Example 4.2: the plan of the paper, simulated; its planes carry at most two passengers on forward flights;
    least makespan 13, and at 13 no plan's chain uses a central flight that is not forward."""
    inst = dict(d=[1, 4], db=[4, 3], c=[0, 0], D=[[0, 4], [4, 0]], t=3, p=2)
    need(RC.atri_sym(inst["d"], inst["db"], inst["D"]) and RC.before(inst["d"], inst["db"], 1, 2), "Example 4.2: (AΔ)")
    A = [(0, 1, 1, 2), (1, 3, 2, 6), (3, 1, 6, 10), (1, 3, 10, 14)]
    B = [(0, 2, 0, 4), (2, 1, 4, 8), (1, 0, 8, 9), (0, 1, 9, 10), (1, 3, 10, 14)]
    routes = [A, B]
    journeys = [[(0, 0), (0, 1)], [(1, 3), (0, 3)], [(1, 0), (1, 1), (1, 4)]]
    cc, mm = FP.simulate(inst["d"], inst["db"], inst["c"], inst["D"], 3, 2, routes, journeys)
    need(mm == 14, "Example 4.2: makespan")
    arcs = FP.build_arcs(2, FP.durations(inst["d"], inst["db"], inst["D"]), 14)
    Y = [0] * len(arcs)
    idx = {(a, ta, b, tb): k for k, (a, ta, b, tb, fl) in enumerate(arcs) if fl}
    for r in routes:
        for (a, b, ta, tb) in r:
            Y[idx[(a, ta, b, tb)]] += 1
    need(forward_within(inst, 14, arcs, Y) == 2, "Example 4.2: forward capacity of its planes")
    out = "Example 4.2: the plan simulated (makespan 14); its planes carry 2 passengers on forward flights"
    if _has_ortools():
        M0 = least(lambda m: feasible(inst, m, "all"), work_lb(inst))
        need(M0 == 13, "Example 4.2: least makespan", M0)
        r = plan_nonforward(inst, 13, random.Random(0))
        need(r is not None and r[2] == 0, "Example 4.2: a plan of makespan 13 with a ride that is not forward")
        out += "; least makespan 13, where no plan has a ride that is not forward (CP-SAT, optimal)"
    print(out, flush=True)


def own_one(args):
    inst, seed = args
    rng = random.Random(seed)
    try:
        M0 = least(lambda m: feasible(inst, m, "all", 300), work_lb(inst))
        out = []
        for M in (M0, M0 + 1, M0 + 2):
            r = plan_nonforward(inst, M, rng)
            if r is None:
                out.append((M, None, None, None))
                continue
            arcs, Y, back, routes, journeys = r
            f = forward_within(inst, M, arcs, Y)
            fw = feasible(inst, M, "fwd", 300) if f < inst["t"] else True
            out.append((M, back, f, fw))
    except RC.Unfinished:
        return None
    return dict(inst=inst, M0=M0, rows=out)


def main_own(count, seed, procs):
    from concurrent.futures import ProcessPoolExecutor
    example42()
    rng = random.Random(seed)
    insts = [draw_random(rng, 4, 4, 8, 12) for _ in range(count)]
    levels = withback = cannot = fwd_ok = 0
    first = None
    with ProcessPoolExecutor(max_workers=procs) as ex:
        for r in ex.map(own_one, [(x, i) for i, x in enumerate(insts)]):
            if r is None:
                continue
            for (M, back, f, fw) in r["rows"]:
                if back is None:
                    continue
                levels += 1
                if back == 0:
                    continue
                withback += 1
                if f < r["inst"]["t"]:
                    cannot += 1
                    fwd_ok += 1 if fw else 0
                    need(fw, "no plan with forward passengers", r["inst"], M)
                    if first is None or (len(r["inst"]["d"]), r["inst"]["p"], r["inst"]["t"]) < first[0]:
                        first = ((len(r["inst"]["d"]), r["inst"]["p"], r["inst"]["t"]), r["inst"], M, back, f)
    print(f"own, seed {seed}: {levels} levels (least makespan and two more) of {count} random crossed instances; at "
          f"{withback} some plan carries a passenger on a central flight that is not forward; the planes of that plan "
          f"cannot carry every passenger forward at {cannot} of them, and another plan with forward passengers exists "
          f"at all {fwd_ok}")
    if first:
        print(f"   smallest: {first[1]} at M = {first[2]}: {first[3]} rides not forward, the planes carry {first[4]} of "
              f"{first[1]['t']} passengers forward")
    return 0


def _has_ortools():
    try:
        import ortools  # noqa: F401
        return True
    except ImportError:
        return False


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else ""
    a = sys.argv[2:]
    if mode == "refute":
        return main_refute(int(a[0]) if a else 4)
    if mode == "highs":
        return main_highs(int(a[0]) if a else 2)
    if mode == "cover":
        return main_cover(int(a[0]), int(a[1]))
    if mode == "sweep":
        return main_sweep(int(a[0]), int(a[1]), int(a[2]), int(a[3]), int(a[4]), int(a[5]) if len(a) > 5 else 4)
    if mode == "random":
        x = [int(v) for v in a[2:]] + [None] * 5
        return main_random(int(a[0]), int(a[1]), x[0] or 4, x[1] or 4, x[2] or 8, x[3] or 12, x[4] or 4)
    if mode == "fronts":
        return main_fronts(int(a[0]), int(a[1]), int(a[2]) if len(a) > 2 else 4)
    if mode == "near":
        return main_near(int(a[0]), int(a[1]), int(a[2]) if len(a) > 2 else 4)
    if mode == "own":
        return main_own(int(a[0]), int(a[1]), int(a[2]) if len(a) > 2 else 4)
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main())
