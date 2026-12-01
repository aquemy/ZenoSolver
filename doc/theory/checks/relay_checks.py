"""Numerical checks of doc/theory/relay-configurations.md (relays on crossed instances under (AΔ)).

  rnf       Theorem 2.3 (relay normal form) on random leg systems of crossed and aligned instances under
            (AΔ), zero durations allowed: diagonal legs deleted, Lemma 1.4 of the aligned paper, journeys
            cut where they land twice in a city, idle relay stops removed; every claim of the theorem and
            of Corollary 2.4 re-checked, the result simulated by flowplan.simulate when it has no loop
  rnfflow   (needs ortools) the same on plans of the flow model with random weights on the flights
            (negative on central flights, so that relays occur), on crossed (AΔ) instances
  ablate    the same removal on tables that satisfy only the hub triangles (T): a shortcut can be
            longer than the two legs it replaces, so (AΔ) is needed
  template  Proposition 4.2: relay configurations read off random plans in relay normal form, put in
            template order (Definition 4.1), scheduled as early as possible; the schedule is simulated
            (a feasible plan with the configuration's landings, makespan the heaviest path), or the
            precedence graph has a cycle; and Proposition 4.3: a plan in template order has a template
            no later than itself; Example 4.4
  validate  (needs ortools) the layered model against flowplan (section 1)
  examples  (needs ortools) Examples 5.1-5.3: F(M) by flowplan's CP-SAT model and the least cost of the
            plans restricted to segment classes, by the layered model below; plans simulated
  front     (needs ortools) a sample of the study of section 5: crossed (AΔ) instances, the step function
            F by divide and conquer, the front points where plans of visits (simple segments) cost more,
            and there the classes of section 5 (the classes R and R2 of the conjecture included)
  family    (needs ortools) Example 5.4: shuttle length 2k - 1 with k + 1 planes
  highs     (needs highspy; run it in its own process) the lower bounds of Examples 5.1-5.4 by HiGHS

The layered model (`solve`): plans whose segments (route parts between two hub visits) are words of a
grammar, as integer flows: the plane flow on a layered time-expanded network (hub nodes, and one node
per automaton state and time), the passengers on flowplan's plain network, passengers <= planes on every
flight arc. Options: `pax_ok` forbids passengers on some central flights; `phases` forces every plane
into template order (segments C_I -> C_I first, C_G -> C_G last). One CP-SAT worker per solve.

Locations: 0 = C_I, 1..n central, n+1 = C_G. Tables of the solver modes are symmetric without diagonal
(flowplan's convention); the leg-system modes use aligned_checks' instances (symmetric tables within (AΔ)
with a diagonal; `ablate` uses its directed tables that satisfy only (T)).

usage: python3 relay_checks.py rnf|ablate|template <trials> <seed> [zero probability]
       python3 relay_checks.py rnfflow <plans> <seed> [processes]
       python3 relay_checks.py validate <instances> <seed>
       python3 relay_checks.py examples
       python3 relay_checks.py front <instances> <seed> [n] [processes]
       python3 relay_checks.py family <kmax>
       python3 relay_checks.py highs [kmax]
"""
import math
import os
import random
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import aligned_checks as AC  # noqa: E402  (Inst, LS, normalize, check_ls, check_normal, orbits, draw)
import flowplan as FP  # noqa: E402  (durations, build_arcs, simulate, _solve_cpsat)

need = AC.need
Fail = AC.Fail


# --- crossed instances under (AΔ), symmetric tables (as E11's generator) -----------------------------


def before(d, db, x, y):
    """x before y: d_x < d_y and dbar_y < dbar_x (cities 1-based)."""
    return d[x - 1] < d[y - 1] and db[y - 1] < db[x - 1]


def crossed_pairs(d, db):
    n = len(d)
    return [(x, y) for x in range(1, n + 1) for y in range(1, n + 1) if before(d, db, x, y)]


def central(rng, d, db, tight):
    n = len(d)
    D = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            lo = max(1, abs(d[i] - d[j]), abs(db[i] - db[j]))
            hi = min(d[i] + d[j], db[i] + db[j])
            if lo > hi:
                return None
            D[i][j] = D[j][i] = lo if tight else rng.randint(lo, hi)
    for k in range(n):
        for i in range(n):
            for j in range(n):
                if len({i, j, k}) == 3 and D[i][k] + D[k][j] < D[i][j]:
                    D[i][j] = D[i][k] + D[k][j]
    return D


def atri_sym(d, db, D):
    """(AΔ) on a symmetric table without diagonal (positive off-diagonal durations)."""
    n = len(d)
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            if D[i][j] < 1 or D[i][j] != D[j][i]:
                return False
            if d[j] > d[i] + D[i][j] or db[j] > db[i] + D[i][j] or D[i][j] > d[i] + d[j] or D[i][j] > db[i] + db[j]:
                return False
            if any(D[i][j] > D[i][k] + D[k][j] for k in range(n) if k not in (i, j)):
                return False
    return True


def draw_crossed(rng, ns=(3,), tmax=7, dmax=12, pmax=4):
    while True:
        n = rng.choice(ns)
        p = rng.randint(2, pmax)
        t = rng.randint(p + 1, min(tmax, 2 * p + 1))
        d = sorted(rng.randint(1, dmax) for _ in range(n))
        db = [rng.randint(1, dmax) for _ in range(n)]
        if not crossed_pairs(d, db):
            continue
        D = central(rng, d, db, rng.random() < 0.6)
        if D is None or not atri_sym(d, db, D):
            continue
        return dict(d=d, db=db, c=[rng.randint(0, 9) for _ in range(n)], D=D, t=t, p=p)


# --- grammars of segments and the layered model ----------------------------------------------------

ALL4 = frozenset({("I", "I"), ("I", "G"), ("G", "I"), ("G", "G")})
IG = frozenset({("I", "G")})


class Grammar:
    """Which segments h_in, x_1, ..., x_m, h_out a plane may fly. Every grammar allows m = 1 (visits).
    kind  simple: nothing else;  walk: any word;  alt: words alternating between two cities;
          pair: alt with the two cities crossed;  shuttle: alt between u before v, entering v from C_I or
          from u and u from C_G or from v (so C_I v u ... u C_G, C_G u v ... u C_G, C_I v ... v C_I, ...);
          split+shuttle: one central flight between any two cities, or a shuttle;
          chain: every central flight joins two crossed cities.
    Words never repeat a city twice in a row (no flight x -> x: flowplan's tables have no diagonal).
    L     at most L central flights (None: no bound); hubs: allowed (h_in, h_out) when m >= 2."""

    def __init__(self, kind, d, db, L=None, hubs=ALL4):
        self.kind, self.d, self.db, self.L, self.hubs = kind, d, db, L, frozenset(hubs)

    def start(self, h, x):
        return (h, x, 0, None, None)

    def step(self, s, y):
        h, x, k, prev, role = s
        if y == x or self.kind == "simple" or (self.L is not None and k >= self.L):
            return None
        d, db = self.d, self.db
        if self.kind == "split+shuttle":  # one central flight between any two cities, or a shuttle
            if k == 0:
                r = "v" if h == "I" else "u"
                comp = before(d, db, y, x) if r == "v" else before(d, db, x, y)
                return (h, y, 1, x, ("u" if r == "v" else "v") if comp else "X")
            if role == "X" or y != prev or not (before(d, db, y, x) if role == "v" else before(d, db, x, y)):
                return None
            return (h, y, 2, x, "u" if role == "v" else "v")
        if self.kind == "walk":
            ok = True
        elif self.kind == "chain":  # every central flight joins two crossed cities
            ok = before(d, db, x, y) or before(d, db, y, x)
        elif self.kind == "alt":
            ok = prev is None or y == prev
        elif self.kind == "pair":
            ok = (before(d, db, x, y) or before(d, db, y, x)) and (prev is None or y == prev)
        elif self.kind == "shuttle":
            r = role or ("v" if h == "I" else "u")
            ok = (before(d, db, y, x) if r == "v" else before(d, db, x, y)) and (prev is None or y == prev)
            role = "u" if r == "v" else "v"
        else:
            raise ValueError(self.kind)
        if not ok:
            return None
        nk = k + 1 if self.L is not None else 1
        return (h, y, nk, x if self.kind in ("alt", "pair", "shuttle") else None, role if self.kind == "shuttle" else None)

    def accept(self, s, h2):
        h, x, k, prev, role = s
        if k == 0:
            return True
        if (h, h2) not in self.hubs:
            return False
        if self.kind == "split+shuttle":
            return k == 1 or role == ("u" if h2 == "G" else "v")
        return self.kind != "shuttle" or role == ("u" if h2 == "G" else "v")


def states_of(g, n):
    todo = [g.start(h, x) for h in ("I", "G") for x in range(1, n + 1)]
    seen = set(todo)
    while todo:
        s = todo.pop()
        for y in range(1, n + 1):
            s2 = g.step(s, y)
            if s2 is not None and s2 not in seen:
                seen.add(s2)
                todo.append(s2)
    return seen


def next_phase(ph, hin, hout):
    """Template order: phase 0 (C_I -> C_I segments only so far), 1, 2 (C_G -> C_G segments from now on)."""
    if (hin, hout) == ("I", "I"):
        return 0 if ph == 0 else None
    if (hin, hout) == ("I", "G"):
        return 1 if ph in (0, 1) else None
    if (hin, hout) == ("G", "I"):
        return 1 if ph == 1 else None
    return 2 if ph in (1, 2) else None


class Unfinished(RuntimeError):
    pass


def layered(inst, M, g, pax_ok=None, phases=False):
    """The model of §1: plain arcs (flowplan's), layered plane arcs (tail, head, plain flight arc or None,
    landing cost), source and sink, and the upper bound of each passenger variable."""
    d, db, c, D, t, p = inst["d"], inst["db"], inst["c"], inst["D"], inst["t"], inst["p"]
    n = len(d)
    G = n + 1
    dur = FP.durations(list(d), list(db), D)
    arcs = FP.build_arcs(n, dur, M)
    idx = {(a, ta, b, tb): k for k, (a, ta, b, tb, fl) in enumerate(arcs) if fl}
    loc = {"I": 0, "G": G}
    S = sorted(states_of(g, n), key=repr)
    sid = {s: i for i, s in enumerate(S)}
    PH = (0, 1, 2) if phases else (0,)
    parcs = []
    for h in ("I", "G"):
        for ph in PH:
            parcs += [(("H", h, ph, tau), ("H", h, ph, tau + 1), None, 0) for tau in range(M)]
    if phases:
        parcs += [(("H", "G", ph, M), "SINK", None, 0) for ph in (1, 2)]
    for s in S:
        i, x = sid[s], s[1]
        for ph in PH:
            parcs += [((i, ph, tau), (i, ph, tau + 1), None, 0) for tau in range(M)]
            for y in range(1, n + 1):
                s2 = g.step(s, y)
                w = dur(x, y)
                if s2 is None or w is None:
                    continue
                parcs += [((i, ph, tau), (sid[s2], ph, tau + w), idx[(x, tau, y, tau + w)], c[y - 1]) for tau in range(M + 1 - w)]
            for h2 in ("I", "G"):
                nph = next_phase(ph, s[0], h2) if phases else 0
                if not g.accept(s, h2) or nph is None:
                    continue
                w = dur(x, loc[h2])
                parcs += [((i, ph, tau), ("H", h2, nph, tau + w), idx[(x, tau, loc[h2], tau + w)], 0) for tau in range(M + 1 - w)]
    for h in ("I", "G"):
        for x in range(1, n + 1):
            w = dur(loc[h], x)
            for ph in PH:
                parcs += [(("H", h, ph, tau), (sid[g.start(h, x)], ph, tau + w), idx[(loc[h], tau, x, tau + w)], c[x - 1])
                          for tau in range(M + 1 - w)]
    SRC, SNK = ("H", "I", 0, 0), ("SINK" if phases else ("H", "G", 0, M))
    flown = {f for (u, v, f, w) in parcs if f is not None}
    zub = []
    for k, (a, ta, b, tb, fl) in enumerate(arcs):
        ub = t
        if fl and (b == 0 or a == G or k not in flown):
            ub = 0
        if fl and pax_ok is not None and 1 <= a <= n and 1 <= b <= n and not pax_ok(a, b):
            ub = 0
        zub.append(ub)
    return arcs, parcs, SRC, SNK, zub


def solve(inst, M, g, limit=600.0, pax_ok=None, phases=False, plan=True, tiebreak=False, weights=None):
    """Least cost of a plan with makespan <= M whose segments are words of g: None, or (cost, routes,
    journeys) with the plan re-simulated by flowplan.simulate and every segment checked against g."""
    from ortools.sat.python import cp_model
    d, db, c, D, t, p = inst["d"], inst["db"], inst["c"], inst["D"], inst["t"], inst["p"]
    n = len(d)
    G = n + 1
    arcs, parcs, SRC, SNK, zub = layered(inst, M, g, pax_ok, phases)
    m = cp_model.CpModel()
    y = [m.NewIntVar(0, p, "") for _ in parcs]
    proj = {}
    for k, (u, v, f, w) in enumerate(parcs):
        if f is not None:
            proj.setdefault(f, []).append(k)
    z = [m.NewIntVar(0, ub, "") for ub in zub]
    po, pi = {}, {}
    for k, (u, v, f, w) in enumerate(parcs):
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
        m.Add(z[f] <= sum(y[k] for k in ks))
    cost_expr = sum(w * y[k] for k, (u, v, f, w) in enumerate(parcs) if w)
    if weights is None:
        m.Minimize(cost_expr)
    else:  # weights(a, b) of a flight: another objective, to draw varied plans
        m.Minimize(sum(weights(arcs[f][0], arcs[f][2]) * y[k] for k, (u, v, f, w) in enumerate(parcs) if f is not None))

    def run():
        sv = cp_model.CpSolver()
        sv.parameters.num_workers = 1
        sv.parameters.max_time_in_seconds = limit
        return sv, sv.Solve(m)
    sv, st = run()
    if st == cp_model.INFEASIBLE:
        return None
    if st != cp_model.OPTIMAL:
        raise Unfinished(f"CP-SAT did not finish (M = {M})")
    cost = sum(w * sv.Value(y[k]) for k, (u, v, f, w) in enumerate(parcs) if w)
    if tiebreak:  # fewest central flights, then fewest flights, among the least-cost plans
        m.Add(cost_expr == cost)

        def w2(k):
            f = parcs[k][2]
            if f is None:
                return 0
            a, b = arcs[f][0], arcs[f][2]
            return 1 + (1000 if 1 <= a <= n and 1 <= b <= n else 0)
        m.Minimize(sum(w2(k) * y[k] for k in range(len(parcs)) if w2(k)))
        sv, st = run()
        if st != cp_model.OPTIMAL:
            raise Unfinished("tie-break")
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
    need(cc == cost and mm <= M, "a plan of the layered model does not simulate")
    for legs in routes:
        for hin, hout, body in route_segments(n, legs):
            s = g.start(hin, body[0])
            for x in body[1:]:
                s = g.step(s, x)
                need(s is not None, "a segment outside the grammar")
            need(g.accept(s, hout), "a segment outside the grammar")
        if phases:
            ph = [{("I", "I"): 0, ("G", "G"): 2}.get((hi, ho), 1) for hi, ho, _ in route_segments(n, legs)]
            need(ph == sorted(ph), "a plane out of template order")
    return cost, routes, journeys


def solve_highs(inst, M, g, pax_ok=None, phases=False, limit=600.0):
    """The same model solved by HiGHS without presolve (flowplan's HiGHS with presolve can call a feasible
    model infeasible): the least cost, or None. Only the value; use one solver per process."""
    import highspy
    t, p = inst["t"], inst["p"]
    G = len(inst["d"]) + 1
    arcs, parcs, SRC, SNK, zub = layered(inst, M, g, pax_ok, phases)
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("presolve", "off")
    h.setOptionValue("time_limit", float(limit))
    h.setOptionValue("mip_rel_gap", 0.0)
    h.setOptionValue("mip_abs_gap", 0.0)
    nP, nA = len(parcs), len(arcs)
    for (u, v, f, w) in parcs:
        h.addCol(float(w), 0, p, 0, [], [])
    for ub in zub:
        h.addCol(0.0, 0, ub, 0, [], [])
    h.changeColsIntegrality(nP + nA, list(range(nP + nA)), [highspy.HighsVarType.kInteger] * (nP + nA))
    po, pi = {}, {}
    for k, (u, v, f, w) in enumerate(parcs):
        po.setdefault(u, []).append(k)
        pi.setdefault(v, []).append(k)
    for node in set(po) | set(pi):
        rhs = p if node == SRC else (-p if node == SNK else 0)
        o, i = po.get(node, []), pi.get(node, [])
        h.addRow(rhs, rhs, len(o) + len(i), o + i, [1.0] * len(o) + [-1.0] * len(i))
    zo, zi = {}, {}
    for k, (a, ta, b, tb, fl) in enumerate(arcs):
        zo.setdefault((a, ta), []).append(nP + k)
        zi.setdefault((b, tb), []).append(nP + k)
    for node in set(zo) | set(zi):
        rhs = t if node == (0, 0) else (-t if node == (G, M) else 0)
        o, i = zo.get(node, []), zi.get(node, [])
        h.addRow(rhs, rhs, len(o) + len(i), o + i, [1.0] * len(o) + [-1.0] * len(i))
    proj = {}
    for k, (u, v, f, w) in enumerate(parcs):
        if f is not None:
            proj.setdefault(f, []).append(k)
    for f, ks in proj.items():
        h.addRow(-highspy.kHighsInf, 0, 1 + len(ks), [nP + f] + ks, [1.0] + [-1.0] * len(ks))
    h.run()
    st = h.getModelStatus()
    if st == highspy.HighsModelStatus.kInfeasible:
        return None
    need(st == highspy.HighsModelStatus.kOptimal, f"HiGHS: {h.modelStatusToString(st)}")
    return round(h.getInfo().objective_function_value)


def main_highs(kmax):
    """The lower bounds of Examples 5.1-5.3 and of the family of Example 5.4 by HiGHS (its own process)."""
    for name, (inst, M, F, expect) in EXAMPLES.items():
        got = {}
        for cname, g, kw in classes(inst):
            if cname in expect:
                got[cname] = solve_highs(inst, M, g, **kw)
        need(got == expect, f"Example {name} (HiGHS): {got}, expected {expect}")
        print(f"Example {name} (HiGHS): " + ", ".join(f"{k}: {'no plan' if v is None else v}" for k, v in got.items()), flush=True)
    for k in range(1, kmax + 1):
        inst = family_instance(k)
        d, db = inst["d"], inst["db"]
        g = Grammar("walk", d, db, L=2 * k - 2) if k > 1 else Grammar("simple", d, db)
        short = solve_highs(inst, 9 * k + 3, g)
        need(short is None, f"family k = {k} (HiGHS): {short}")
        print(f"family k = {k} (HiGHS): segments with at most {2 * k - 2} central flights: no plan of makespan {9 * k + 3}",
              flush=True)
    return 0


def route_segments(n, legs):
    out, body, hin = [], [], None
    hub = {0: "I", n + 1: "G"}
    for (a, b, ta, tb) in legs:
        if a in hub:
            hin, body = hub[a], []
        if b in hub:
            out.append((hin, hub[b], tuple(body)))
        else:
            body.append(b)
    return out


def full(inst, M, limit=600.0):
    """F(M) by flowplan's CP-SAT model on one worker; the plan is simulated."""
    d, db, c, D, t, p = inst["d"], inst["db"], inst["c"], inst["D"], inst["t"], inst["p"]
    try:
        r = FP._solve_cpsat(list(d), list(db), list(c), D, t, p, M, limit, workers=1)
    except RuntimeError as e:
        raise Unfinished(str(e))
    if r is not None:
        cc, mm = FP.simulate(list(d), list(db), list(c), D, t, p, r[1], r[2])
        need(cc == r[0] and mm <= M, "a flowplan plan does not simulate")
    return None if r is None else r[0]


def classes(inst):
    """The classes of section 5; R and R2 are the classes of Conjecture 6.1."""
    d, db = inst["d"], inst["db"]
    fwd = (lambda a, b: before(d, db, a, b))
    return [
        ("visits", Grammar("simple", d, db), {}),
        ("one central flight", Grammar("walk", d, db, L=1), {}),
        ("two central flights", Grammar("walk", d, db, L=2), {}),
        ("three central flights", Grammar("walk", d, db, L=3), {}),
        ("four central flights", Grammar("walk", d, db, L=4), {}),
        ("C_I -> C_G relays", Grammar("walk", d, db, hubs=IG), {}),
        ("C_I <-> C_G relays", Grammar("walk", d, db, hubs=IG | {("G", "I")}), {}),
        ("crossed walks", Grammar("chain", d, db), {}),
        ("crossed pairs", Grammar("pair", d, db), {}),
        ("shuttles", Grammar("shuttle", d, db), {}),
        ("two cities", Grammar("alt", d, db), {}),
        ("split+shuttle", Grammar("split+shuttle", d, db), {}),
        ("R2", Grammar("alt", d, db), dict(pax_ok=fwd, phases=True)),
        ("R", Grammar("split+shuttle", d, db), dict(pax_ok=fwd, phases=True)),
    ]


# --- the relay normal form ---------------------------------------------------------------------------


def chain_pos(ls):
    return {l: (pi, q) for pi, ch in enumerate(ls.chains) for q, l in enumerate(ch)}


def brings(ls, where, lam):
    if lam not in where:
        return False
    pi, q = where[lam]
    return ls.chains[pi][q + 1] != ls.succ[lam]


def takes(ls, where, lam):
    mu = ls.succ[lam]
    if mu is None or mu not in where:
        return False
    pi, q = where[mu]
    return ls.chains[pi][q - 1] != lam


def visit_stop(inst, ls, lam):
    return not inst.city(ls.legs[lam][0]) and not inst.city(ls.legs[ls.succ[lam]][1])


def stops(inst, ls):
    return [lam for lam, leg in enumerate(ls.legs) if inst.city(leg[1])]


def rebuild(ls, drop, newleg=None):
    order = [l for l in range(len(ls.legs)) if l not in drop]
    idx = {l: i for i, l in enumerate(order)}
    legs = [ls.legs[l] for l in order]
    if newleg is not None:
        legs[idx[newleg[0]]] = newleg[1]
    return AC.LS(legs, [None if ls.succ[l] is None else idx[ls.succ[l]] for l in order],
                 [None if ls.pred[l] is None else idx[ls.pred[l]] for l in order],
                 [[idx[l] for l in ch] for ch in ls.chains])


def delete_diagonal(inst, ls):
    for l, (a, b, e, f) in enumerate(ls.legs):
        if inst.city(a) and a == b:
            P, S = ls.pred[l], ls.succ[l]
            ls.succ[P], ls.pred[S] = S, P
            ls.chains = [[x for x in ch if x != l] for ch in ls.chains]
            return rebuild(ls, {l}), True
    return ls, False


def cut_journey(inst, ls):
    """Lemma 2.2: a chain that lands twice in a city waits there instead."""
    for pi, ch in enumerate(ls.chains):
        seen = {}
        for q, l in enumerate(ch):
            x = ls.legs[l][1]
            if inst.city(x):
                if x in seen:
                    ls.chains[pi] = ch[:seen[x] + 1] + ch[q + 1:]
                    return True
                seen[x] = q
    return False


def remove_idle(inst, ls, strict=True):
    """Lemma 2.1: one idle relay stop removed (shortcut a -> b, or both legs vanish if a = b)."""
    where = chain_pos(ls)
    for lam in stops(inst, ls):
        if visit_stop(inst, ls, lam) or brings(ls, where, lam) or takes(ls, where, lam):
            continue
        mu = ls.succ[lam]
        a, x, e, f = ls.legs[lam]
        _, b, e2, f2 = ls.legs[mu]
        if a != b:
            w = inst.dur(a, b)
            need(w is not None, "no flight for the shortcut")
            if strict:
                need(e + w <= f2, "(AΔ) shortcut longer than the two legs")
            S = ls.succ[mu]
            ls.succ[lam] = S
            if S is not None:
                ls.pred[S] = lam
            ls.chains = [[l for l in ch if l != mu] for ch in ls.chains]
            return rebuild(ls, {mu}, (lam, (a, b, e, e + w))), "shortcut"
        P, S = ls.pred[lam], ls.succ[mu]
        need(P is not None and S is not None, "a vanishing stop at the end of a route")
        ls.succ[P], ls.pred[S] = S, P
        ls.chains = [[l for l in ch if l not in (lam, mu)] for ch in ls.chains]
        return rebuild(ls, {lam, mu}), "vanish"
    return ls, None


def relay_normal_form(inst, ls, p, t, stats):
    while True:
        ls, did = delete_diagonal(inst, ls)
        if not did:
            break
        stats["diagonal legs deleted"] += 1
    while True:
        sub = Counter()
        ls = AC.normalize(inst, ls, p, t, sub)
        for k, v in sub.items():
            stats[f"Lemma 1.4 moves ({k})"] += v
        if cut_journey(inst, ls):
            AC.check_ls(inst, ls, p, t)
            stats["journeys cut"] += 1
            continue
        ls, kind = remove_idle(inst, ls)
        if kind is None:
            return ls
        AC.check_ls(inst, ls, p, t)
        stats[f"idle stops removed ({kind})"] += 1


def landings(inst, ls):
    return Counter(b for (a, b, e, f) in ls.legs if inst.city(b))


def check_rnf(inst, ls0, ls, p, t, stats):
    """Theorem 2.3 and Corollary 2.4."""
    AC.check_ls(inst, ls, p, t)
    AC.check_normal(inst, ls)
    L0, L1 = landings(inst, ls0), landings(inst, ls)
    need(all(L1[x] <= L0[x] for x in L1), "Theorem 2.3: landings not a sub-multiset")
    M0 = max(f for (_, _, _, f) in ls0.legs)
    need(all(f <= M0 for (_, _, _, f) in ls.legs), "Theorem 2.3: a leg arrives after the plan's makespan")
    need(all(not (inst.city(a) and a == b) for (a, b, e, f) in ls.legs), "Theorem 2.3: a diagonal leg")
    for ch in ls.chains:
        xs = [ls.legs[l][1] for l in ch if inst.city(ls.legs[l][1])]
        need(len(xs) == len(set(xs)), "Theorem 2.3: a journey lands twice in a city")
    where = chain_pos(ls)
    for lam in stops(inst, ls):
        br, tk = brings(ls, where, lam), takes(ls, where, lam)
        need(not (br and tk), "Theorem 2.3: a stop brings and takes")
        if visit_stop(inst, ls, lam):
            continue
        stats["relay stops"] += 1
        need(br or tk, "Theorem 2.3: an idle relay stop")
        mu = ls.succ[lam]
        need((mu in where) == tk, "Corollary 2.4: the leg after a relay stop is loaded iff the stop takes")
        need((lam in where) == br, "Corollary 2.4: the leg into a relay stop is loaded iff the stop brings")
        if mu in where and inst.city(ls.legs[mu][1]):
            need(brings(ls, where, mu), "Corollary 2.4: a passenger rides two legs of a relay")
    # Corollary 2.4(e): a loaded central leg lies on a relay, or on a loop without a hub (zero durations only)
    routes, loops = AC.orbits(ls)
    hubless = {l for cyc in loops if all(inst.city(ls.legs[x][1]) for x in cyc) for l in cyc}
    for l in where:
        a, b = ls.legs[l][0], ls.legs[l][1]
        if inst.city(a) and inst.city(b) and l in hubless:
            need(ls.legs[l][2] == ls.legs[l][3], "Corollary 2.4(e): a loop without a hub that lasts")
            stats["loaded central legs on loops without a hub"] += 1
    # Corollary 2.4(c): a loaded leg between two central cities is the whole ride of its passenger on it
    for ch in ls.chains:
        for q, l in enumerate(ch):
            a, b = ls.legs[l][0], ls.legs[l][1]
            if inst.city(a) and inst.city(b):
                stats["loaded central legs"] += 1
                need(ls.succ[ch[q - 1]] != l and ls.succ[l] != ch[q + 1], "Corollary 2.4: a central ride longer than one leg")


def ls_to_plan(ls):
    routes, loops = AC.orbits(ls)
    if loops:
        return None
    pos, R = {}, []
    for q, r in enumerate(routes):
        R.append([tuple(ls.legs[l]) for l in r])
        for j, l in enumerate(r):
            pos[l] = (q, j)
    return R, [[pos[l] for l in ch] for ch in ls.chains]


def sym_table(inst):
    """The table as flowplan reads it, or None if it has a zero or an asymmetric off-diagonal entry."""
    n, D = inst.n, inst.D
    if any(D[a][b] <= 0 or D[a][b] != D[b][a] for a in range(n) for b in range(n) if a != b):
        return None
    if any(x <= 0 for x in inst.d + inst.db):
        return None
    return [[D[a][b] if a != b else 0 for b in range(n)] for a in range(n)]


def main_rnf(trials, seed, zero):
    rng, stats = random.Random(seed), Counter()
    for _ in range(trials):
        fam = "crossed" if rng.random() < 0.8 else "aligned"
        inst, p, t, ls = AC.draw(rng, "atri", zero, family=fam)
        ls0 = ls.copy()
        AC.check_ls(inst, ls0, p, t)
        ls1 = relay_normal_form(inst, ls.copy(), p, t, stats)
        check_rnf(inst, ls0, ls1, p, t, stats)
        stats[f"leg systems ({fam})"] += 1
        stats["legs before"] += len(ls0.legs)
        stats["legs after"] += len(ls1.legs)
        D = sym_table(inst)
        pl = ls_to_plan(ls1)
        if D is not None and pl is not None:
            c1, m1 = FP.simulate(inst.d, inst.db, inst.c, D, t, p, pl[0], pl[1])
            c0, m0 = AC.cost_makespan(inst, ls0)
            need(c1 <= c0 and m1 <= m0, "the normal form simulates worse")
            stats["simulated by flowplan"] += 1
    print(f"relay normal form, seed {seed}, zero probability {zero}: every claim holds")
    for k in sorted(stats):
        print(f"  {k}: {stats[k]}")
    return 0


def main_rnfflow(trials, seed, procs):
    """Theorem 2.3 on plans of the flow model (random weights on the flights) of crossed (AΔ) instances."""
    from concurrent.futures import ProcessPoolExecutor
    rng = random.Random(seed)
    jobs = [(draw_crossed(rng, ns=(2, 3, 4)), rng.randrange(1 << 30)) for _ in range(trials)]
    stats = Counter()
    with ProcessPoolExecutor(max_workers=procs) as ex:
        for st in ex.map(rnfflow_one, jobs):
            stats.update(st)
    print(f"relay normal form on flow-model plans, seed {seed}: every claim holds")
    for k in sorted(stats):
        print(f"  {k}: {stats[k]}")
    return 0


def rnfflow_one(job):
    inst, s = job
    rng = random.Random(s)
    d, db, c, D, t, p = inst["d"], inst["db"], inst["c"], inst["D"], inst["t"], inst["p"]
    n = len(d)
    stats = Counter()
    lo = min(d[i] + db[i] for i in range(n))
    wt = {(a, b): rng.randint(-3, 9) if 1 <= a <= n and 1 <= b <= n else rng.randint(0, 9)
          for a in range(n + 2) for b in range(n + 2)}
    M = (2 * math.ceil(t / p) - 1) * lo + rng.randint(0, lo)  # every passenger can cross at the fastest city
    r = solve(inst, M, Grammar("walk", d, db), weights=lambda a, b: wt[(a, b)])
    if r is None:
        stats["levels without a plan"] += 1
        return stats
    Dfull = [[D[a][b] if a != b else 1 for b in range(n)] for a in range(n)]
    ai = AC.Inst(d, db, c, Dfull)
    ls0 = AC.from_routes(r[1], r[2])
    ls1 = relay_normal_form(ai, ls0.copy(), p, t, stats)
    check_rnf(ai, ls0, ls1, p, t, stats)
    pl = ls_to_plan(ls1)
    c1, m1 = FP.simulate(d, db, c, D, t, p, pl[0], pl[1])
    need(c1 <= r[0] and m1 <= max(leg[3] for legs in r[1] for leg in legs), "the normal form simulates worse")
    stats["plans"] += 1
    stats["plans with a central leg"] += any(1 <= a <= n and 1 <= b <= n for legs in r[1] for (a, b, e, f) in legs)
    return stats


def main_ablate(trials, seed, zero):
    """(T) only: the idle-stop removal is attempted without the (AΔ) check, then compared."""
    rng, longer, removed = random.Random(seed), 0, 0
    for _ in range(trials):
        inst, p, t, ls = AC.draw(rng, "hub", zero, family="crossed")
        ls = AC.normalize(inst, ls, p, t)
        while True:
            where = chain_pos(ls)
            cand = [lam for lam in stops(inst, ls) if not visit_stop(inst, ls, lam) and not brings(ls, where, lam)
                    and not takes(ls, where, lam) and ls.legs[lam][0] != ls.legs[ls.succ[lam]][1]]
            if not cand:
                break
            lam = cand[0]
            mu = ls.succ[lam]
            a, e = ls.legs[lam][0], ls.legs[lam][2]
            b, f2 = ls.legs[mu][1], ls.legs[mu][3]
            removed += 1
            if e + inst.dur(a, b) > f2:
                longer += 1
                break
            ls, _ = remove_idle(inst, ls, strict=False)
    print(f"ablation (tables with (T) only), seed {seed}: {longer} of {removed} idle relay stops have a longer shortcut")
    return 0 if longer > 0 else 1


# --- templates ---------------------------------------------------------------------------------------


def earliest(dur, walks, journeys):
    """Earliest-start schedule of an ordered configuration: {(plane, index): (depart, arrive)}, None if
    the precedence graph (plane order, journey order) has a cycle."""
    preds = {(q, j): ([(q, j - 1)] if j else []) for q, w in enumerate(walks) for j in range(len(w))}
    for jr in journeys:
        for a, b in zip(jr, jr[1:]):
            preds[b].append(a)
    indeg = {x: len(v) for x, v in preds.items()}
    succs = {x: [] for x in preds}
    for x, v in preds.items():
        for y in v:
            succs[y].append(x)
    order, stack = [], [x for x, k in indeg.items() if k == 0]
    while stack:
        x = stack.pop()
        order.append(x)
        for y in succs[x]:
            indeg[y] -= 1
            if indeg[y] == 0:
                stack.append(y)
    if len(order) != len(preds):
        return None
    times = {}
    for x in order:
        a, b = walks[x[0]][x[1]]
        dep = max([times[y][1] for y in preds[x]], default=0)
        times[x] = (dep, dep + dur(a, b))
    return times


def heaviest_path(dur, walks, journeys):
    """The heaviest path of the precedence graph, by a separate recursion (memoised longest path)."""
    preds = {(q, j): ([(q, j - 1)] if j else []) for q, w in enumerate(walks) for j in range(len(w))}
    for jr in journeys:
        for a, b in zip(jr, jr[1:]):
            preds[b].append(a)
    memo = {}

    def best(x, depth=0):
        if x not in memo:
            need(depth < 10000, "recursion")
            a, b = walks[x[0]][x[1]]
            memo[x] = dur(a, b) + max([best(y, depth + 1) for y in preds[x]], default=0)
        return memo[x]
    return max(best(x) for x in preds)


def segment_phase(n, w, seg):
    h0, h1 = w[seg[0]][0], w[seg[-1]][1]
    return 0 if (h0, h1) == (0, 0) else 2 if (h0, h1) == (n + 1, n + 1) else 1


def walk_segments(n, w):
    out, cur = [], []
    for j, (a, b) in enumerate(w):
        cur.append(j)
        if b in (0, n + 1):
            out.append(cur)
            cur = []
    return out


def template_order(n, walks, journeys):
    """Definition 4.1: every plane's C_I -> C_I segments first, C_G -> C_G segments last, each group and
    the middle in the plane's order."""
    nw, remap = [], {}
    for q, w in enumerate(walks):
        segs = walk_segments(n, w)
        new = []
        for ph in (0, 1, 2):
            for s in segs:
                if segment_phase(n, w, s) == ph:
                    for j in s:
                        remap[(q, j)] = (q, len(new))
                        new.append(w[j])
        nw.append(new)
    return nw, [[remap[x] for x in jr] for jr in journeys]


def in_template_order(n, walks):
    return all([segment_phase(n, w, s) for s in walk_segments(n, w)] == sorted(segment_phase(n, w, s) for s in walk_segments(n, w))
               for w in walks)


EX44 = dict(d=[1, 3, 3], db=[8, 8, 6], c=[9, 3, 6], D=[[0, 2, 2], [2, 0, 2], [2, 2, 0]], t=1, p=1,
            routes=[[(0, 1, 0, 1), (1, 4, 1, 9), (4, 3, 10, 16), (3, 0, 16, 19), (0, 1, 19, 20), (1, 2, 20, 22),
                     (2, 0, 22, 25), (0, 2, 26, 29), (2, 4, 29, 37)]],
            journeys=[[(0, 0), (0, 5), (0, 8)]])


def check_ex44():
    """Example 4.4: a plan in relay normal form whose segments, in template order, have a cyclic precedence graph."""
    x = EX44
    need(atri_sym(x["d"], x["db"], x["D"]) and before(x["d"], x["db"], 1, 3), "Example 4.4: (AΔ), 1 before 3")
    cc, mm = FP.simulate(x["d"], x["db"], x["c"], x["D"], x["t"], x["p"], x["routes"], x["journeys"])
    inst = AC.Inst(x["d"], x["db"], x["c"], [[r if r else 1 for r in row] for row in x["D"]])
    ls = AC.from_routes(x["routes"], x["journeys"])
    st = Counter()
    ls1 = relay_normal_form(inst, ls.copy(), 1, 1, st)
    need(ls1.legs == ls.legs and ls1.chains == ls.chains, "Example 4.4 is not in relay normal form")
    walks = [[(a, b) for (a, b, e, f) in r] for r in x["routes"]]
    w2, j2 = template_order(3, walks, x["journeys"])
    need(earliest(FP.durations(x["d"], x["db"], x["D"]), w2, j2) is None, "Example 4.4: no cycle")
    return cc, mm


def main_template(trials, seed, zero):
    cc, mm = check_ex44()
    print(f"Example 4.4: the plan (cost {cc}, makespan {mm}) is in relay normal form; in template order its "
          f"precedence graph has a cycle")
    rng, stats = random.Random(seed), Counter()
    for _ in range(trials):
        inst, p, t, ls = AC.draw(rng, "atri", 0.0, family="crossed")
        D = sym_table(inst)
        if D is None:
            continue
        ls = relay_normal_form(inst, ls, p, t, Counter())
        pl = ls_to_plan(ls)
        if pl is None:
            continue
        routes, journeys = pl
        n = inst.n
        dur = FP.durations(inst.d, inst.db, D)
        walks = [[(a, b) for (a, b, e, f) in r] for r in routes]
        M0 = max(r[-1][3] for r in routes)
        # Proposition 4.3 on the plan itself (any order): its earliest schedule is no later than the plan
        tm = earliest(dur, walks, journeys)
        need(tm is not None, "a plan has a cyclic precedence graph")
        v0 = max(tm[x][1] for x in tm)
        need(v0 <= M0 and v0 == heaviest_path(dur, walks, journeys), "Proposition 4.3 on a plan")
        stats["plans: earliest schedule <= makespan"] += 1
        stats["plans already in template order"] += in_template_order(n, walks)
        # Proposition 4.2 on the template order of its configuration
        w2, j2 = template_order(n, walks, journeys)
        tm2 = earliest(dur, w2, j2)
        if tm2 is None:
            stats["template order: cyclic precedence graph"] += 1
            continue
        R2 = [[(a, b) + tm2[(q, j)] for j, (a, b) in enumerate(w)] for q, w in enumerate(w2)]
        c2, m2 = FP.simulate(inst.d, inst.db, inst.c, D, t, p, R2, j2)
        need(c2 == AC.cost_makespan(inst, ls)[0], "the template does not have the configuration's landings")
        need(m2 == max(tm2[x][1] for x in tm2) == heaviest_path(dur, w2, j2), "Proposition 4.2: makespan != heaviest path")
        stats["templates simulated"] += 1
        stats["template later than the plan"] += m2 > M0
        stats["template no later than the plan"] += m2 <= M0
    print(f"templates, seed {seed}: every claim holds")
    for k in sorted(stats):
        print(f"  {k}: {stats[k]}")
    return 0


# --- the examples and the study ----------------------------------------------------------------------

EXAMPLES = {
    # name: instance, level M, F(M), {class: least cost at M (None: no plan)}
    "5.1": (dict(d=[7, 9, 10], db=[6, 9, 2], c=[2, 8, 7], D=[[0, 11, 4], [11, 0, 10], [4, 10, 0]], t=5, p=3), 30, 50,
            {"visits": None, "two central flights": None, "shuttles": 50, "R2": 50, "R": 50}),
    "5.2": (dict(d=[1, 4, 12], db=[11, 12, 7], c=[1, 0, 6], D=[[0, 3, 11], [3, 0, 8], [11, 8, 0]], t=7, p=3), 52, 19,
            {"visits": None, "C_I -> C_G relays": None, "C_I <-> C_G relays": None, "shuttles": 19, "R2": 19, "R": 19}),
    "5.3": (dict(d=[3, 10, 11], db=[10, 5, 9], c=[9, 2, 0], D=[[0, 13, 9], [13, 0, 6], [9, 6, 0]], t=4, p=3), 30, 31,
            {"visits": None, "crossed walks": None, "crossed pairs": None, "shuttles": None, "one central flight": 31,
             "R2": 31, "R": 31}),
}


def main_examples():
    for name, (inst, M, F, expect) in EXAMPLES.items():
        need(atri_sym(inst["d"], inst["db"], inst["D"]) and crossed_pairs(inst["d"], inst["db"]), f"Example {name}: (AΔ), crossed")
        f = full(inst, M)
        need(f == F, f"Example {name}: F({M}) = {f}, expected {F}")
        got = {}
        for cname, g, kw in classes(inst):
            if cname in expect:
                r = solve(inst, M, g, **kw)
                got[cname] = None if r is None else r[0]
        need(got == expect, f"Example {name}: classes {got}, expected {expect}")
        print(f"Example {name}: F({M}) = {F}; " + ", ".join(f"{k}: {'no plan' if v is None else v}" for k, v in got.items()), flush=True)
    return 0


def steps(R, lo, hi):
    vals = {lo: None, hi: R(hi)}

    def rec(a, b):
        if vals[a] == vals[b] or b - a == 1:
            return
        mid = (a + b) // 2
        vals[mid] = R(mid)
        rec(a, mid)
        rec(mid, b)
    rec(lo, hi)
    ks = sorted(vals)
    return [(b, vals[b]) for a, b in zip(ks, ks[1:]) if vals[a] != vals[b]]


def front_one(args):
    inst, = args
    d, db, c, t, p = inst["d"], inst["db"], inst["c"], inst["t"], inst["p"]
    n = len(d)
    lo = min(d[i] + db[i] for i in range(n)) - 1
    H = min((2 * math.ceil(t / p) - 1) * (d[i] + db[i]) for i in range(n) if c[i] == min(c))
    front = steps(lambda M: full(inst, M), lo, H)
    need(front[-1][1] == (2 * t - p) * min(c), "the front does not reach (2t - p) c_min")
    out = []
    for M, F in front:
        vals = {}
        for cname, g, kw in classes(inst):
            r = solve(inst, M, g, plan=True, **kw)
            vals[cname] = None if r is None else r[0]
            need(vals[cname] is None or vals[cname] >= F, "a class below F")
            if cname == "visits" and vals[cname] == F:
                break
        out.append((M, F, vals))
    return inst, out


def main_front(count, seed, n, procs):
    from concurrent.futures import ProcessPoolExecutor
    rng = random.Random(seed)
    insts = [draw_crossed(rng, ns=(n,)) for _ in range(count)]
    fails, pts, aff = Counter(), 0, 0
    with ProcessPoolExecutor(max_workers=procs) as ex:
        for inst, out in ex.map(front_one, [(x,) for x in insts]):
            for M, F, vals in out:
                pts += 1
                if vals["visits"] == F:
                    continue
                aff += 1
                for k, v in vals.items():
                    if v != F:
                        fails[k] += 1
                if vals["R2"] != F or vals["R"] != F:
                    print("R OR R2 MISSES A FRONT POINT", inst, M, F, vals, flush=True)
    print(f"front sample, seed {seed}, n = {n}: {count} instances, {pts} front points, {aff} not reached by visits;"
          f" classes missing some of them: {dict(fails)}")
    return 0 if fails["R2"] == 0 and fails["R"] == 0 else 1


def family_instance(k):
    """Example 5.4: d = (1, 4), dbar = (3k + 2, 3k - 1), d_c = 3, c = (8, 4), p = k + 1, t = 2k + 1."""
    return dict(d=[1, 4], db=[3 * k + 2, 3 * k - 1], c=[8, 4], D=[[0, 3], [3, 0]], t=2 * k + 1, p=k + 1)


def main_validate(count, seed):
    """§1: the layered model with all words equals flowplan's F; with visits only, flowplan's F of the same
    instance without central flights; with visits in template order, the same as visits."""
    rng, levels = random.Random(seed), 0
    for _ in range(count):
        inst = draw_crossed(rng, ns=(2, 3), tmax=6, dmax=9)
        d, db, n = inst["d"], inst["db"], len(inst["d"])
        zero = dict(inst, D=[[0] * n for _ in range(n)])
        lo = min(d[i] + db[i] for i in range(n))
        for M in range(lo, lo + 12):
            a = full(inst, M)
            b = solve(inst, M, Grammar("walk", d, db))
            z = full(zero, M)
            v = solve(inst, M, Grammar("simple", d, db))
            w = solve(inst, M, Grammar("simple", d, db), phases=True)
            got = [None if x is None else x[0] for x in (b, v, w)]
            need(got == [a, z, z], f"layered model: {inst} M = {M}: F = {a}, F without central flights = {z}, got {got}")
            levels += 1
    print(f"layered model, seed {seed}: {count} instances, {levels} levels: all words = F, visits = F without central"
          f" flights = visits in template order")
    return 0


def main_family(kmax):
    """At M = 9k + 3: F, the class of segments with at most 2k - 2 central flights, and the shuttles from C_I
    to C_G (with the lengths of a least plan); the plan of the example is simulated."""
    for k in range(1, kmax + 1):
        inst = family_instance(k)
        d, db = inst["d"], inst["db"]
        need(atri_sym(d, db, inst["D"]) and before(d, db, 1, 2), "family: (AΔ) and 1 before 2")
        M = 9 * k + 3
        # the plan: k planes fly C_I 1 C_I (drop), C_I 2 C_G, C_G 2 C_G (pick); one flies C_I 2 (1 2)^(k-1) 1 C_G
        routes, journeys = [], []
        for q in range(k):
            routes.append([(0, 1, 0, 1), (1, 0, 1, 2), (0, 2, 2, 6), (2, 3, 6, 9 + 3 * k - 4 + 1 - 1),
                           (3, 2, 3 * k + 5, 6 * k + 4), (2, 3, 6 * k + 4, 9 * k + 3)])
        fix = []
        for q in range(k):
            r = routes[q]
            r[3] = (2, 3, 6, 6 + db[1])
            r[4] = (3, 2, 6 + db[1], 6 + 2 * db[1])
            r[5] = (2, 3, 6 + 2 * db[1], 6 + 3 * db[1])
            fix.append(r)
        sh = [(0, 2, 0, 4)]
        tau = 4
        for j in range(k - 1):
            sh += [(2, 1, tau, tau + 3), (1, 2, tau + 3, tau + 6)]
            tau += 6
        sh += [(2, 1, tau, tau + 3), (1, 3, tau + 3, tau + 3 + db[0])]
        routes = fix + [sh]
        S = k  # the shuttle plane
        # passengers: plane q's crossing A at 2 carries one; plane q's drop at 1 is fetched by the shuttle:
        # the first k - 1 of them to 2 (picked by planes' pick-ups), the last one to C_G; the shuttle's first
        # leg brings one to 2
        for q in range(k):
            journeys.append([(q, 2), (q, 3)])
        for j in range(k - 1):
            journeys.append([(j, 0), (S, 2 + 2 * j), (j + 1, 5)])
        journeys.append([(k - 1, 0), (S, len(sh) - 1)])
        journeys.append([(S, 0), (0, 5)])
        cc, mm = FP.simulate(d, db, inst["c"], inst["D"], inst["t"], inst["p"], routes, journeys)
        need(mm == M, f"family k = {k}: the plan ends at {mm}")
        f = full(inst, M)
        short = solve(inst, M, Grammar("walk", d, db, L=2 * k - 2) if k > 1 else Grammar("simple", d, db), plan=False)
        need(f == cc and (short is None or short[0] > f), f"family k = {k}: F = {f}, plan {cc}, short {short}")
        print(f"k = {k}: p = {k + 1}, t = {2 * k + 1}, M = {M}: the plan with a shuttle of {2 * k - 1} central flights "
              f"costs {cc} = F(M); segments with at most {2 * k - 2} central flights: "
              f"{'no plan' if short is None else short[0]}", flush=True)
    return 0


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else ""
    a = sys.argv[2:]
    if mode in ("rnf", "ablate", "template"):
        fn = {"rnf": main_rnf, "ablate": main_ablate, "template": main_template}[mode]
        return fn(int(a[0]), int(a[1]), float(a[2]) if len(a) > 2 else 0.0)
    if mode == "rnfflow":
        return main_rnfflow(int(a[0]), int(a[1]), int(a[2]) if len(a) > 2 else 4)
    if mode == "examples":
        return main_examples()
    if mode == "front":
        return main_front(int(a[0]), int(a[1]), int(a[2]) if len(a) > 2 else 3, int(a[3]) if len(a) > 3 else 4)
    if mode == "validate":
        return main_validate(int(a[0]), int(a[1]))
    if mode == "family":
        return main_family(int(a[0]))
    if mode == "highs":
        return main_highs(int(a[0]) if a else 4)
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main())
