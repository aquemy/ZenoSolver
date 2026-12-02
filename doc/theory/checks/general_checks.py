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
  swap      §10. `swap example`: Propositions 10.4, 10.5 and 10.7 (the closure under single swaps for 10.7; plans simulated, fronts enumerated, every forward
            chain checked against the critical fronts, the minimum-cut search, with ortools CP-SAT with the other
            chains fixed). Otherwise, on a family (see draw_family), plans with as many rides that are not forward
            as possible (levels M*, M* + 1, ...): the chains with such a ride replaced one at a time, by the
            shortcut through their critical units or by any forward chain the search finds (Lemma 10.3), in another
            decomposition of the flow when the current one has none, after a neutral swap when no chain of the
            flow has one; the cut condition checked by a minimum cut after every swap; the final forward system
            flown by p(C) planes (CP-SAT) and simulated
  every     Conjecture 12.1: every chain of the flows of such plans that rides a flight that is not forward, in
            any decomposition, against the search of Lemma 10.3
  q34       (needs ortools) Question 3.4 on a family: the least makespan of all plans against plans with forward
            passengers
  pairs     (needs ortools) the same on every two-city crossed instance with hub durations up to K, five (p, t)
  lp        (needs highspy; its own process) §11. `lp example`: Example 11.1, certified in rational arithmetic.
            Otherwise, on a family, the least fractional number of planes at sampled levels for all passenger
            flights, forward ones and exact ones, split by whether the cities are pairwise crossed
  fully     §14 (pairwise crossed cities). `fully example`: Example 14.5 (six fronts against every forward chain)
            and Proposition 14.6 (the counterexample to Conjecture 12.1: plan simulated, minimum cuts, every front
            enumerated, the ten listed critical fronts against every forward chain, no other chain able to replace
            kappa (all_replacements), the work bound 11 reached by a forward flow, the chains of the flow with a
            forward swap (22 of 23) and the forward swaps of pi_1; with ortools CP-SAT with the other chains fixed,
            the least blocking set, least makespans, the swaps that reach a forward flow). `fully dominate n K extra maxlegs`: Theorem 14.3 on every
            instance with n pairwise crossed cities and hub durations up to K (record chains against every front on
            tight tables; elsewhere the chains no forward chain dominates). `fully relax K Mmax` (needs highspy):
            the windowed relaxation of §14.3 on every two-city instance and chain C_I -> 2 -> 1 -> C_G (with
            `nowin`, without the windows). `fully search tmin tmax k` (needs ortools): CP-SAT for flows in which
            the chain of Proposition 14.6 has no forward swap (counter_search), every flow found checked by
            check_counter (with `pifwd`, the other chains on forward flights)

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
       python3 general_checks.py swap example
       python3 general_checks.py swap <family> <count> <seed> <processes> <nmin> <nmax> <K> [levels]
       python3 general_checks.py every <family> <count> <seed> <processes> <nmin> <nmax> <K> [levels]
       python3 general_checks.py q34 <family> <count> <seed> <processes> <nmin> <nmax> <K>
       python3 general_checks.py pairs <K> [processes]
       python3 general_checks.py lp example
       python3 general_checks.py lp <family> <count> <seed> <processes> <nmin> <nmax> <K>
       python3 general_checks.py fully example
       python3 general_checks.py fully dominate <n> <K> <extra> <maxlegs> [processes]
       python3 general_checks.py fully relax <K> <Mmax> [processes] [nowin]
       python3 general_checks.py fully search <tmin> <tmax> <k> [processes] [pifwd]
families: line, l1, metric, tree, chord, and each with the suffix _total (cities pairwise crossed)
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

# --- §10: one chain at a time (single swaps, critical fronts) ------------------------------------------


class MinCut:
    """Dinic's maximum flow, for the minimum cuts of §10."""
    INF = 10 ** 9

    def __init__(self, N):
        self.N = N
        self.g = [[] for _ in range(N)]

    def add(self, u, v, c):
        self.g[u].append([v, c, len(self.g[v])])
        self.g[v].append([u, 0, len(self.g[u]) - 1])

    def _bfs(self, s, t):
        self.lv = [-1] * self.N
        self.lv[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v, c, r in self.g[u]:
                if c > 0 and self.lv[v] < 0:
                    self.lv[v] = self.lv[u] + 1
                    q.append(v)
        return self.lv[t] >= 0

    def _dfs(self, u, t, f):
        if u == t:
            return f
        while self.it[u] < len(self.g[u]):
            e = self.g[u][self.it[u]]
            v, c, r = e
            if c > 0 and self.lv[v] == self.lv[u] + 1:
                d = self._dfs(v, t, min(f, c))
                if d > 0:
                    e[1] -= d
                    self.g[v][r][1] += d
                    return d
            self.it[u] += 1
        return 0

    def maxflow(self, s, t):
        flow = 0
        while self._bfs(s, t):
            self.it = [0] * self.N
            while True:
                f = self._dfs(s, t, self.INF)
                if f == 0:
                    break
                flow += f
        return flow


def waiting_counts(chains, M, G):
    """Number of chains waiting at (location, tau) over [tau, tau + 1]."""
    w = Counter()
    for legs in chains:
        tau = 0
        for (a, b, s, r) in legs:
            for u in range(tau, s):
                w[(a, u)] += 1
            tau = r
        for u in range(tau, M):
            w[(G, u)] += 1
    return w


def min_waitcross(inst, M, chains, ins=(), outs=(), w=None):
    """The least number of chains waiting across a front T (T(C_I) >= 0, T(C_G) <= M - 1), over the fronts whose
    region contains the nodes `ins` and not the nodes `outs`: a minimum cut in the closure network (a region is a
    set of nodes closed under earlier times and under the tails of flight arcs into it; Lemma 3.1's proof)."""
    n = len(inst["d"])
    G = n + 1
    dur = FP.durations(list(inst["d"]), list(inst["db"]), inst["D"])
    L = n + 2
    idx = lambda c, s: c * (M + 1) + s  # noqa: E731
    S, Z = L * (M + 1), L * (M + 1) + 1
    net = MinCut(L * (M + 1) + 2)
    if w is None:
        w = waiting_counts(chains, M, G)
    for c in range(L):
        for s in range(M):
            net.add(idx(c, s + 1), idx(c, s), MinCut.INF)
            if w[(c, s)]:
                net.add(idx(c, s), idx(c, s + 1), w[(c, s)])
    for a in range(L):
        for b in range(L):
            dd = dur(a, b)
            if dd is not None:
                for s in range(M + 1 - dd):
                    net.add(idx(b, s + dd), idx(a, s), MinCut.INF)
    net.add(S, idx(0, 0), MinCut.INF)
    net.add(idx(G, M), Z, MinCut.INF)
    for (c, s) in ins:
        net.add(S, idx(c, s), MinCut.INF)
    for (c, s) in outs:
        if s <= M:
            net.add(idx(c, s), Z, MinCut.INF)
    return net.maxflow(S, Z)


def all_fronts(inst, M):
    """Every front (tuple over the locations) with T(C_I) >= 0 and T(C_G) <= M - 1, by depth-first search."""
    n = len(inst["d"])
    G = n + 1
    dur = FP.durations(list(inst["d"]), list(inst["db"]), inst["D"])
    out = []

    def rec(T):
        a = len(T)
        if a == n + 2:
            out.append(tuple(T))
            return
        lo, hi = (0 if a == 0 else -1), (M - 1 if a == G else M)
        for b in range(a):
            w = dur(a, b)
            if w is not None:
                lo, hi = max(lo, T[b] - w), min(hi, T[b] + w)
        for v in range(lo, hi + 1):
            rec(T + [v])
    rec([])
    return out


def leaves_by_flight(legs, T):
    return any(s <= T[a] and r > T[b] for (a, b, s, r) in legs)


def forward_chains(inst, M):
    """Every forward chain from (C_I, 0) to (C_G, M), as legs (a, b, dep, arr) (enumeration; tiny instances)."""
    n = len(inst["d"])
    G = n + 1
    dur = FP.durations(list(inst["d"]), list(inst["db"]), inst["D"])
    fo = fwd_flight(inst)
    res = []

    def rec(x, tau, legs):
        for b in range(1, n + 2):
            if fo(x, b):
                w = dur(x, b)
                for s in range(tau, M - w + 1):
                    nl = legs + [(x, b, s, s + w)]
                    if b == G:
                        res.append(nl)
                    else:
                        rec(b, s + w, nl)
    rec(0, 0, [])
    return res


def waits_of(legs, M, G):
    out, tau = [], 0
    for (a, b, s, r) in legs:
        out += [(a, u) for u in range(tau, s)]
        tau = r
    return out + [(G, u) for u in range(tau, M)]


def critical_units(inst, M, chains, i, p):
    """The units of waiting (a, tau) of chain i that a critical front crosses (one whose region the other chains
    cross by waiting exactly t - p - 1 times)."""
    G = len(inst["d"]) + 1
    t = len(chains)
    rest = chains[:i] + chains[i + 1:]
    base = min_waitcross(inst, M, rest)
    need(base >= t - p - 1, "the cut condition fails")
    if base > t - p - 1:
        return []
    return [(a, u) for (a, u) in waits_of(chains[i], M, G)
            if min_waitcross(inst, M, rest, ins=[(a, u)], outs=[(a, u + 1)]) == t - p - 1]


def shortcut(inst, M, kappa, units):
    """The forward chain through the critical units of kappa in time order (waiting at each location from its
    first to its last critical time, flying directly and as late as possible between them), or None when two
    consecutive locations are not joined by a forward flight (C_I to C_G goes through kappa's first city)."""
    n = len(inst["d"])
    G = n + 1
    dur = FP.durations(list(inst["d"]), list(inst["db"]), inst["D"])
    fo = fwd_flight(inst)
    runs = []
    for (a, u) in units:
        if runs and runs[-1][0] == a:
            runs[-1][2] = u
        else:
            runs.append([a, u, u])
    if not runs or runs[0][0] != 0:
        runs.insert(0, [0, 0, -1])
    if runs[-1][0] != G:
        runs.append([G, M, M])
    if any(not (fo(x[0], y[0]) or (x[0] == 0 and y[0] == G)) for x, y in zip(runs, runs[1:])):
        return None
    first = next(b for (a, b, s, r) in kappa if 1 <= b <= n)
    legs = []
    for (a, lo_a, hi_a), (b, lo_b, hi_b) in zip(runs, runs[1:]):
        hop = dur(0, first) + dur(first, G) if (a, b) == (0, G) else dur(a, b)
        dep = lo_b - hop
        need(dep >= hi_a + 1 and dep >= 0, "shortcut timing")  # kappa's own route takes >= hop, by (AΔ)
        if (a, b) == (0, G):
            legs += [(0, first, dep, dep + dur(0, first)), (first, G, dep + dur(0, first), lo_b)]
        else:
            legs.append((a, b, dep, lo_b))
    return legs


def forward_replacement(inst, M, chains, i, p, w_rest=None, rng=None):
    """Some forward chain kappa' with chains - kappa_i + kappa' meeting the cut condition with p, or None: the
    forward flight arcs that leave the region of a critical front are forbidden (one minimum cut each), and a
    forward chain avoiding them is searched from (C_I, 0) (Lemma 10.3). With rng, a random one: a random walk on
    the allowed arcs among the nodes from which (C_G, M) can be reached."""
    n = len(inst["d"])
    G = n + 1
    t = len(chains)
    dur = FP.durations(list(inst["d"]), list(inst["db"]), inst["D"])
    fo = fwd_flight(inst)
    if w_rest is None:
        w_rest = waiting_counts(chains[:i] + chains[i + 1:], M, G)
    crit = min_waitcross(inst, M, None, w=w_rest) == t - p - 1
    succ = {}
    for a in range(n + 2):
        for b in range(n + 2):
            if fo(a, b):
                w = dur(a, b)
                for s in range(M + 1 - w):
                    if not crit or min_waitcross(inst, M, None, ins=[(a, s)], outs=[(b, s + w)], w=w_rest) > t - p - 1:
                        succ.setdefault((a, s), []).append((b, s + w))
    moves = lambda u: ([(u[0], u[1] + 1)] if u[1] < M else []) + succ.get(u, [])  # noqa: E731
    if rng is not None:
        good = set()
        for tau in range(M, -1, -1):
            for c in range(n + 2):
                if (c, tau) == (G, M) or any(v in good for v in moves((c, tau))):
                    good.add((c, tau))
        if (0, 0) not in good:
            return None
        u, path = (0, 0), [(0, 0)]
        while u != (G, M):
            u = rng.choice([v for v in moves(u) if v in good])
            path.append(u)
        return [(c, c2, s, s2) for (c, s), (c2, s2) in zip(path, path[1:]) if c2 != c]
    prev = {(0, 0): None}
    q = deque([(0, 0)])
    while q:
        u = q.popleft()
        for v in moves(u):
            if v not in prev:
                prev[v] = u
                q.append(v)
    if (G, M) not in prev:
        return None
    path, v = [], (G, M)
    while v is not None:
        path.append(v)
        v = prev[v]
    path.reverse()
    return [(c, c2, s, s2) for (c, s), (c2, s2) in zip(path, path[1:]) if c2 != c]


def cpsat_with_fixed(inst, M, chains, free, p, limit=300.0, plan=False):
    """CP-SAT, independent of the minimum cuts: the chains outside `free` are fixed, the free ones are replaced by
    a flow of len(free) units on forward flights, and p planes must fly everything. With plan, the plan is
    decomposed, simulated and returned (routes, journeys); otherwise True / False."""
    from ortools.sat.python import cp_model
    d, db, D = inst["d"], inst["db"], inst["D"]
    t = len(chains)
    n, arcs, out_arcs, in_arcs, nodes = FP._structure(list(d), list(db), D, t, p, M)
    G = n + 1
    fo = fwd_flight(inst)
    fixed = [c for k, c in enumerate(chains) if k not in free]
    cnt = Counter((a, s, b, r) for legs in fixed for (a, b, s, r) in legs)
    w = waiting_counts(fixed, M, G)
    u = len(free)
    m = cp_model.CpModel()
    y = [m.NewIntVar(0, p, "") for _ in arcs]
    z = [m.NewIntVar(0, u if (not fl or fo(a, b)) else 0, "") for (a, ta, b, tb, fl) in arcs]
    for var, units in ((y, p), (z, u)):
        for node in nodes:
            rhs = units if node == (0, 0) else (-units if node == (G, M) else 0)
            m.Add(sum(var[k] for k in out_arcs.get(node, [])) - sum(var[k] for k in in_arcs.get(node, [])) == rhs)
    for k, (a, ta, b, tb, fl) in enumerate(arcs):
        if fl:
            m.Add(y[k] >= z[k] + cnt[(a, ta, b, tb)])
    sv = cp_model.CpSolver()
    sv.parameters.num_workers = 1
    sv.parameters.max_time_in_seconds = limit
    st = sv.Solve(m)
    if st == cp_model.INFEASIBLE:
        return None if plan else False
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        raise RC.Unfinished("cpsat_with_fixed")
    if not plan:
        return True
    Y = [sv.Value(v) for v in y]
    Z = [sv.Value(z[k]) + (cnt[(a, ta, b, tb)] if fl else w[(a, ta)]) for k, (a, ta, b, tb, fl) in enumerate(arcs)]
    routes, journeys = FP.decompose(n, arcs, Y, Z, p, t, M)
    cc, mm = FP.simulate(list(d), list(db), [0] * n, D, t, p, routes, journeys)
    need(mm <= M, "a plan of cpsat_with_fixed does not simulate")
    return routes, journeys


def example_swap():
    """Proposition 10.4: the instance (a line with gaps 3, 3, 3, 1 and a route of length 6 from C_I to city 3), the
    chains pi_1, pi_2, kappa, pi_4 of a plan with three planes (kappa = index 2), the three critical fronts, the
    other decomposition (suffixes of kappa and pi_4 exchanged at (3, 15)), and its forward swap with a plan."""
    G = 4
    inst = dict(d=[3, 6, 6], db=[7, 4, 1], D=[[0, 3, 6], [3, 0, 3], [6, 3, 0]], c=[0, 0, 0], t=4, p=3)
    A = [(0, 1, 2, 5), (1, 0, 5, 8), (0, 1, 8, 11), (1, G, 11, 18)]
    B = [(0, 1, 0, 3), (1, 2, 4, 7), (2, 1, 7, 10), (1, G, 11, 18)]
    Cp = [(0, 1, 0, 3), (1, 3, 3, 9), (3, 2, 9, 12), (2, 3, 12, 15), (3, G, 15, 16), (G, 3, 16, 17), (3, G, 17, 18)]
    Cq = [(0, 1, 0, 3), (1, 3, 3, 9), (3, 2, 9, 12), (2, G, 12, 16), (G, 3, 16, 17), (3, G, 17, 18)]
    return dict(
        inst=inst, M=18, k=2,
        chains=[[(0, 1, 8, 11), (1, G, 11, 18)],
                [(0, 1, 2, 5), (1, G, 11, 18)],
                [(0, 1, 0, 3), (1, 2, 4, 7), (2, 3, 12, 15), (3, G, 17, 18)],
                [(0, 1, 0, 3), (1, 3, 3, 9), (3, G, 15, 16)]],
        routes=[A, B, Cp],
        journeys=[[(0, 2), (0, 3)], [(0, 0), (1, 3)], [(1, 0), (1, 1), (2, 3), (2, 6)], [(2, 0), (2, 1), (2, 4)]],
        fronts=[(8, 11, 8, 5, 4), (9, 11, 10, 7, 6), (11, 11, 14, 15, 14)],
        other=[[(0, 1, 8, 11), (1, G, 11, 18)],
               [(0, 1, 2, 5), (1, G, 11, 18)],
               [(0, 1, 0, 3), (1, 2, 4, 7), (2, 3, 12, 15), (3, G, 15, 16)],
               [(0, 1, 0, 3), (1, 3, 3, 9), (3, G, 17, 18)]],
        swapped=[(0, 1, 0, 3), (1, 2, 4, 7), (2, G, 12, 16)],
        neutral=([(0, 3, 0, 6), (3, G, 6, 7)], [(0, 1, 0, 3), (1, 2, 3, 6), (2, G, 11, 15)]),
        routes2=[A, B, Cq],
        journeys2=[[(0, 2), (0, 3)], [(0, 0), (1, 3)], [(1, 0), (1, 1), (2, 3)], [(2, 0), (2, 1), (2, 5)]])


def main_swap_example():
    E = example_swap()
    inst, M, C, k, fronts = E["inst"], E["M"], E["chains"], E["k"], E["fronts"]
    d, db, D, t, p = inst["d"], inst["db"], inst["D"], inst["t"], inst["p"]
    n = len(d)
    fo = fwd_flight(inst)
    need(RC.atri_sym(d, db, D) and RC.crossed_pairs(d, db) == [(1, 2), (1, 3)], "Proposition 10.4: the instance")
    # (a) the plan, its chains, the only ride that is not forward
    cc, mm = FP.simulate(d, db, [0] * n, D, t, p, E["routes"], E["journeys"])
    need(mm == M and [[E["routes"][q][j] for (q, j) in jr] for jr in E["journeys"]] == C, "Proposition 10.4: (a)")
    need([i for i, legs in enumerate(C) if not all(fo(a, b) for (a, b, s, r) in legs)] == [k], "(a): rides")
    # (b) three critical fronts block every forward chain
    allT = all_fronts(inst, M)
    need(all(T in allT for T in fronts), "Proposition 10.4: not fronts")
    for T in fronts:
        need([i for i, legs in enumerate(C) if not leaves_by_flight(legs, T)] == [k], "Proposition 10.4: critical")
    FC = forward_chains(inst, M)
    need(all(any(leaves_by_flight(c, T) for T in fronts) for c in FC), "Proposition 10.4: a forward chain passes")
    cnt = [sum(1 for legs in C if leaves_by_flight(legs, T)) for T in allT]
    need(max(cnt) == p == t - min_waitcross(inst, M, C), "Proposition 10.4: least number of planes")
    crit = [T for T, c in zip(allT, cnt) if c - leaves_by_flight(C[k], T) == p]
    need(not any(all(not leaves_by_flight(c, T) for T in crit) for c in FC), "a forward replacement exists")
    need(forward_replacement(inst, M, C, k, p) is None, "Proposition 10.4: the search finds a replacement")
    # (c) the other decomposition and its forward swap, flown by three planes
    O = E["other"]
    need(waiting_counts(O, M, n + 1) == waiting_counts(C, M, n + 1)
         and Counter(x for c in O for x in c) == Counter(x for c in C for x in c), "(c): not a decomposition of C")
    new = O[:k] + [E["swapped"]] + O[k + 1:]
    cc, mm = FP.simulate(d, db, [0] * n, D, t, p, E["routes2"], E["journeys2"])
    need(mm == M and [[E["routes2"][q][j] for (q, j) in jr] for jr in E["journeys2"]] == new, "(c): the plan")
    need(all(fo(a, b) for c in new for (a, b, s, r) in c), "(c): not forward")
    # (d) a neutral swap of pi_4 first, then a forward swap of kappa
    n1, k1 = E["neutral"]
    step1 = C[:3] + [n1]
    step2 = step1[:k] + [k1] + step1[k + 1:]
    need(t - min_waitcross(inst, M, step1) <= p and t - min_waitcross(inst, M, step2) <= p, "(d): cut condition")
    need(all(fo(a, b) for c in step2 for (a, b, s, r) in c), "(d): not forward")
    out = (f"Proposition 10.4: (a) the plan simulated (3 planes, makespan {M}), only chain {k} rides a flight that "
           f"is not forward; (b) the three fronts are fronts across which only chain {k} waits, each of the {len(FC)} "
           f"forward chains leaves one of them by a flight ({len(allT)} fronts, {len(crit)} critical; no replacement "
           f"by the minimum-cut search either); (c) the other decomposition and its swap, flown by 3 planes, simulated; (d) "
           f"the neutral swap of pi_4 and then the forward swap of kappa keep the cut condition (minimum cuts)")
    if _has_ortools():
        need(cpsat_with_fixed(inst, M, C, {k}, p) is False, "CP-SAT: a single swap")
        pairs = [j for j in range(t) if j != k and cpsat_with_fixed(inst, M, C, {k, j}, p)]
        need(pairs == [0, 1, 3], "CP-SAT: pair swaps", pairs)
        M0 = least(lambda m: feasible(inst, m, "all"), work_lb(inst))
        M1 = least(lambda m: feasible(inst, m, "fwd"), work_lb(inst))
        need(M0 == M1 == 16, "least makespans", M0, M1)
        out += (f"; CP-SAT: no forward swap of chain {k}, one of chain {k} together with any other chain, least "
                f"makespan 16 for all plans and for forward passengers")
    print(out, flush=True)


def chains_in_flow(inst, M, chains, limit=20000, forward=False, every=False):
    """The chains contained in the passenger flow of `chains` (paths of its support, so the chains of every
    decomposition) that ride a flight that is not forward, or with forward, those that are forward (at most
    `limit`, by depth-first search)."""
    n = len(inst["d"])
    G = n + 1
    fo = fwd_flight(inst)
    fl = Counter((a, s, b, r) for legs in chains for (a, b, s, r) in legs)
    w = waiting_counts(chains, M, G)
    out_f = {}
    for (a, s, b, r) in fl:
        out_f.setdefault((a, s), []).append((b, r))
    res = []

    def rec(node, legs, bad):
        if len(res) >= limit:
            return
        c, s = node
        if node == (G, M):
            if every or bad != forward:
                res.append(legs)
            return
        if w[(c, s)] > 0:
            rec((c, s + 1), legs, bad)
        for (b, r) in out_f.get(node, []):
            rec((b, r), legs + [(c, b, s, r)], bad or not fo(c, b))
    rec((0, 0), [], False)
    need(forward or len(res) < limit, "chains_in_flow: limit reached")  # the random search may truncate
    return res


def flow_swap(inst, M, chains, p):
    """A chain kappa of the flow (of some decomposition) that rides a flight that is not forward, and a forward
    kappa' such that the flow minus kappa plus kappa' meets the cut condition; None if there is none."""
    G = len(inst["d"]) + 1
    t = len(chains)
    w = waiting_counts(chains, M, G)
    for kappa in chains_in_flow(inst, M, chains):
        wk = waiting_counts([kappa], M, G)
        w_rest = Counter({x: w[x] - wk[x] for x in w if w[x] - wk[x] > 0})
        k2 = forward_replacement(inst, M, [kappa] + [None] * (t - 1), 0, p, w_rest=w_rest)
        if k2 is not None:
            return kappa, k2
    return None


def swapped_flow(inst, M, chains, kappa, k2):
    """A decomposition of the flow of `chains` minus kappa plus k2."""
    G = len(inst["d"]) + 1
    fl = Counter((a, s, b, r) for legs in chains for (a, b, s, r) in legs)
    w = waiting_counts(chains, M, G)
    for (a, b, s, r) in kappa:
        fl[(a, s, b, r)] -= 1
    for (a, b, s, r) in k2:
        fl[(a, s, b, r)] += 1
    for x, v in waiting_counts([kappa], M, G).items():
        w[x] -= v
    for x, v in waiting_counts([k2], M, G).items():
        w[x] += v
    return decompose_flow(inst, M, +fl, +w)


def neutral_then_forward(inst, M, chains, p, rng, candidates=60, tries=3):
    """A neutral swap (a forward chain of the flow replaced by another forward chain, keeping the cut condition)
    after which the flow has a forward swap: (pi, pi', kappa, kappa'), or None if none was found among
    `candidates` random forward chains of the flow (drawn from at most 5000) and `tries` random replacements of
    each (a search, not a proof of absence)."""
    G = len(inst["d"]) + 1
    t = len(chains)
    w = waiting_counts(chains, M, G)
    pis = chains_in_flow(inst, M, chains, limit=5000, forward=True)
    rng.shuffle(pis)
    for pi in pis[:candidates]:
        wk = waiting_counts([pi], M, G)
        w_rest = Counter({x: w[x] - wk[x] for x in w if w[x] - wk[x] > 0})
        for _ in range(tries):
            pi2 = forward_replacement(inst, M, [pi] + [None] * (t - 1), 0, p, w_rest=w_rest, rng=rng)
            if pi2 is None:
                break
            if pi2 == pi:
                continue
            new = swapped_flow(inst, M, chains, pi, pi2)
            need(t - min_waitcross(inst, M, new) <= p, "a neutral swap breaks the cut condition")
            fs_ = flow_swap(inst, M, new, p)
            if fs_ is not None:
                return pi, pi2, fs_[0], fs_[1]
    return None


def decompose_flow(inst, M, flights, w):
    """Chains of a passenger flow given by its flight arcs (a, s, b, r) and waiting counts: any out-arc with flow
    left at each node (the flow is conserved, so the walk reaches (C_G, M))."""
    G = len(inst["d"]) + 1
    flights, w = Counter(flights), Counter(w)
    out_f = {}
    for (a, s, b, r) in flights:
        out_f.setdefault((a, s), []).append((b, r))
    t = sum(v for (a, s, b, r), v in flights.items() if a == 0)
    out = []
    for _ in range(t):
        node, legs = (0, 0), []
        while node != (G, M):
            c, s = node
            nxt = next(((b, r) for (b, r) in out_f.get(node, []) if flights[(c, s, b, r)] > 0), None)
            if nxt is not None:
                flights[(c, s) + nxt] -= 1
                legs.append((c, nxt[0], s, nxt[1]))
                node = nxt
            else:
                need(w[(c, s)] > 0, "decompose_flow: not a flow")
                w[(c, s)] -= 1
                node = (c, s + 1)
        out.append(legs)
    need(all(v == 0 for v in flights.values()) and all(v == 0 for v in w.values()), "decompose_flow: left over")
    return out


def example_flow():
    """Proposition 10.5: the instance (a line with gaps 2, 6, 2, 1 and a route of length 8 from C_I to city 3),
    t = 7, p = 3, M = 37, the chains of a plan with three planes, and the plan."""
    G = 4
    inst = dict(d=[2, 8, 8], db=[9, 3, 1], D=[[0, 6, 8], [6, 0, 2], [8, 2, 0]], c=[0, 0, 0], t=7, p=3)
    chains = [[(0, 1, 0, 2), (1, 2, 14, 20), (2, G, 26, 29)], [(0, 2, 0, 8), (2, G, 12, 15)],
              [(0, 3, 0, 8), (3, G, 8, 9)], [(0, 2, 4, 12), (2, 3, 18, 20), (3, G, 36, 37)],
              [(0, 2, 18, 26), (2, G, 32, 35)], [(0, 3, 28, 36), (3, G, 36, 37)], [(0, 3, 28, 36), (3, G, 36, 37)]]
    routes = [[(0, 1, 0, 2), (1, 0, 2, 4), (0, 2, 4, 12), (2, G, 12, 15), (G, 2, 15, 18), (2, 3, 18, 20),
               (3, 0, 20, 28), (0, 3, 28, 36), (3, G, 36, 37)],
              [(0, 2, 0, 8), (2, 1, 8, 14), (1, 2, 14, 20), (2, 1, 20, 26), (1, 0, 26, 28), (0, 3, 28, 36),
               (3, G, 36, 37)],
              [(0, 3, 0, 8), (3, G, 8, 9), (G, 3, 9, 10), (3, 0, 10, 18), (0, 2, 18, 26), (2, G, 26, 29),
               (G, 3, 29, 30), (3, 2, 30, 32), (2, G, 32, 35), (G, 3, 35, 36), (3, G, 36, 37)]]
    journeys = [[(0, 0), (1, 2), (2, 5)], [(1, 0), (0, 3)], [(2, 0), (2, 1)], [(0, 2), (0, 5), (0, 8)],
                [(2, 4), (2, 8)], [(0, 7), (1, 6)], [(1, 5), (2, 10)]]
    other = [[(0, 1, 0, 2), (1, 2, 14, 20), (2, G, 32, 35)]] + chains[1:4] + [[(0, 2, 18, 26), (2, G, 26, 29)]] \
        + chains[5:]
    neutral = ([(0, 2, 18, 26), (2, G, 26, 29)], [(0, 3, 20, 28), (3, G, 28, 29)])
    forward = (chains[3], [(0, 3, 4, 12), (3, G, 16, 17)])
    return dict(inst=inst, M=37, chains=chains, routes=routes, journeys=journeys, other=other, neutral=neutral,
                forward=forward)


def main_flow_example():
    E = example_flow()
    inst, M, C = E["inst"], E["M"], E["chains"]
    d, db, D, t, p = inst["d"], inst["db"], inst["D"], inst["t"], inst["p"]
    n = len(d)
    G = n + 1
    fo = fwd_flight(inst)
    need(RC.atri_sym(d, db, D) and RC.crossed_pairs(d, db) == [(1, 2), (1, 3)], "Proposition 10.5: the instance")
    cc, mm = FP.simulate(d, db, [0] * n, D, t, p, E["routes"], E["journeys"])
    need(mm == M and [[E["routes"][q][j] for (q, j) in jr] for jr in E["journeys"]] == C, "Proposition 10.5: plan")
    need(sum(1 for c in C for (a, b, s, r) in c if not fo(a, b)) == 1, "Proposition 10.5: one ride not forward")
    allT = all_fronts(inst, M)
    FC = forward_chains(inst, M)
    need(max(sum(1 for legs in C if leaves_by_flight(legs, T)) for T in allT) == p == t - min_waitcross(inst, M, C),
         "Proposition 10.5: least number of planes")
    kappas = chains_in_flow(inst, M, C)
    fl = Counter((a, s, b, r) for c in C for (a, b, s, r) in c)
    w = waiting_counts(C, M, G)
    ncrit = []
    for kap in kappas:
        f2 = Counter(fl)
        for (a, b, s, r) in kap:
            f2[(a, s, b, r)] -= 1
        w2 = Counter(w)
        for x, v in waiting_counts([kap], M, G).items():
            w2[x] -= v
        rest = decompose_flow(inst, M, +f2, +w2)
        crit = [T for T in allT if sum(1 for legs in rest if not leaves_by_flight(legs, T)) == t - p - 1]
        need(all(not leaves_by_flight(kap, T) for T in crit), "a critical front kappa leaves by a flight")
        need(all(any(leaves_by_flight(f, T) for T in crit) for f in FC), "Proposition 10.5: a forward replacement")
        need(forward_replacement(inst, M, rest + [kap], t - 1, p) is None, "Proposition 10.5: the search")
        ncrit.append(len(crit))
        if _has_ortools():
            need(cpsat_with_fixed(inst, M, rest + [kap], {t - 1}, p) is False, "CP-SAT: a single swap")
    out = (f"Proposition 10.5: the plan simulated (3 planes, makespan {M}), one unit on a flight that is not forward, "
           f"{len(kappas)} chains of the flow ride it; for each, every one of the {len(FC)} forward chains leaves the "
           f"region of a critical front by a flight (critical fronts {ncrit} of {len(allT)}), and the minimum-cut "
           f"search finds no replacement")
    # a neutral swap (in the decomposition `other`), then a forward swap, give a forward flow
    O = E["other"]
    need(waiting_counts(O, M, G) == waiting_counts(C, M, G)
         and Counter(x for c in O for x in c) == Counter(x for c in C for x in c), "Proposition 10.5: other")
    (pi, pi2), (ka, ka2) = E["neutral"], E["forward"]
    need(pi in O and all(fo(a, b) for c in (pi, pi2, ka2) for (a, b, s, r) in c), "Proposition 10.5: the swaps")
    step1 = [c for c in O if c != pi] + [pi2]
    need(t - min_waitcross(inst, M, step1) <= p, "Proposition 10.5: the neutral swap")
    step2 = [c for c in step1 if c != ka] + [ka2]
    need(t - min_waitcross(inst, M, step2) <= p, "Proposition 10.5: the forward swap")
    need(all(fo(a, b) for c in step2 for (a, b, s, r) in c), "Proposition 10.5: the final flow is not forward")
    out += "; a neutral swap then a forward swap give a forward flow meeting the cut condition (minimum cuts)"
    if _has_ortools():
        M0 = least(lambda m: feasible(inst, m, "all"), work_lb(inst))
        need(M0 == M, "Proposition 10.5: least makespan", M0)
        r = cpsat_with_fixed(inst, M, step2, set(), p, plan=True)
        need(r is not None, "Proposition 10.5: the final forward flow is not flown by 3 planes")
        pairs = [j for j in range(t) if j != 3 and cpsat_with_fixed(inst, M, C, {3, j}, p)]
        out += (f"; CP-SAT: no forward swap of either chain, least makespan {M0}, the final forward flow flown by "
                f"three planes (simulated); the fourth chain swapped together with chain(s) {pairs}")
    print(out, flush=True)


def all_replacements(inst, M, w_rest, t, p, cap=100000):
    """Every chain kappa' (any passenger chain, forward or not) such that the flow with waiting counts w_rest plus
    kappa' meets the cut condition with p: the passenger flight arcs that leave the region of a critical front are
    forbidden (Lemma 10.3), and every chain on the others is enumerated (at most cap)."""
    n = len(inst["d"])
    G = n + 1
    dur = FP.durations(list(inst["d"]), list(inst["db"]), inst["D"])
    crit = min_waitcross(inst, M, None, w=w_rest) == t - p - 1
    succ = {}
    for a in range(n + 1):
        for b in range(1, n + 2):
            w = dur(a, b)
            if w is None:
                continue
            for s in range(M + 1 - w):
                if not crit or min_waitcross(inst, M, None, ins=[(a, s)], outs=[(b, s + w)], w=w_rest) > t - p - 1:
                    succ.setdefault((a, s), []).append((b, s + w))
    moves = lambda u: ([(u[0], u[1] + 1)] if u[1] < M else []) + succ.get(u, [])  # noqa: E731
    good = set()
    for tau in range(M, -1, -1):
        for c in range(n + 2):
            if (c, tau) == (G, M) or any(v in good for v in moves((c, tau))):
                good.add((c, tau))
    res = []

    def rec(u, legs):
        need(len(res) < cap, "all_replacements: cap reached")
        if u == (G, M):
            res.append(legs)
            return
        for v in moves(u):
            if v in good:
                rec(v, legs + ([(u[0], v[0], u[1], v[1])] if v[0] != u[0] else []))
    if (0, 0) in good:
        rec((0, 0), [])
    return res


def swap_closure(inst, M, chains, p, limit=1000):
    """The flows reachable from the flow of `chains` by single swaps (any chain of the current flow, in any
    decomposition, replaced by any passenger chain) that keep the cut condition with p, by breadth-first search;
    returns the list of flows (as decompositions). Stops with need() beyond `limit` flows."""
    G = len(inst["d"]) + 1
    t = len(chains)

    def key(ch):
        return (tuple(sorted(Counter((a, s, b, r) for c in ch for (a, b, s, r) in c).items())),
                tuple(sorted(waiting_counts(ch, M, G).items())))
    seen = {key(chains): chains}
    queue = deque([chains])
    while queue:
        cur = queue.popleft()
        w = waiting_counts(cur, M, G)
        for kappa in chains_in_flow(inst, M, cur, every=True):
            wk = waiting_counts([kappa], M, G)
            w_rest = Counter({x: w[x] - wk[x] for x in w if w[x] - wk[x] > 0})
            for k2 in all_replacements(inst, M, w_rest, t, p):
                if k2 == kappa:
                    continue
                new = swapped_flow(inst, M, cur, kappa, k2)
                kk = key(new)
                if kk not in seen:
                    need(t - min_waitcross(inst, M, new) <= p, "swap_closure: the cut condition")
                    seen[kk] = new
                    need(len(seen) <= limit, "swap_closure: limit reached")
                    queue.append(new)
    return list(seen.values())


def sequence_cpsat(inst, M, chains, p, q, limit=1800.0):
    """CP-SAT, complete: is there a sequence of q neutral swaps followed by a forward swap, each chain taken from the
    current flow (any decomposition), every flow on the way flown by p planes? True / False (None: not finished)."""
    from ortools.sat.python import cp_model
    d, db, D = inst["d"], inst["db"], inst["D"]
    t = len(chains)
    n, arcs, out_arcs, in_arcs, nodes = FP._structure(list(d), list(db), D, t, p, M)
    G = n + 1
    fo = fwd_flight(inst)
    fl = Counter((a, s, b, r) for c in chains for (a, b, s, r) in c)
    w = waiting_counts(chains, M, G)
    m = cp_model.CpModel()

    def unit(fwd_only):
        v = [m.NewIntVar(0, 1 if (not f or not fwd_only or fo(a, b)) else 0, "") for (a, ta, b, tb, f) in arcs]
        for node in nodes:
            rhs = 1 if node == (0, 0) else (-1 if node == (G, M) else 0)
            m.Add(sum(v[k] for k in out_arcs.get(node, [])) - sum(v[k] for k in in_arcs.get(node, [])) == rhs)
        return v

    def flown(flow):
        y = [m.NewIntVar(0, p, "") for _ in arcs]
        for node in nodes:
            rhs = p if node == (0, 0) else (-p if node == (G, M) else 0)
            m.Add(sum(y[k] for k in out_arcs.get(node, [])) - sum(y[k] for k in in_arcs.get(node, [])) == rhs)
        for k, (a, ta, b, tb, f) in enumerate(arcs):
            if f:
                m.Add(y[k] >= flow[k])

    cur = [fl[(a, ta, b, tb)] if f else w[(a, ta)] for (a, ta, b, tb, f) in arcs]
    for _ in range(q):
        pi, z = unit(True), unit(True)
        for k in range(len(arcs)):
            m.Add(pi[k] <= cur[k])
        cur = [cur[k] - pi[k] + z[k] for k in range(len(arcs))]
        flown(cur)
    ka, z = unit(False), unit(True)
    for k in range(len(arcs)):
        m.Add(ka[k] <= cur[k])
    m.Add(sum(ka[k] for k, (a, ta, b, tb, f) in enumerate(arcs) if f and not fo(a, b)) >= 1)
    flown([cur[k] - ka[k] + z[k] for k in range(len(arcs))])
    sv = cp_model.CpSolver()
    sv.parameters.num_workers = 1
    sv.parameters.max_time_in_seconds = limit
    st = sv.Solve(m)
    return {cp_model.INFEASIBLE: False, cp_model.OPTIMAL: True, cp_model.FEASIBLE: True}.get(st)


def example_flow2():
    """Proposition 10.7: the instance (a line with gaps 1, 3, 6, 4 and a route of length 9 from city 1 to C_G),
    t = 7, p = 3, M = 42, the chains of a plan with three planes, and the plan."""
    G = 4
    inst = dict(d=[1, 4, 10], db=[9, 10, 4], D=[[0, 3, 9], [3, 0, 6], [9, 6, 0]], c=[0, 0, 0], t=7, p=3)
    chains = [[(0, 1, 0, 1), (1, G, 1, 10)], [(0, 1, 0, 1), (1, G, 3, 12)], [(0, 2, 0, 4), (2, 3, 20, 26), (3, G, 38, 42)],
              [(0, 1, 2, 3), (1, 2, 7, 10), (2, G, 32, 42)], [(0, 1, 14, 15), (1, G, 15, 24)],
              [(0, 1, 22, 23), (1, G, 25, 34)], [(0, 1, 24, 25), (1, G, 33, 42)]]
    routes = [[(0, 1, 0, 1), (1, 0, 1, 2), (0, 1, 2, 3), (1, G, 3, 12), (G, 1, 12, 21), (1, 0, 21, 22), (0, 1, 22, 23),
               (1, 0, 23, 24), (0, 1, 24, 25), (1, G, 25, 34), (G, 3, 34, 38), (3, G, 38, 42)],
              [(0, 1, 0, 1), (1, G, 1, 10), (G, 3, 10, 14), (3, 2, 14, 20), (2, 3, 20, 26), (3, 2, 26, 32), (2, G, 32, 42)],
              [(0, 2, 0, 4), (2, 1, 4, 7), (1, 2, 7, 10), (2, 1, 10, 13), (1, 0, 13, 14), (0, 1, 14, 15), (1, G, 15, 24),
               (G, 1, 24, 33), (1, G, 33, 42)]]
    journeys = [[(1, 0), (1, 1)], [(0, 0), (0, 3)], [(2, 0), (1, 4), (0, 11)], [(0, 2), (2, 2), (1, 6)], [(2, 5), (2, 6)],
                [(0, 6), (0, 9)], [(0, 8), (2, 8)]]
    pair = [[(0, 1, 2, 3), (1, G, 7, 16)], [(0, 2, 26, 30), (2, 3, 32, 38), (3, G, 38, 42)]]  # for chains 3 and 4
    return dict(inst=inst, M=42, chains=chains, routes=routes, journeys=journeys, pair=pair)


def main_flow2_example():
    E = example_flow2()
    inst, M, C = E["inst"], E["M"], E["chains"]
    d, db, D, t, p = inst["d"], inst["db"], inst["D"], inst["t"], inst["p"]
    n = len(d)
    G = n + 1
    fo = fwd_flight(inst)
    need(RC.atri_sym(d, db, D) and RC.crossed_pairs(d, db) == [(1, 3), (2, 3)], "Proposition 10.7: the instance")
    cc, mm = FP.simulate(d, db, [0] * n, D, t, p, E["routes"], E["journeys"])
    need(mm == M and [[E["routes"][q][j] for (q, j) in jr] for jr in E["journeys"]] == C, "Proposition 10.7: plan")
    need(sum(1 for c in C for (a, b, s, r) in c if not fo(a, b)) == 1, "Proposition 10.7: one ride not forward")
    allT = all_fronts(inst, M)
    need(max(sum(1 for legs in C if leaves_by_flight(legs, T)) for T in allT) == p == t - min_waitcross(inst, M, C),
         "Proposition 10.7: least number of planes")
    # (a) no forward swap: every chain of the flow that rides 1 -> 2, two methods
    FC = forward_chains(inst, M)
    kappas = chains_in_flow(inst, M, C)
    fl = Counter((a, s, b, r) for c in C for (a, b, s, r) in c)
    w = waiting_counts(C, M, G)
    ncrit = []
    for kap in kappas:
        f2 = Counter(fl)
        for (a, b, s, r) in kap:
            f2[(a, s, b, r)] -= 1
        w2 = Counter(w)
        for x, v in waiting_counts([kap], M, G).items():
            w2[x] -= v
        rest = decompose_flow(inst, M, +f2, +w2)
        crit = [T for T in allT if sum(1 for legs in rest if not leaves_by_flight(legs, T)) == t - p - 1]
        need(all(any(leaves_by_flight(f, T) for T in crit) for f in FC), "Proposition 10.7: a forward replacement")
        need(forward_replacement(inst, M, rest + [kap], t - 1, p) is None, "Proposition 10.7: the search")
        ncrit.append(len(crit))
    # (b) the flows reachable by single swaps of any kind
    closure = swap_closure(inst, M, C, p)
    need(len(closure) == 4, "Proposition 10.7: the closure", len(closure))
    need(not any(all(fo(a, b) for c in f for (a, b, s, r) in c) for f in closure), "Proposition 10.7: forward flow")
    # (c) the fourth and fifth chains replaced together
    two = C[:3] + E["pair"] + C[5:]
    need(all(fo(a, b) for c in two for (a, b, s, r) in c), "Proposition 10.7: the pair is not forward")
    need(t - min_waitcross(inst, M, two) <= p, "Proposition 10.7: the pair breaks the cut condition")
    out = (f"Proposition 10.7: the plan simulated (3 planes, makespan {M}), one unit on a flight that is not forward, "
           f"{len(kappas)} chains of the flow ride it; for each, every one of the {len(FC)} forward chains leaves the "
           f"region of a critical front by a flight (critical fronts {ncrit} of {len(allT)}), and the minimum-cut "
           f"search finds no replacement; the flows reachable by single swaps of any kind that keep the cut "
           f"condition: {len(closure)}, none on forward flights; the fourth and fifth chains replaced together give a "
           f"forward flow that meets it (minimum cut)")
    if _has_ortools():
        M0 = least(lambda m: feasible(inst, m, "all"), work_lb(inst))
        need(M0 == M, "Proposition 10.7: least makespan", M0)
        need(cpsat_with_fixed(inst, M, two, set(), p, plan=True) is not None, "Proposition 10.7: the pair's plan")
        seq = [sequence_cpsat(inst, M, C, p, q) for q in (0, 1, 2)]
        need(seq == [False] * 3, "Proposition 10.7: a sequence of swaps", seq)
        out += (f"; CP-SAT: least makespan {M0}, the flow of the pair flown by 3 planes (simulated), and as a cross-check "
                f"no sequence of q neutral swaps followed by a forward swap for q = 0, 1, 2")
    print(out, flush=True)


def iterated_swaps(inst, M, chains, rng=None):
    """Replace the chains with a ride that is not forward one at a time: first by the shortcut through their
    critical units, else by any forward chain the search finds; when no chain of the current decomposition has a
    forward swap, a chain of another decomposition of the same flow (flow_swap); when no chain of the flow has
    one, a neutral swap first (neutral_then_forward). The cut condition is checked after every swap; the final
    forward system is flown with p(C) planes (CP-SAT, passengers fixed) and simulated.
    Returns (p(C), forward swaps, shortcut failures, re-decompositions, neutral swaps, failure or None)."""
    t = len(chains)
    fo = fwd_flight(inst)
    rng = rng or random.Random(0)
    pc = t - min_waitcross(inst, M, chains)
    cur = [list(c) for c in chains]
    swaps = nshort = nre = nneutral = 0
    while True:
        bad = [i for i, legs in enumerate(cur) if any(not fo(a, b) for (a, b, s, r) in legs)]
        if not bad:
            break
        i = bad[0]
        k2 = shortcut(inst, M, cur[i], critical_units(inst, M, cur, i, pc))
        if k2 is None:
            nshort += 1
            k2 = forward_replacement(inst, M, cur, i, pc)
        if k2 is not None:
            cur = cur[:i] + [k2] + cur[i + 1:]
        else:
            fs_ = flow_swap(inst, M, cur, pc)
            if fs_ is not None:
                nre += 1
                cur = swapped_flow(inst, M, cur, fs_[0], fs_[1])
            else:
                nf = neutral_then_forward(inst, M, cur, pc, rng)
                if nf is None:
                    return pc, swaps, nshort, nre, nneutral, dict(
                        system=cur, chain=i, single=cpsat_with_fixed(inst, M, cur, {i}, pc),
                        pairs=[j for j in range(t) if j != i and cpsat_with_fixed(inst, M, cur, {i, j}, pc)])
                nneutral += 1
                cur = swapped_flow(inst, M, cur, nf[0], nf[1])
                need(t - min_waitcross(inst, M, cur) <= pc, "a neutral swap breaks the cut condition")
                cur = swapped_flow(inst, M, cur, nf[2], nf[3])
        need(t - min_waitcross(inst, M, cur) <= pc, "a swap breaks the cut condition")
        swaps += 1
    r = cpsat_with_fixed(inst, M, cur, set(), pc, plan=True)
    need(r is not None, "the final forward system is not flown by p(C) planes")
    routes, journeys = r
    for jr in journeys:
        need(all(fo(*routes[q][j][:2]) for (q, j) in jr), "a final journey is not forward")
    return pc, swaps, nshort, nre, nneutral, None


def graph_metric(rng, n, K):
    """Shortest paths of random weights on a random graph over C_I, the cities and C_G (no hub-hub edge)."""
    N = n + 2
    INF = 10 ** 6
    while True:
        W = [[0 if i == j else INF for j in range(N)] for i in range(N)]
        for i in range(N):
            for j in range(i + 1, N):
                if (i, j) != (0, N - 1) and rng.random() < 0.7:
                    W[i][j] = W[j][i] = rng.randint(1, K)
        for k in range(N):
            for i in range(N):
                for j in range(N):
                    W[i][j] = min(W[i][j], W[i][k] + W[k][j])
        if all(W[i][j] < INF for i in range(N) for j in range(N)):
            return W


def tree_metric(rng, n, K, steiner):
    N = n + 2 + steiner
    order = list(range(N))
    rng.shuffle(order)
    W = [[0 if i == j else 10 ** 6 for j in range(N)] for i in range(N)]
    for k in range(1, N):
        a, b = order[k], order[rng.randrange(k)]
        W[a][b] = W[b][a] = rng.randint(1, K)
    for k in range(N):
        for i in range(N):
            for j in range(N):
                W[i][j] = min(W[i][j], W[i][k] + W[k][j])
    return [row[:n + 2] for row in W[:n + 2]]


def chord_metric(rng, n, K):
    """A line with chords: the path C_I, 1, ..., n, C_G with random gaps in [1, K], plus up to three random edges
    shorter than the path between their ends (draws joining neighbours or the two hubs are skipped, so there may
    be none); shortest paths."""
    N = n + 2
    gaps = [rng.randint(1, K) for _ in range(N - 1)]
    pos = [sum(gaps[:i]) for i in range(N)]
    W = [[abs(pos[i] - pos[j]) for j in range(N)] for i in range(N)]
    for _ in range(rng.randint(1, 3)):
        i, j = sorted(rng.sample(range(N), 2))
        if (i, j) != (0, N - 1) and j - i >= 2:
            W[i][j] = W[j][i] = rng.randint(max(1, (pos[j] - pos[i]) // 3), pos[j] - pos[i] - 1)
    for k in range(N):
        for i in range(N):
            for j in range(N):
                W[i][j] = min(W[i][j], W[i][k] + W[k][j])
    return W


def from_metric(W, n, t, p):
    G = n + 1
    return dict(d=[W[0][x] for x in range(1, n + 1)], db=[W[x][G] for x in range(1, n + 1)], c=[0] * n,
                D=[[W[i][j] if i != j else 0 for j in range(1, n + 1)] for i in range(1, n + 1)], t=t, p=p)


def totally_crossed(inst):
    n = len(inst["d"])
    return len(RC.crossed_pairs(inst["d"], inst["db"])) == n * (n - 1) // 2


def draw_family(fam, rng, nmin, nmax, K, pmax=3):
    """A crossed instance under (AΔ), costs 0: `line`, `l1` (cities at points of the plane, L1 durations, offsets up
    to 4), `metric` (graph metrics), `tree` (tree metrics), `chord` (a line with up to three shorter edges added); with the suffix `_total`, every two cities crossed."""
    if fam.endswith("_total"):
        while True:
            inst = draw_family(fam[:-6], rng, nmin, nmax, K, pmax)
            if totally_crossed(inst):
                return inst
    while True:
        p = rng.randint(2, pmax)
        t = rng.randint(p + 1, 2 * p + 1)
        n = rng.randint(nmin, nmax)
        if fam == "line":
            L = rng.randint(max(5, n + 1), K + 6)
            inst = line(L, sorted(rng.sample(range(1, L), n)), t, p)
        elif fam == "l1":
            L = rng.randint(5, K + 4)
            pts = set()
            while len(pts) < n:
                pts.add((rng.randint(0, 4), rng.randint(1, L - 1)))
            inst = plane_inst(L, sorted(pts, key=lambda q: (q[1], q[0])), t, p)
        elif fam == "metric":
            inst = from_metric(graph_metric(rng, n, K), n, t, p)
        elif fam == "tree":
            inst = from_metric(tree_metric(rng, n, K, rng.randint(0, 3)), n, t, p)
        elif fam == "chord":
            inst = from_metric(chord_metric(rng, n, K), n, t, p)
        else:
            raise ValueError(fam)
        d, db, D = inst["d"], inst["db"], inst["D"]
        if (RC.crossed_pairs(d, db) and RC.atri_sym(d, db, D) and min(d + db) >= 1
                and len(set(zip(d, db))) == n):
            return inst


def swap_one(args):
    inst, seed, levels, every = args
    rng = random.Random(seed)
    rows = []
    try:
        M0 = least(lambda m: feasible(inst, m, "all", 300), work_lb(inst))
        for M in range(M0, M0 + levels):
            r = plan_nonforward(inst, M, rng)
            if r is None or r[2] == 0:
                continue
            routes, journeys = r[3], r[4]
            chains = [[routes[q][j] for (q, j) in jr] for jr in journeys]
            if every:
                rows.append((M,) + every_chain(inst, M, chains))
                continue
            pc, swaps, nshort, nre, nneu, fail = iterated_swaps(inst, M, chains, rng)
            need(pc <= inst["p"], "Lemma 3.1: more planes than the plan's")
            rows.append((M, pc, swaps, nshort, nre, nneu, fail))
    except RC.Unfinished:
        return inst, None
    return inst, rows


def every_chain(inst, M, chains, limit=3000):
    """Conjecture 12.1 on one flow: every chain of the flow (any decomposition; fails if there are more than `limit`)
    that rides a flight that is not forward, against the search of Lemma 10.3. Returns (p(C), chains tested, chains with critical
    fronts, chains without forward replacement)."""
    G = len(inst["d"]) + 1
    t = len(chains)
    pc = t - min_waitcross(inst, M, chains)
    w = waiting_counts(chains, M, G)
    tested = withcrit = bad = 0
    ks = chains_in_flow(inst, M, chains)
    need(len(ks) <= limit, "every_chain: more chains than the limit", len(ks))
    for kappa in ks:
        wk = waiting_counts([kappa], M, G)
        w_rest = Counter({x: w[x] - wk[x] for x in w if w[x] - wk[x] > 0})
        tested += 1
        if min_waitcross(inst, M, None, w=w_rest) == t - pc - 1:
            withcrit += 1
            bad += forward_replacement(inst, M, [kappa] + [None] * (t - 1), 0, pc, w_rest=w_rest) is None
    return pc, tested, withcrit, bad


def main_swap(fam, count, seed, procs, nmin, nmax, K, levels, every=False):
    from concurrent.futures import ProcessPoolExecutor
    rng = random.Random(seed)
    insts = [draw_family(fam, rng, nmin, nmax, K) for _ in range(count)]
    jobs = [(x, seed * 100000 + i, levels, every) for i, x in enumerate(insts)]
    if every:
        flows = tested = withcrit = bad = unfinished = 0
        with ProcessPoolExecutor(max_workers=procs) as ex:
            for inst, rows in ex.map(swap_one, jobs):
                if rows is None:
                    unfinished += 1
                    continue
                for (M, pc, te, wc, bd) in rows:
                    flows += 1
                    tested += te
                    withcrit += wc
                    bad += bd
                    if bd:
                        print(f"   a chain without forward swap: {inst} at M = {M}, p(C) = {pc}", flush=True)
        print(f"every {fam}, seed {seed}: {count} instances ({unfinished} left out), {flows} flows of plans with a ride "
              f"that is not forward (levels M*, ..., M* + {levels - 1}); {tested} chains of these flows with such a "
              f"ride tested, {withcrit} with critical fronts, {bad} without a forward swap")
        return 0
    plans = swaps = nshort = nre = nneu = fails = nopair = unfinished = 0
    with ProcessPoolExecutor(max_workers=procs) as ex:
        for inst, rows in ex.map(swap_one, jobs):
            if rows is None:
                unfinished += 1
                continue
            for (M, pc, sw, ns, nr, nn, fail) in rows:
                plans += 1
                swaps += sw
                nshort += ns
                nre += nr
                nneu += nn
                if nn:
                    print(f"   a neutral swap needed: {inst['d']} {inst['db']} {inst['D']} t = {inst['t']} M = {M} "
                          f"p(C) = {pc}", flush=True)
                if fail is not None:
                    fails += 1
                    nopair += not fail["pairs"]
                    print(f"   no forward swap, even after a neutral one: {inst['d']} {inst['db']} {inst['D']} "
                          f"t = {inst['t']} M = {M} p(C) = {pc}: {json.dumps(fail)}", flush=True)
    print(f"swap {fam}, seed {seed}: {count} instances ({unfinished} left out), {plans} plans with a ride that is not "
          f"forward (levels M*, ..., M* + {levels - 1}), {swaps} forward swaps; the shortcut through the critical "
          f"units was not forward {nshort} times; no chain of the current decomposition had a forward swap {nre} "
          f"times and a chain of another decomposition had one; no chain of the flow had one {nneu} times and a "
          f"neutral swap first gave one; stuck {fails} times (with no simultaneous swap of two chains {nopair} times)")
    return 0


# --- §10: the forward question on new families, and every two-city instance -----------------------------


def q34_one(inst):
    try:
        M = least(lambda m: feasible(inst, m, "all", 300), work_lb(inst))
        return inst, M, feasible(inst, M, "fwd", 300)
    except RC.Unfinished:
        return inst, None, None


def run_q34(insts, procs, label):
    from concurrent.futures import ProcessPoolExecutor
    done = miss = unfinished = 0
    with ProcessPoolExecutor(max_workers=procs) as ex:
        for inst, M, ok in ex.map(q34_one, insts, chunksize=4):
            if M is None:
                unfinished += 1
                continue
            done += 1
            if not ok:
                miss += 1
                print(f"   FORWARD PASSENGERS MISS: {inst} at {M}", flush=True)
    print(f"{label}: {done} instances ({unfinished} left out); forward passengers miss the least makespan on {miss}")
    return 1 if miss else 0


def main_q34(fam, count, seed, procs, nmin, nmax, K):
    rng = random.Random(seed)
    insts = [draw_family(fam, rng, nmin, nmax, K) for _ in range(count)]
    return run_q34(insts, procs, f"q34 {fam}, seed {seed}")


def two_city(K):
    """Every two-city crossed instance under (AΔ) with hub durations in [1, K] (city 1 before city 2)."""
    for d1, d2, b2, b1 in itertools.product(range(1, K + 1), repeat=4):
        if d1 < d2 and b2 < b1:
            for D in range(max(1, d2 - d1, b1 - b2), min(d1 + d2, b1 + b2) + 1):
                yield dict(d=[d1, d2], db=[b1, b2], c=[0, 0], D=[[0, D], [D, 0]], t=0, p=0)


def main_pairs(K, procs):
    insts = [dict(x, t=t, p=p) for x in two_city(K) for (p, t) in ((2, 3), (2, 4), (2, 5), (3, 4), (3, 5))]
    return run_q34(insts, procs, f"pairs K = {K} ({len(insts) // 5} instances, five (p, t) each)")


# --- §11: the fractional relaxation (HiGHS; its own process) -------------------------------------------


def lp_min_planes(inst, M, cls, certificate=False):
    """The least p of a fractional plan (Y, C) at level M (HiGHS LP): Y a flow of p units, C of t units on the
    passenger arcs, C <= Y on flight arcs; cls 'all', 'fwd' (passengers on forward flights only) or 'exact'
    (and C = Y on forward flights). None if there is none. With certificate, also the arcs, the primal values
    (Y, C, p) and the duals of the rows C <= Y."""
    import highspy
    d, db, D, t = inst["d"], inst["db"], inst["D"], inst["t"]
    n, arcs, out_arcs, in_arcs, nodes = FP._structure(list(d), list(db), D, t, 1, M)
    G = n + 1
    fo = fwd_flight(inst)
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    inf = highspy.kHighsInf
    nA = len(arcs)
    for _ in arcs:
        h.addCol(0, 0, inf, 0, [], [])
    for (a, ta, b, tb, fl) in arcs:
        bad = fl and (b == 0 or a == G or (cls != "all" and not fo(a, b)))
        h.addCol(0, 0, 0 if bad else t, 0, [], [])
    P = 2 * nA
    h.addCol(1.0, 0, inf, 0, [], [])
    nrows = 0
    for node in nodes:
        o, i = out_arcs.get(node, []), in_arcs.get(node, [])
        idx, val = list(o) + list(i), [1.0] * len(o) + [-1.0] * len(i)
        if node in ((0, 0), (G, M)):
            idx, val = idx + [P], val + [-1.0 if node == (0, 0) else 1.0]
        h.addRow(0, 0, len(idx), idx, val)
        rhs = t if node == (0, 0) else (-t if node == (G, M) else 0)
        h.addRow(rhs, rhs, len(o) + len(i), [nA + k for k in o] + [nA + k for k in i], [1.0] * len(o) + [-1.0] * len(i))
        nrows += 2
    cpl = []
    for k, (a, ta, b, tb, fl) in enumerate(arcs):
        if fl:
            lo = 0 if (cls == "exact" and fo(a, b)) else -inf
            h.addRow(lo, 0, 2, [nA + k, k], [1.0, -1.0])
            cpl.append((nrows, k))
            nrows += 1
    h.run()
    st = h.getModelStatus()
    if st == highspy.HighsModelStatus.kInfeasible:
        return None
    need(st == highspy.HighsModelStatus.kOptimal, "HiGHS", h.modelStatusToString(st))
    val = h.getInfo().objective_function_value
    if not certificate:
        return val
    sol = h.getSolution()
    x = sol.col_value
    duals = {k: sol.row_dual[r] for (r, k) in cpl}
    return val, arcs, x[:nA], x[nA:P], x[P], duals


def lp_certificate(inst, M):
    """Example 11.1 in exact arithmetic: a fractional plan with all passenger flights and p_all planes (HiGHS's
    solution, rounded to fractions and checked exactly), and weights w >= 0 on the flight arcs (HiGHS's duals for
    the forward class, rounded) with p >= t * (least weight of a forward chain) / (largest weight of a route) for
    every fractional plan with forward passengers (sum the weights over C <= Y on flight arcs)."""
    from fractions import Fraction as Fr
    t = inst["t"]
    G = len(inst["d"]) + 1
    fo = fwd_flight(inst)
    _, arcs, Y, Cv, pv, _ = lp_min_planes(inst, M, "all", certificate=True)
    Yf = [Fr(v).limit_denominator(1000) for v in Y]
    Cf = [Fr(v).limit_denominator(1000) for v in Cv]
    pf = Fr(pv).limit_denominator(1000)
    bal_Y, bal_C = Counter(), Counter()
    for k, (a, ta, b, tb, fl) in enumerate(arcs):
        need(Yf[k] >= 0 and Cf[k] >= 0, "certificate: negative flow")
        if fl:
            need(Cf[k] <= Yf[k], "certificate: C > Y")
            need(Cf[k] == 0 or (b != 0 and a != G), "certificate: a passenger into C_I or out of C_G")
        bal_Y[(a, ta)] += Yf[k]
        bal_Y[(b, tb)] -= Yf[k]
        bal_C[(a, ta)] += Cf[k]
        bal_C[(b, tb)] -= Cf[k]
    for node in set(bal_Y) | set(bal_C):
        need(bal_Y[node] == (pf if node == (0, 0) else (-pf if node == (G, M) else 0)), "certificate: Y")
        need(bal_C[node] == (t if node == (0, 0) else (-t if node == (G, M) else 0)), "certificate: C")
    _, arcs2, _, _, _, duals = lp_min_planes(inst, M, "fwd", certificate=True)
    need(arcs2 == arcs, "certificate: arcs")
    wgt = {k: Fr(-v).limit_denominator(1000) for k, v in duals.items()}
    need(all(v >= 0 for v in wgt.values()), "certificate: negative weight")
    order = sorted(range(len(arcs)), key=lambda k: arcs[k][1])
    best_route = {(0, 0): Fr(0)}
    best_chain = {(0, 0): Fr(0)}
    for k in order:
        a, ta, b, tb, fl = arcs[k]
        w = wgt.get(k, Fr(0)) if fl else Fr(0)
        if (a, ta) in best_route:
            v = best_route[(a, ta)] + w
            best_route[(b, tb)] = max(best_route.get((b, tb), v), v)
        if (a, ta) in best_chain and (not fl or fo(a, b)):
            v = best_chain[(a, ta)] + w
            best_chain[(b, tb)] = min(best_chain.get((b, tb), v), v)
    route, chain = best_route[(G, M)], best_chain[(G, M)]
    need(route > 0, "certificate: no route")
    bound = t * chain / route
    return pf, bound


def lp_one(args):
    inst, Ms = args
    return inst, [(M, lp_min_planes(inst, M, "all"), lp_min_planes(inst, M, "fwd"), lp_min_planes(inst, M, "exact"))
                  for M in Ms]


def lp_example():
    """Example 11.1."""
    return dict(d=[5, 9, 8], db=[9, 5, 2], D=[[0, 4, 7], [4, 0, 3], [7, 3, 0]], c=[0, 0, 0], t=3, p=2), 22


def main_lp_example():
    inst, M = lp_example()
    # the lower bound 9/4 by hand: four fronts of weight 1/4; every forward chain waits across at most one
    fronts = [(6, 1, -1, -1, -1), (12, 7, 3, 4, 2), (12, 13, 10, 7, 5), (12, 13, 17, 14, 12)]
    allT = set(all_fronts(inst, M))
    need(all(T in allT for T in fronts), "Example 11.1: not fronts")
    FC = forward_chains(inst, M)
    need(max(sum(1 for T in fronts if not leaves_by_flight(c, T)) for c in FC) == 1, "Example 11.1: the four fronts")
    print(f"Example 11.1: the four fronts are fronts, and each of the {len(FC)} forward chains waits across at most "
          f"one of them (so every fractional plan with forward passengers has at least 3 * 3/4 = 9/4 planes)",
          flush=True)
    a, f, e = (lp_min_planes(inst, M, c) for c in ("all", "fwd", "exact"))
    need(f > a + 1e-6, "Example 11.1: no gap")
    pf, bound = lp_certificate(inst, M)
    need(pf < bound, "Example 11.1: the certificate does not separate")
    print(f"Example 11.1 (HiGHS LP): least fractional number of planes at M = {M}: all plans {a:.6f}, forward "
          f"passengers {f:.6f}, exact {e:.6f}; certified in rational arithmetic: a fractional plan with {pf} planes, "
          f"and every fractional plan with forward passengers has at least {bound} planes", flush=True)
    return 0


def main_lp(fam, count, seed, procs, nmin, nmax, K):
    from concurrent.futures import ProcessPoolExecutor
    rng = random.Random(seed)
    jobs = []
    for _ in range(count):
        x = draw_family(fam, rng, nmin, nmax, K)
        P = min(u + v for u, v in zip(x["d"], x["db"]))
        jobs.append((x, list(range(P, 3 * P, max(1, P // 5)))))
    lv = {True: Counter(), False: Counter()}
    with ProcessPoolExecutor(max_workers=procs) as ex:
        for x, rows in ex.map(lp_one, jobs):
            tot = totally_crossed(x)
            for (M, a, f, e) in rows:
                if a is None:
                    continue
                lv[tot]["levels"] += 1
                lv[tot]["fwd > all"] += f is None or f > a + 1e-7
                lv[tot]["exact > fwd"] += f is not None and (e is None or e > f + 1e-7)
                lv[tot]["integer gap"] += f is None or math.ceil(f - 1e-7) > math.ceil(a - 1e-7)
    print(f"lp {fam}, seed {seed}: totally crossed instances {dict(lv[True])}; the others {dict(lv[False])}")
    return 0


# --- §14: fully crossed instances (domination, record chains, the counterexample to Conjecture 12.1) --------


def fully_crossed_all(n, K):
    """Every instance with n pairwise crossed cities (city 1 before city 2 before ...) under (AΔ), hub durations in
    [1, K], a symmetric central table (every value allowed by (AΔ), triangle inequality among the cities)."""
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    for d in itertools.combinations(range(1, K + 1), n):
        for dbr in itertools.combinations(range(1, K + 1), n):
            db = list(reversed(dbr))
            ranges = [range(max(1, d[j] - d[i], db[i] - db[j]), min(d[i] + d[j], db[i] + db[j]) + 1) for (i, j) in pairs]
            for vals in itertools.product(*ranges):
                D = [[0] * n for _ in range(n)]
                for (i, j), v in zip(pairs, vals):
                    D[i][j] = D[j][i] = v
                inst = dict(d=list(d), db=db, c=[0] * n, D=D, t=0, p=0)
                if RC.atri_sym(inst["d"], db, D):
                    yield inst


def tight_side(inst):
    """'I' if D(b, c) = |d_b - d_c| for every two cities, 'G' if D(b, c) = |dbar_b - dbar_c|, '' otherwise (lines: 'I')."""
    d, db, D = inst["d"], inst["db"], inst["D"]
    n = len(d)
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    if all(D[i][j] == abs(d[i] - d[j]) for (i, j) in pairs):
        return "I"
    if all(D[i][j] == abs(db[i] - db[j]) for (i, j) in pairs):
        return "G"
    return ""


def stretches(legs, M, G):
    """The stretches (location, arrival, departure) of a chain: C_I from 0, ..., C_G until M."""
    out, loc, tau = [], 0, 0
    for (a, b, s, r) in legs:
        out.append((loc, tau, s))
        loc, tau = b, r
    return out + [(G, tau, M)]


def record_chain(inst, M, legs):
    """Theorem 14.3: the chain through the records of `legs` (the stretches whose city comes before every later one in
    the crossed order), leaving each record when `legs` leaves it for the last time and flying directly to the next."""
    G = len(inst["d"]) + 1
    dur = FP.durations(list(inst["d"]), list(inst["db"]), inst["D"])
    st = stretches(legs, M, G)
    rank = lambda c: -1 if c == 0 else (10 ** 9 if c == G else inst["d"][c - 1])  # noqa: E731 (d orders the cities)
    rec = [i for i in range(len(st)) if all(rank(st[j][0]) > rank(st[i][0]) for j in range(i + 1, len(st)))]
    need(rec[0] == 0 and rec[-1] == len(st) - 1, "record_chain: hubs")
    out = []
    for i, j in zip(rec, rec[1:]):
        a, b, s = st[i][0], st[j][0], st[i][2]
        out.append((a, b, s, s + dur(a, b)))
        need(s + dur(a, b) <= st[j][1], "record_chain: timing")  # (AΔ): legs reach b no earlier
    return out


def reverse_inst(inst):
    """Time reversal: C_I and C_G exchanged, d and dbar exchanged (the crossed order is reversed)."""
    return dict(inst, d=list(inst["db"]), db=list(inst["d"]))


def reverse_chain(legs, M, G):
    sw = lambda c: G - c if c in (0, G) else c  # noqa: E731
    return [(sw(b), sw(a), M - r, M - s) for (a, b, s, r) in reversed(legs)]


def dominating_chain(inst, M, legs):
    """The forward chain of Theorem 14.3: the record chain on side I, its time reversal on side G."""
    side = tight_side(inst)
    need(side, "dominating_chain: no tight side")
    if side == "I":
        return record_chain(inst, M, legs)
    G = len(inst["d"]) + 1
    return reverse_chain(record_chain(reverse_inst(inst), M, reverse_chain(legs, M, G)), M, G)


def all_chains(inst, M, maxlegs, back=True):
    """Every chain with at most maxlegs legs that rides a flight that is not forward (back), or every chain."""
    n = len(inst["d"])
    G = n + 1
    dur = FP.durations(list(inst["d"]), list(inst["db"]), inst["D"])
    fo = fwd_flight(inst)
    res = []

    def rec(c, tau, legs, bad):
        if c == G:
            if bad or not back:
                res.append(legs)
            return
        if len(legs) >= maxlegs:
            return
        for b in range(1, G + 1):
            w = dur(c, b)
            if w is None:
                continue
            for s in range(tau, M - w + 1):
                rec(b, s + w, legs + [(c, b, s, s + w)], bad or not fo(c, b))
    rec(0, 0, [], False)
    return res


def forward_across(inst, M, fronts):
    """A forward chain that waits across every front of the list, or None (a search from (C_I, 0) on the forward
    flight arcs that leave none of their regions)."""
    n = len(inst["d"])
    G = n + 1
    dur = FP.durations(list(inst["d"]), list(inst["db"]), inst["D"])
    fo = fwd_flight(inst)
    prev = {(0, 0): None}
    q = deque([(0, 0)])
    while q:
        u = q.popleft()
        c, s = u
        nxt = [(c, s + 1)] if s < M else []
        for b in range(1, G + 1):
            if fo(c, b) and s + dur(c, b) <= M and not any(T[c] >= s and T[b] < s + dur(c, b) for T in fronts):
                nxt.append((b, s + dur(c, b)))
        for v in nxt:
            if v not in prev:
                prev[v] = u
                q.append(v)
    if (G, M) not in prev:
        return None
    path, v = [], (G, M)
    while v is not None:
        path.append(v)
        v = prev[v]
    path.reverse()
    return [(c, c2, s, s2) for (c, s), (c2, s2) in zip(path, path[1:]) if c2 != c]


def dominate_one(args):
    """Theorem 14.3 on one instance and level: on a tight side, every chain against its dominating chain (every
    front); otherwise the chains that no forward chain dominates (counted)."""
    inst, M, maxlegs = args
    allT = all_fronts(inst, M)
    side = tight_side(inst)
    chains = all_chains(inst, M, maxlegs)
    bad = 0
    first = None
    for legs in chains:
        F = [T for T in allT if not leaves_by_flight(legs, T)]
        if side:
            rho = dominating_chain(inst, M, legs)
            need(all(fwd_flight(inst)(a, b) for (a, b, s, r) in rho), "a dominating chain is not forward")
            need(all(not leaves_by_flight(rho, T) for T in F), "Theorem 14.3 fails", inst, M, legs, rho)
        elif forward_across(inst, M, F) is None:
            bad += 1
            first = first or legs
    return inst, M, side, len(chains), bad, first


def example_dominate():
    """Example 14.5: two cities, d = (1, 2), dbar = (2, 1), D = 2, M = 8; kappa = C_I -> 2 -> 1 -> C_G leaving at
    0, 3, 6, and six fronts across which kappa waits that block every forward chain."""
    inst = dict(d=[1, 2], db=[2, 1], c=[0, 0], D=[[0, 2], [2, 0]], t=0, p=0)
    kappa = [(0, 2, 0, 2), (2, 1, 3, 5), (1, 3, 6, 8)]
    fronts = [(1, 0, 2, 2), (2, 1, 2, 3), (4, 3, 2, 2), (6, 5, 4, 3), (6, 5, 5, 4), (6, 5, 7, 6)]
    return inst, 8, kappa, fronts


def main_dominate_example():
    inst, M, kappa, fronts = example_dominate()
    need(RC.atri_sym(inst["d"], inst["db"], inst["D"]) and totally_crossed(inst) and not tight_side(inst),
         "Example 14.5: the instance")
    allT = all_fronts(inst, M)
    need(all(T in allT for T in fronts), "Example 14.5: not fronts")
    need(all(not leaves_by_flight(kappa, T) for T in fronts), "Example 14.5: kappa leaves one by a flight")
    need(all((T[2] == 2) or (T[1] == 5) for T in allT if not leaves_by_flight(kappa, T)), "Example 14.5: F(kappa)")
    FC = forward_chains(inst, M)
    need(all(any(leaves_by_flight(f, T) for T in fronts) for f in FC), "Example 14.5: a forward chain passes")
    need(forward_across(inst, M, [T for T in allT if not leaves_by_flight(kappa, T)]) is None, "Example 14.5: search")
    print(f"Example 14.5: the six maps are fronts across which kappa waits; each of the {len(FC)} forward chains leaves "
          f"one of them by a flight (and the search finds no forward chain dominating kappa)", flush=True)


def main_dominate(n, K, extra, maxlegs, procs):
    """Theorem 14.3 on every pairwise crossed instance with n cities and hub durations up to K, levels Phi_0 ..
    Phi_0 + extra, every chain with at most maxlegs legs that rides a flight that is not forward: on a tight side the
    dominating chain is checked against every front; otherwise the chains no forward chain dominates are counted."""
    from concurrent.futures import ProcessPoolExecutor
    jobs = []
    for inst in fully_crossed_all(n, K):
        phi = min(a + b for a, b in zip(inst["d"], inst["db"]))
        jobs += [(inst, M, maxlegs) for M in range(phi, phi + extra + 1)]
    cnt = Counter()
    first = None
    with ProcessPoolExecutor(max_workers=procs) as ex:
        for inst, M, side, nc, bad, f in ex.map(dominate_one, jobs, chunksize=4):
            cnt[(side or "none", "chains")] += nc
            cnt[(side or "none", "instances")] += 1
            cnt["not dominated"] += bad
            if bad and (first is None or M < first[1]):
                first = (inst, M, f)
    print(f"dominate n = {n}, K = {K}, levels up to Phi_0 + {extra}, chains of at most {maxlegs} legs: tight on the side "
          f"of C_I: {cnt[('I', 'instances')]} (instance, level) pairs, {cnt[('I', 'chains')]} chains; of C_G only: "
          f"{cnt[('G', 'instances')]}, {cnt[('G', 'chains')]}; the record chain (on the side of C_G its time reversal) "
          f"dominates each. Not tight: "
          f"{cnt[('none', 'instances')]}, {cnt[('none', 'chains')]} chains, of which {cnt['not dominated']} are "
          f"dominated by no forward chain" + (f"; the first at M = {first[1]}: {first[0]['d']} {first[0]['db']} "
                                              f"{first[0]['D']}, {first[2]}" if first else ""), flush=True)
    return 0


# Proposition 14.6: the counterexample to Conjecture 12.1 (found by relax_block, then counter_search with kappa fixed)


def example_counter():
    """Proposition 14.6: the instance of Example 14.5, t = 7, p = 3, M = 14; kappa (index 6) and six other chains of a
    plan with three planes (routes and journeys); kappa has no forward swap."""
    G = 3
    inst = dict(d=[1, 2], db=[2, 1], c=[0, 0], D=[[0, 2], [2, 0]], t=7, p=3)
    A = [(0, 1, 1, 2), (1, 0, 2, 3), (0, 2, 3, 5), (2, G, 5, 6), (G, 1, 6, 8), (1, G, 8, 10), (G, 1, 10, 12),
         (1, G, 12, 14)]
    B = [(0, 1, 0, 1), (1, 0, 1, 2), (0, 1, 2, 3), (1, 0, 3, 4), (0, 1, 4, 5), (1, 2, 5, 7), (2, 1, 7, 9), (1, G, 9, 11),
         (G, 2, 11, 12), (2, G, 12, 13)]
    Cq = [(0, 2, 0, 2), (2, 0, 2, 4), (0, 2, 4, 6), (2, 1, 6, 8), (1, G, 8, 10), (G, 1, 10, 12), (1, G, 12, 14)]
    routes = [A, B, Cq]
    journeys = [[(1, 0), (1, 5), (1, 6), (0, 7)], [(2, 0), (0, 3)], [(0, 0), (0, 5)], [(1, 2), (2, 4)],
                [(1, 4), (2, 6)], [(2, 2), (1, 9)], [(0, 2), (2, 3), (1, 7)]]
    chains = [[routes[q][j] for (q, j) in jr] for jr in journeys]
    # ten fronts critical for kappa that block every forward chain (T(C_I), T(1), T(2), T(C_G)), found by the review
    fronts = [(1, 0, -1, -1), (2, 1, 0, -1), (4, 3, 5, 4), (6, 5, 5, 4), (7, 7, 5, 5), (9, 8, 7, 6), (9, 8, 8, 7),
              (9, 8, 10, 9), (11, 12, 12, 11), (11, 12, 13, 12)]
    # a flow on forward flights meeting the cut condition with p = 3 at M = 11, the work bound (found by the review)
    fwd11 = [[(0, 2, 4, 6), (2, G, 6, 7)], [(0, 1, 6, 7), (1, G, 7, 9)], [(0, 2, 2, 4), (2, G, 10, 11)],
             [(0, 2, 0, 2), (2, G, 2, 3)], [(0, 2, 0, 2), (2, G, 4, 5)], [(0, 1, 0, 1), (1, G, 9, 11)],
             [(0, 1, 8, 9), (1, G, 9, 11)]]
    return dict(inst=inst, M=14, chains=chains, k=6, routes=routes, journeys=journeys, fronts=fronts, fwd11=fwd11)


def counter_search(inst, M, t, p, k, kappa=None, pi_forward=False, limit=600.0):
    """CP-SAT search for a counterexample to Conjecture 12.1 (complete for blocking sets of at most k fronts): a unit
    flow kappa with a central flight that is not forward (fixed if given), a flow Pi of t - 1 units on passenger and
    waiting arcs (on forward flights only with pi_forward), a plane flow of p units with Y >= Pi + kappa on flight
    arcs (the cut condition, Lemma 3.1), k fronts with W_Pi = t - p - 1 (critical for kappa), and a set R of nodes
    containing (C_I, 0), not (C_G, M), closed under waiting and under every forward flight arc that leaves none of
    the k regions (so no forward chain waits across all k fronts). Returns the chains of Pi, kappa and the fronts, or
    False (infeasible) or None (not finished)."""
    from ortools.sat.python import cp_model
    n = len(inst["d"])
    G = n + 1
    dur = FP.durations(list(inst["d"]), list(inst["db"]), inst["D"])
    fo = fwd_flight(inst)
    m = cp_model.CpModel()
    locs = range(G + 1)
    arcs = [(c, s, c, s + 1, "w") for c in locs for s in range(M)]
    for a in locs:
        for b in locs:
            w = dur(a, b)
            if w is not None:
                arcs += [(a, s, b, s + w, "f" if (b == 0 or a == G) else "p") for s in range(M + 1 - w)]
    out_, in_ = {}, {}
    for j, (a, s, b, r, kd) in enumerate(arcs):
        out_.setdefault((a, s), []).append(j)
        in_.setdefault((b, r), []).append(j)
    nodes = [(c, s) for c in locs for s in range(M + 1)]

    def flow(var, units):
        for u in nodes:
            rhs = units if u == (0, 0) else (-units if u == (G, M) else 0)
            m.Add(sum(var[j] for j in out_.get(u, [])) - sum(var[j] for j in in_.get(u, [])) == rhs)
    kap = [m.NewIntVar(0, 0 if kd == "f" else 1, "") for (a, s, b, r, kd) in arcs]
    pi = [m.NewIntVar(0, 0 if kd == "f" or (pi_forward and kd == "p" and not fo(a, b)) else t - 1, "")
          for (a, s, b, r, kd) in arcs]
    y = [m.NewIntVar(0, p, "") for _ in arcs]
    flow(kap, 1)
    flow(pi, t - 1)
    flow(y, p)
    for j, (a, s, b, r, kd) in enumerate(arcs):
        if kd != "w":
            m.Add(y[j] >= kap[j] + pi[j])
    m.Add(sum(kap[j] for j, (a, s, b, r, kd) in enumerate(arcs) if kd == "p" and not fo(a, b)) >= 1)
    if kappa is not None:
        kset = set((a, s, b, r) for (a, b, s, r) in kappa)
        kw = set(waits_of(kappa, M, G))
        for j, (a, s, b, r, kd) in enumerate(arcs):
            m.Add(kap[j] == int((kd == "w" and (a, s) in kw) or (kd != "w" and (a, s, b, r) in kset)))
    piw = {(a, s): pi[j] for j, (a, s, b, r, kd) in enumerate(arcs) if kd == "w"}
    Ts = []
    for _ in range(k):
        T = [m.NewIntVar(0 if c == 0 else -1, M - 1 if c == G else M, "") for c in locs]
        for a in locs:
            for b in locs:
                if dur(a, b) is not None:
                    m.Add(T[b] <= T[a] + dur(a, b))
        Wt = []
        for c in locs:
            eqs = []
            for tau in range(-1, M + 1):
                e = m.NewBoolVar("")
                m.Add(T[c] == tau).OnlyEnforceIf(e)
                m.Add(T[c] != tau).OnlyEnforceIf(e.Not())
                eqs.append(e)
                if 0 <= tau <= M - 1:
                    v = m.NewIntVar(0, t - 1, "")
                    m.Add(v == piw[(c, tau)]).OnlyEnforceIf(e)
                    m.Add(v == 0).OnlyEnforceIf(e.Not())
                    Wt.append(v)
            m.AddExactlyOne(eqs)
        m.Add(sum(Wt) == t - p - 1)
        Ts.append(T)
    R = {u: m.NewBoolVar("") for u in nodes}
    m.Add(R[(0, 0)] == 1)
    m.Add(R[(G, M)] == 0)
    for c in locs:
        for s in range(M):
            m.AddImplication(R[(c, s)], R[(c, s + 1)])
    for (a, s, b, r, kd) in arcs:
        if kd == "p" and fo(a, b):
            lits = [R[(a, s)].Not(), R[(b, r)]]
            for T in Ts:
                lv = m.NewBoolVar("")
                m.Add(T[a] >= s).OnlyEnforceIf(lv)
                m.Add(T[b] <= r - 1).OnlyEnforceIf(lv)
                lits.append(lv)
            m.AddBoolOr(lits)
    sv = cp_model.CpSolver()
    sv.parameters.num_workers = 1
    sv.parameters.max_time_in_seconds = limit
    st = sv.Solve(m)
    if st == cp_model.INFEASIBLE:
        return False
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None
    fl = Counter({(a, s, b, r): sv.Value(pi[j]) for j, (a, s, b, r, kd) in enumerate(arcs) if kd != "w" and sv.Value(pi[j])})
    w = Counter({(a, s): sv.Value(pi[j]) for j, (a, s, b, r, kd) in enumerate(arcs) if kd == "w" and sv.Value(pi[j])})
    kp = sorted((a, b, s, r) for j, (a, s, b, r, kd) in enumerate(arcs) if kd != "w" and sv.Value(kap[j]))
    return dict(rest=decompose_flow(inst, M, fl, w), kappa=sorted(kp, key=lambda e: e[2]),
                fronts=[tuple(sv.Value(x) for x in T) for T in Ts])


def check_counter(inst, M, chains, i, p):
    """Conjecture 12.1 fails for chain i of `chains` with p planes, checked without solvers: the flow meets the cut
    condition with p (a minimum cut), chain i rides a flight that is not forward, the minimum-cut search of Lemma 10.3
    finds no forward replacement, and, every front enumerated, each forward chain leaves the region of a critical
    front by a flight. Returns (number of fronts, critical fronts, forward chains)."""
    t = len(chains)
    fo = fwd_flight(inst)
    need(RC.atri_sym(inst["d"], inst["db"], inst["D"]) and totally_crossed(inst), "check_counter: the instance")
    need(t - min_waitcross(inst, M, chains) <= p, "check_counter: the cut condition fails")
    need(any(not fo(a, b) for (a, b, s, r) in chains[i]), "check_counter: the chain is forward")
    need(forward_replacement(inst, M, chains, i, p) is None, "check_counter: the search finds a replacement")
    rest = chains[:i] + chains[i + 1:]
    allT = all_fronts(inst, M)
    crit = [T for T in allT if sum(1 for c in rest if not leaves_by_flight(c, T)) == t - p - 1]
    need(all(not leaves_by_flight(chains[i], T) for T in crit), "check_counter: a critical front left by a flight")
    FC = forward_chains(inst, M)
    need(all(any(leaves_by_flight(f, T) for T in crit) for f in FC), "check_counter: a forward chain passes")
    return len(allT), crit, FC


def min_blocking(crit, FC):
    """The least number of critical fronts that every forward chain of FC leaves by a flight (CP-SAT)."""
    from ortools.sat.python import cp_model
    m = cp_model.CpModel()
    x = [m.NewBoolVar("") for _ in crit]
    for f in FC:
        m.Add(sum(x[i] for i, T in enumerate(crit) if leaves_by_flight(f, T)) >= 1)
    m.Minimize(sum(x))
    sv = cp_model.CpSolver()
    sv.parameters.num_workers = 1
    need(sv.Solve(m) == cp_model.OPTIMAL, "min_blocking")
    return [crit[i] for i in range(len(crit)) if sv.Value(x[i])]


def main_counter_example():
    E = example_counter()
    inst, M, C, k = E["inst"], E["M"], E["chains"], E["k"]
    d, db, D, t, p = inst["d"], inst["db"], inst["D"], inst["t"], inst["p"]
    n = len(d)
    fo = fwd_flight(inst)
    cc, mm = FP.simulate(d, db, [0] * n, D, t, p, E["routes"], E["journeys"])
    need(mm == M, "Proposition 14.6: the plan", mm)
    nT, crit, FC = check_counter(inst, M, C, k, p)
    nonfwd = sum(1 for c in C for (a, b, s, r) in c if not fo(a, b))
    # the ten fronts: critical for kappa (W_{C - kappa} = t - p - 1), waited across by kappa, blocking every forward chain
    need(all(T in crit for T in E["fronts"]), "Proposition 14.6: the ten fronts are not critical")
    need(all(any(leaves_by_flight(f, T) for T in E["fronts"]) for f in FC), "Proposition 14.6: the ten fronts")
    # the least makespan: the work bound ceil((2t - p) Phi_0 / p) and a flow on forward flights at it
    phi = min(a + b for a, b in zip(d, db))
    M11 = -(-(2 * t - p) * phi // p)
    F11 = E["fwd11"]
    dur = FP.durations(list(d), list(db), D)
    need(all(c[0][0] == 0 and c[-1][1] == n + 1 and all(r == s + dur(a, b) for (a, b, s, r) in c)
             and all(c[j][1] == c[j + 1][0] and c[j][3] <= c[j + 1][2] for j in range(len(c) - 1)) for c in F11),
         "Proposition 14.6: the flow at level 11 is not made of chains")
    need(M11 == 11 and len(F11) == t and all(fo(a, b) for c in F11 for (a, b, s, r) in c)
         and all(c[-1][3] <= M11 for c in F11) and t - min_waitcross(inst, M11, F11) <= p, "Proposition 14.6: level 11")
    # the chains of the flow (any decomposition) that ride a flight that is not forward, and their forward swaps
    w = waiting_counts(C, M, n + 1)
    with_swap = 0
    kchains = chains_in_flow(inst, M, C)
    for kap in kchains:
        wk = waiting_counts([kap], M, n + 1)
        w_rest = Counter({x: w[x] - wk[x] for x in w if w[x] - wk[x] > 0})
        with_swap += forward_replacement(inst, M, [kap] + [None] * (t - 1), 0, p, w_rest=w_rest) is not None
    need((with_swap, len(kchains)) == (22, 23), "Proposition 14.6: the chains with a forward swap", with_swap)
    # every chain that can take kappa's place, forward or not: kappa only
    wk = waiting_counts([C[k]], M, n + 1)
    w_rest = Counter({x: w[x] - wk[x] for x in w if w[x] - wk[x] > 0})
    need(all_replacements(inst, M, w_rest, t, p) == [C[k]], "Proposition 14.6: another chain can replace kappa")
    # every forward swap of pi_1 (chain 0) leaves kappa with a forward swap
    w0 = waiting_counts([C[0]], M, n + 1)
    w_rest0 = Counter({x: w[x] - w0[x] for x in w if w[x] - w0[x] > 0})
    fsw = [c for c in all_replacements(inst, M, w_rest0, t, p) if all(fo(a, b) for (a, b, s, r) in c)]
    need(fsw and all(forward_replacement(inst, M, [c] + C[1:], k, p) is not None for c in fsw),
         "Proposition 14.6: a forward swap of pi_1 after which kappa has none")
    out = (f"Proposition 14.6: the plan simulated (3 planes, makespan {M}), {nonfwd} units on flights that are not "
           f"forward; for the chain {C[k]}: no forward replacement by the minimum-cut search, and each of the "
           f"{len(FC)} forward chains leaves the region of one of its {len(crit)} critical fronts ({nT} fronts) by a "
           f"flight, already of the ten listed; no other chain at all can replace it; least makespan {M11} (the work "
           f"bound, reached by a flow on forward flights); {with_swap} of the {len(kchains)} chains of the flow (any "
           f"decomposition) that ride a flight that is not forward have a forward swap; each of the {len(fsw)} forward "
           f"swaps of pi_1 leaves kappa with one")
    if _has_ortools():
        need(cpsat_with_fixed(inst, M, C, {k}, p) is False, "Proposition 14.6: CP-SAT finds a forward swap")
        mb = min_blocking(crit, FC)
        M0 = least(lambda m_: feasible(inst, m_, "all"), work_lb(inst))
        M1 = least(lambda m_: feasible(inst, m_, "fwd"), work_lb(inst))
        need(M0 == M1 == M11 and len(mb) == len(E["fronts"]), "Proposition 14.6: least makespans or blocking set")
        fs = flow_swap(inst, M, C, p)
        need(fs is not None, "Proposition 14.6: no chain of the flow has a forward swap")
        pc, swaps, nshort, nre, nneu, fail = iterated_swaps(inst, M, C)
        need(fail is None and pc == p, "Proposition 14.6: the swaps do not reach a forward flow")
        out += (f"; CP-SAT: no forward chain flown with the six others by {p} planes; the least blocking set has "
                f"{len(mb)} critical fronts; least makespan {M0} for all plans and {M1} with forward passengers; another "
                f"chain of the flow has a forward swap, and {swaps} swaps ({nre} in another decomposition) reach a "
                f"forward flow flown by {p} planes")
    print(out, flush=True)
    return 0


def windows(inst, M):
    """The times tau at which a unit of a passenger flow can wait at a location over [tau, tau + 1] (under (AΔ)):
    [0, M - Phi_0 - 1] at C_I, [d_c, M - dbar_c - 1] at a city, [Phi_0, M - 1] at C_G."""
    d, db = inst["d"], inst["db"]
    n = len(d)
    phi = min(a + b for a, b in zip(d, db))
    win = {0: set(range(0, M - phi)), n + 1: set(range(phi, M))}
    for c in range(1, n + 1):
        win[c] = set(range(d[c - 1], M - db[c - 1]))
    return win


def relax_block(inst, M, kappa, allT, FC, big=1000.0, nowin=False):
    """The windowed relaxation of §14.3 (HiGHS MIP): weights w_c(tau) in [0, big] on the window times, zero elsewhere,
    W(T) = sum_c w_c(T(c)), its least value q over the fronts, the fronts where W = q all waited across by kappa
    (W >= q + 1 on the others), and every forward chain of FC leaving one of them by a flight. True if there are such
    weights (a necessary condition for kappa to have no forward swap in some flow with t - 1 <= big), False if not.
    With nowin, the weights are allowed at every time (not a necessary condition; §14.3 uses it to show the windows
    matter). Returns False without the MIP when some forward chain of FC waits across every front kappa waits across."""
    import highspy
    G = len(inst["d"]) + 1
    win = windows(inst, M) if not nowin else {c: set(range(M)) for c in range(G + 1)}
    inf = highspy.kHighsInf
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    idx = {}
    for c in range(G + 1):
        for tau in range(M):
            idx[(c, tau)] = len(idx)
            h.addCol(0, 0, big if tau in win[c] else 0, 0, [], [])
    qi = len(idx)
    h.addCol(0, 0, big, 0, [], [])
    zi = {}
    for k, T in enumerate(allT):
        cols = [idx[(c, T[c])] for c in range(G + 1) if 0 <= T[c] < M] + [qi]
        vals = [1.0] * (len(cols) - 1) + [-1.0]
        if leaves_by_flight(kappa, T):
            h.addRow(1, inf, len(cols), cols, vals)
        else:
            zi[k] = h.getNumCol()
            h.addCol(0, 0, 1, 0, [], [])
            h.changeColIntegrality(zi[k], highspy.HighsVarType.kInteger)
            h.addRow(1, inf, len(cols) + 1, cols + [zi[k]], vals + [1.0])  # W - q >= 1 - z
            h.addRow(-inf, big, len(cols) + 1, cols + [zi[k]], vals + [big])  # z = 1 => W = q
    for f in FC:
        cols = [zi[k] for k in zi if leaves_by_flight(f, allT[k])]
        if not cols:
            return False
        h.addRow(1, inf, len(cols), cols, [1.0] * len(cols))
    h.run()
    st = h.getModelStatus()
    if st == highspy.HighsModelStatus.kInfeasible:
        return False
    need(st == highspy.HighsModelStatus.kOptimal, "relax_block: HiGHS", h.modelStatusToString(st))
    return True


def relax_one(args):
    inst, M, nowin = args
    dy, bx, D = inst["d"][1], inst["db"][0], inst["D"][0][1]  # C_I -> 2 lasts d_2, 1 -> C_G lasts dbar_1
    allT = all_fronts(inst, M)
    FC = forward_chains(inst, M)
    n, mip, blocks = 0, 0, []
    for s0 in range(M):
        for s in range(s0 + dy, M):
            for b in range(s + D, M - bx + 1):
                kappa = [(0, 2, s0, s0 + dy), (2, 1, s, s + D), (1, 3, b, b + bx)]
                n += 1
                if forward_across(inst, M, [T for T in allT if not leaves_by_flight(kappa, T)]) is not None:
                    continue  # a forward chain dominates kappa: no block
                mip += 1
                if relax_block(inst, M, kappa, allT, FC, nowin=nowin):
                    blocks.append(kappa)
    return inst, M, n, mip, blocks


def main_relax(K, Mmax, procs, nowin=False):
    """§14.3: every two-city pairwise crossed instance with hub durations up to K, every level up to Mmax, every chain
    C_I -> 2 -> 1 -> C_G (Lemma 14.7: the only shape a counterexample to Conjecture 12.1 needs on two cities) against
    the windowed relaxation (with nowin, the relaxation without windows). Needs highspy (its own process)."""
    from concurrent.futures import ProcessPoolExecutor
    jobs = [(inst, M, nowin) for inst in fully_crossed_all(2, K)
            for M in range(min(a + b for a, b in zip(inst["d"], inst["db"])), Mmax + 1)]
    tot = mips = 0
    found = []
    with ProcessPoolExecutor(max_workers=procs) as ex:
        for inst, M, n, mip, blocks in ex.map(relax_one, jobs, chunksize=1):
            tot += n
            mips += mip
            found += [(inst, M, k) for k in blocks]
    found.sort(key=lambda x: x[1])
    print(f"relax{' without windows' if nowin else ''} K = {K}, M <= {Mmax}: {len(jobs)} (instance, level) pairs, {tot} "
          f"chains C_I -> 2 -> 1 -> C_G ({mips} dominated by no forward chain, sent to the integer program); the "
          f"relaxation admits a block for {len(found)}: " + "; ".join(f"{i['d']} {i['db']} {i['D'][0][1]} M = {M} {k}"
                                                                     for i, M, k in found), flush=True)
    return 0


def search_one(args):
    inst, M, kappa, t, p, k, pifwd = args
    r = counter_search(inst, M, t, p, k, kappa=kappa, pi_forward=pifwd, limit=900.0)
    if r:
        chains = r["rest"] + [r["kappa"]]
        check_counter(inst, M, chains, t - 1, p)
    return t, p, (None if r is None else bool(r))


def main_search(tmin, tmax, k, procs, pifwd=False):
    """§14.3: on the instance and chain of Proposition 14.6 (M = 14), for every t in [tmin, tmax] and 1 <= p < t, the
    CP-SAT search counter_search with kappa fixed and k fronts; every flow found is checked by check_counter. With
    pifwd, the other chains are kept on forward flights (kappa the only unit on a flight that is not forward)."""
    from concurrent.futures import ProcessPoolExecutor
    E = example_counter()
    inst, M, kappa = E["inst"], E["M"], E["chains"][E["k"]]
    jobs = [(inst, M, kappa, t, p, k, pifwd) for t in range(tmin, tmax + 1) for p in range(1, t)]
    res = {}
    with ProcessPoolExecutor(max_workers=procs) as ex:
        for t, p, r in ex.map(search_one, jobs):
            res[(t, p)] = r
    yes = sorted(tp for tp, r in res.items() if r)
    unk = sorted(tp for tp, r in res.items() if r is None)
    print(f"search (Proposition 14.6's chain, M = {M}, {k} fronts{', the other chains forward' if pifwd else ''}): a flow without forward swap of it for (t, p) in "
          f"{yes} (each checked by minimum cuts and front enumeration); none for the other (t, p) with {tmin} <= t <= "
          f"{tmax}" + (f", not finished: {unk}" if unk else ""), flush=True)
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
    if mode in ("swap", "every", "q34", "lp"):
        if a and a[0] == "example":
            if mode == "swap":
                main_swap_example()
                main_flow_example()
                main_flow2_example()
                return 0
            if mode == "lp":
                return main_lp_example()
            print(__doc__)
            return 2
        fam, count, seed, procs = a[0], int(a[1]), int(a[2]), int(a[3])
        nmin, nmax, K = (int(v) for v in a[4:7])
        if mode == "swap":
            return main_swap(fam, count, seed, procs, nmin, nmax, K, int(a[7]) if len(a) > 7 else 3)
        if mode == "every":
            return main_swap(fam, count, seed, procs, nmin, nmax, K, int(a[7]) if len(a) > 7 else 2, every=True)
        if mode == "q34":
            return main_q34(fam, count, seed, procs, nmin, nmax, K)
        return main_lp(fam, count, seed, procs, nmin, nmax, K)
    if mode == "pairs":
        return main_pairs(int(a[0]), int(a[1]) if len(a) > 1 else 4)
    if mode == "fully" and a:
        if a[0] == "example":
            main_dominate_example()
            return main_counter_example()
        if a[0] == "dominate":
            x = [int(v) for v in a[1:]]
            return main_dominate(x[0], x[1], x[2], x[3], x[4] if len(x) > 4 else 4)
        flag = a[-1] == {"relax": "nowin", "search": "pifwd"}.get(a[0])
        x = [int(v) for v in (a[1:-1] if flag else a[1:])]  # an unknown flag fails in int()
        if a[0] == "relax":
            return main_relax(x[0], x[1], x[2] if len(x) > 2 else 4, nowin=flag)
        if a[0] == "search":
            return main_search(x[0], x[1], x[2], x[3] if len(x) > 3 else 4, pifwd=flag)
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main())
