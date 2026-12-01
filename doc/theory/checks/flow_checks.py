"""Numerical checks of doc/theory/flow-configurations.md (connected flow configurations, R_te against F).

Every lemma and theorem of the working paper is re-checked on many cases, every timetable a proof builds
is simulated, and ablations show that each hypothesis and each ingredient of the constructions is needed:

  paths    Lemma 2.1 ((AΔ) iff every flight between two different locations is a shortest route) and
           Lemma 2.2 ((SH) iff (T) and (Φ)), on random directed tables with a diagonal
  one      Theorem 3.1 (one plane): the trail of the proof (passenger paths, return walks, spliced
           closed walks) for random configurations, simulated; ablation: an arbitrary Euler trail flown
           without waiting can carry fewer passengers
  removal  Lemma 4.1: under (A1-NS) central legs become hub detours (cost kept, durations not longer,
           support connected, passengers re-routed); ablation: without (A1-NS) a plane can get longer
  two      Lemma 5.1, Theorem 5.2 (at most two planes, hub flights only, any instance), Remark 5.3 (three
           or four planes with one partner each), Corollary 5.5 (no harmful waiting with two planes, the
           templates simulated); ablations: cross blocks unsorted or reversed, drop lists reversed
  examples Examples 6.1 (R_te(14) <= 5 < 6 = F(14) under (AΔ): F by exhaustive search over scheduled
           configurations, exact by Theorem 5.3 of the note), 6.3 (three planes, (T) without (Φ)), 6.4
           (two planes, (SH) without (AΔ): every Euler trail and every wait, no timetable), 6.5 (fixed
           orders fail)
  waiting  harmful waiting against the number of planes: the family of Example 6.2 (planes that only drop
           off in one city and planes that only pick up there), and an exhaustive search of the role
           configurations over two cities under (Φ) (one crossing per plane, at the cheaper city)
  sf       (needs ortools) the strong form with free passengers: every tuple of trails on tiny
           instances, one CP-SAT model per tuple; families atri ((AΔ)), sh (hub flights shortest) and t
           ((T) without (SH)); it fails in the last two (Example 6.4)
  fixedz   (needs ortools) Example 6.6: no timetable along z, one with free passengers
  solvers  (needs ortools) Examples 6.1, 6.2, 6.3, 6.7 and the note's Proposition 5.7 with d_c = 16: R_te by
           a CP-SAT model (timed planes, untimed
           passengers), F by flowplan's CP-SAT model, F restricted to segment classes (layered model)
  highs    (needs highspy; run it in its own process) F of Examples 6.1, 6.2, 6.3 and Proposition 5.7 by HiGHS

Locations: 0 = C_I, 1..n central, n+1 = C_G. The central table is directed and has a diagonal (the Lean
network has flights i -> i), except in the modes that call flowplan.py, whose tables are symmetric
without diagonal (0: no flight).

usage: python3 flow_checks.py paths|one|removal|two <trials> <seed>
       python3 flow_checks.py examples
       python3 flow_checks.py waiting <p> <maxPerPlane> <maxDuration> [processes]
       python3 flow_checks.py sf <instances> <seed> <p> <maxDuration> <atri|sh|t> [processes]
       python3 flow_checks.py fixedz|solvers|highs
"""
import itertools
import os
import random
import sys
from collections import Counter, deque

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import aligned_checks as AC  # noqa: E402  (Inst, tmpl, template_plan, check_sched)
import flowplan as FP  # noqa: E402  (simulate, durations, build_arcs; the solvers are imported lazily)


class Fail(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Fail(msg)


# --- instances -----------------------------------------------------------------------------------

def locs(inst):
    return range(inst.n + 2)


def flights(inst):
    """Every flight of the Lean network: all ordered pairs of locations but the two hubs (and no hub
    self-loop); the central table is directed, with its diagonal."""
    G = inst.G
    out = {}
    for a in locs(inst):
        for b in locs(inst):
            if {a, b} == {0, G} or (a == b and a in (0, G)):
                continue
            out[(a, b)] = inst.dur(a, b)
    return out


def pax_arc(inst, a, b):
    return b != 0 and a != inst.G


def dist_all(inst):
    INF = float("inf")
    L = list(locs(inst))
    dd = {(a, b): (0 if a == b else INF) for a in L for b in L}
    for (a, b), w in flights(inst).items():
        dd[(a, b)] = min(dd[(a, b)], w)
    for k in L:
        for a in L:
            for b in L:
                if dd[(a, k)] + dd[(k, b)] < dd[(a, b)]:
                    dd[(a, b)] = dd[(a, k)] + dd[(k, b)]
    return dd


def atri_ok(inst):
    """(AΔ): dur(a, b) <= dur(a, x) + dur(x, b) whenever a != b and the three flights exist."""
    F = flights(inst)
    for a in locs(inst):
        for b in locs(inst):
            if a == b or (a, b) not in F:
                continue
            for x in locs(inst):
                if (a, x) in F and (x, b) in F and F[(a, b)] > F[(a, x)] + F[(x, b)]:
                    return False
    return True


def sr_ok(inst, dd=None):
    """Every flight between two different locations is a shortest route between its ends."""
    dd = dd or dist_all(inst)
    return all(w == dd[a] for a, w in flights(inst).items() if a[0] != a[1])


def sh_ok(inst, dd=None):
    """(SH): every hub flight is a shortest route, in both directions."""
    dd = dd or dist_all(inst)
    G = inst.G
    return all(dd[(0, x)] == inst.d[x - 1] and dd[(x, 0)] == inst.d[x - 1] and dd[(x, G)] == inst.db[x - 1]
               and dd[(G, x)] == inst.db[x - 1] for x in range(1, inst.n + 1))


def t_ok(inst):
    """(T), Definition 1.8 of the note, with the directed table."""
    d, db, D, n = inst.d, inst.db, inst.D, inst.n
    return all(d[j] <= d[i] + D[i][j] and d[i] <= D[i][j] + d[j] and db[j] <= db[i] + D[i][j]
               and db[i] <= D[i][j] + db[j] for i in range(n) for j in range(n))


def phi(inst):
    return min(a + b for a, b in zip(inst.d, inst.db))


def phi_ok(inst):
    """(Φ): |d_x - dbar_x| <= Φ = min_y (d_y + dbar_y) for every central city x."""
    P = phi(inst)
    return all(abs(a - b) <= P for a, b in zip(inst.d, inst.db))


def a1ns_ok(inst):
    d, db, D, n = inst.d, inst.db, inst.D, inst.n
    return all(min(d[i] + d[j], db[i] + db[j]) <= D[i][j] for i in range(n) for j in range(n))


def rand_inst(rng, mode, nmax=4, dmax=9, zero=0.15):
    """mode: any (any directed table), atri (AΔ), a1ns, near (around the bounds of (T) and (AΔ)),
    hub (no constraint on the table; used with hub-only configurations)."""
    while True:
        n = rng.randint(1, nmax)
        dr = lambda: 0 if rng.random() < zero else rng.randint(1, dmax)
        d = [dr() for _ in range(n)]
        db = [dr() for _ in range(n)]
        c = [rng.randint(0, 9) for _ in range(n)]
        D = [[0] * n for _ in range(n)]
        ok = True
        for i in range(n):
            for j in range(n):
                lo = max(abs(d[i] - d[j]), abs(db[i] - db[j]))
                hi = min(d[i] + d[j], db[i] + db[j])
                if i == j and mode == "a1ns":
                    D[i][j] = hi + rng.randint(0, 3)
                elif i == j:
                    D[i][j] = rng.randint(0, dmax)
                elif mode == "atri":
                    if lo > hi:
                        ok = False
                        break
                    D[i][j] = rng.randint(lo, hi)
                elif mode == "a1ns":
                    D[i][j] = hi + rng.randint(0, 3)
                elif mode == "near":
                    D[i][j] = max(0, rng.randint(min(lo, hi) - 2, max(lo, hi) + 2))
                else:
                    D[i][j] = rng.randint(0, 2 * dmax)
            if not ok:
                break
        if not ok:
            continue
        if mode == "atri":
            for k in range(n):
                for i in range(n):
                    for j in range(n):
                        if len({i, j, k}) == 3 and D[i][k] + D[k][j] < D[i][j]:
                            D[i][j] = D[i][k] + D[k][j]
        inst = AC.Inst(d, db, c, D)
        if mode == "atri" and not atri_ok(inst):
            continue
        if mode == "a1ns" and not a1ns_ok(inst):
            continue
        return inst


# --- configurations ------------------------------------------------------------------------------

def rand_walk(rng, inst, steps, hub_only=False):
    """A random walk C_I -> C_G (list of arcs): `steps` random flights, then the shortest way out."""
    G = inst.G
    F = flights(inst)
    cur, walk = 0, []
    for _ in range(steps):
        opts = [b for (a, b) in F if a == cur and not (hub_only and 1 <= a <= inst.n and 1 <= b <= inst.n)]
        b = rng.choice(opts)
        walk.append((cur, b))
        cur = b
    if cur == 0:
        x = rng.randint(1, inst.n)
        walk.append((0, x))
        cur = x
    if cur != G:
        walk.append((cur, G))
    return walk


def ydur(inst, Y):
    return sum(inst.dur(a, b) * k for (a, b), k in Y.items())


def ycost(inst, Y):
    return sum((inst.c[b - 1] if 1 <= b <= inst.n else 0) * k for (a, b), k in Y.items())


def balanced(inst, Y):
    bal = Counter()
    for (a, b), k in Y.items():
        bal[a] += k
        bal[b] -= k
    return all(bal[v] == (1 if v == 0 else -1 if v == inst.G else 0) for v in locs(inst))


def connected(Y):
    parent = {}

    def find(x):
        while parent.setdefault(x, x) != x:
            x = parent[x]
        return x
    for (a, b), k in Y.items():
        if k:
            parent[find(a)] = find(b)
    return len({find(a) for (a, b), k in Y.items() if k}) <= 1


def static_maxflow(inst, Ys):
    """Max number of passengers (static flow C_I -> C_G on passenger arcs, capacity sum_k Y_k(a))."""
    cap = Counter()
    for Y in Ys:
        for a, k in Y.items():
            if pax_arc(inst, *a):
                cap[a] += k
    flow = Counter()
    G = inst.G
    total = 0
    while True:
        prev = {0: None}
        q = deque([0])
        while q and G not in prev:
            v = q.popleft()
            for (a, b), cp in cap.items():
                if a == v and b not in prev and flow[(a, b)] < cp:
                    prev[b] = ((a, b), 1)
                    q.append(b)
                if b == v and a not in prev and flow[(a, b)] > 0:
                    prev[a] = ((a, b), -1)
                    q.append(a)
        if G not in prev:
            return total, +flow
        v = G
        while v != 0:
            (a, b), s = prev[v]
            flow[(a, b)] += s
            v = a if s == 1 else b
        total += 1


def flow_paths(inst, flow, t):
    """t simple paths C_I -> C_G from a flow of value >= t (cycles dropped)."""
    rem = Counter(flow)
    paths = []
    for _ in range(t):
        path, cur, seen = [], 0, {0: 0}
        while cur != inst.G:
            a = next(arc for arc, k in rem.items() if k > 0 and arc[0] == cur)
            rem[a] -= 1
            path.append(a)
            cur = a[1]
            if cur in seen:  # a cycle: cut it out of the path
                i = seen[cur]
                path = path[:i]
                seen = {v: j for v, j in seen.items() if j <= i}
            else:
                seen[cur] = len(path)
        paths.append(path)
    return paths


def simulate(inst, routes, journeys):
    """Definition 1.2 of the note, read directly: returns (cost, makespan) or raises Fail."""
    G = inst.G
    cost = mk = 0
    for legs in routes:
        need(legs, "empty route")
        here, clock = 0, 0
        for (a, b, ta, tb) in legs:
            need(a == here and ta >= clock, "route not contiguous")
            need((a, b) in flights(inst) and tb == ta + inst.dur(a, b), "not a flight")
            here, clock = b, tb
            if 1 <= b <= inst.n:
                cost += inst.c[b - 1]
        need(here == G, "route does not end in C_G")
        mk = max(mk, clock)
    used = set()
    for js in journeys:
        prev = None
        for (q, j) in js:
            need((q, j) not in used, "a leg carries two passengers")
            used.add((q, j))
            a, b, ta, tb = routes[q][j]
            if prev is None:
                need(a == 0, "journey does not start in C_I")
            else:
                need(prev[1] == a and ta >= prev[3], "journey not contiguous")
            prev = (a, b, ta, tb)
        need(prev is not None and prev[1] == G, "journey does not end in C_G")
    return cost, mk


def timed_maxflow(inst, routes, M):
    """Max number of passengers on fixed timed routes (time-expanded max flow, clean journeys)."""
    G = inst.G
    times = {0: {0}, G: {M}}
    legs = []
    for q, lg in enumerate(routes):
        for (a, b, ta, tb) in lg:
            if b == 0 or a == G:
                continue
            legs.append((a, b, ta, tb))
            times.setdefault(a, set()).add(ta)
            times.setdefault(b, set()).add(tb)
    nid = {}
    for x, ts in times.items():
        for tau in ts:
            nid[(x, tau)] = len(nid)
    graph = [[] for _ in nid]

    def add(u, v, cap):
        graph[u].append([v, cap, len(graph[v])])
        graph[v].append([u, 0, len(graph[u]) - 1])
    for x, ts in times.items():
        s = sorted(ts)
        for t1, t2 in zip(s, s[1:]):
            add(nid[(x, t1)], nid[(x, t2)], 10 ** 9)
    for (a, b, ta, tb) in legs:
        add(nid[(a, ta)], nid[(b, tb)], 1)
    src, snk = nid[(0, 0)], nid[(G, M)]
    flow = 0
    while True:
        prev = {src: None}
        dq = deque([src])
        while dq and snk not in prev:
            u = dq.popleft()
            for i, (v, cap, _) in enumerate(graph[u]):
                if cap > 0 and v not in prev:
                    prev[v] = (u, i)
                    dq.append(v)
        if snk not in prev:
            return flow
        v = snk
        while v != src:
            u, i = prev[v]
            graph[u][i][1] -= 1
            graph[v][graph[u][i][2]][1] += 1
            v = u
        flow += 1


def time_walk(inst, arcs, start=0):
    legs, clock = [], start
    for (a, b) in arcs:
        w = inst.dur(a, b)
        legs.append((a, b, clock, clock + w))
        clock += w
    return legs


def flowplan_ok(inst):
    """flowplan.simulate reads symmetric tables without diagonal, a 0 meaning no flight."""
    n = inst.n
    return all(inst.D[i][j] == inst.D[j][i] and inst.D[i][j] > 0 for i in range(n) for j in range(n) if i != j)


# --- Section 2: shortest routes ------------------------------------------------------------------

def main_paths(trials, seed):
    rng = random.Random(seed)
    st = Counter()
    for _ in range(trials):
        inst = rand_inst(rng, "atri")
        dd = dist_all(inst)
        need(sr_ok(inst, dd), f"Lemma 2.1: a flight is not a shortest route under (AΔ): {inst}")
        need(sh_ok(inst, dd) and t_ok(inst) and phi_ok(inst), f"(AΔ) without (SH), (T) or (Φ): {inst}")
        st["atri"] += 1
        for mode in ("near", "any", "a1ns"):
            inst = rand_inst(rng, mode)
            dd = dist_all(inst)
            sh, tp = sh_ok(inst, dd), t_ok(inst) and phi_ok(inst)
            need(sh == tp, f"Lemma 2.2: (SH) = {sh} but (T) and (Φ) = {tp}: {inst}")
            st[f"{mode} SH={sh}"] += 1
            if atri_ok(inst):
                need(sr_ok(inst, dd), f"Lemma 2.1 on {inst}")
            else:
                st[f"{mode} not AΔ"] += 1
                st[f"{mode} not AΔ, some flight not shortest"] += not sr_ok(inst, dd)
            if t_ok(inst) and not phi_ok(inst):
                st["(T) without (Φ)"] += 1
    print("paths", dict(sorted(st.items())))


# --- Section 3: one plane -------------------------------------------------------------------------

def one_plane_trail(inst, Y, paths):
    """The trail of Theorem 3.1: P_1 Q_1 P_2 ... Q_{t-1} P_t, closed walks spliced in.
    Returns (arcs, journeys as lists of positions)."""
    G = inst.G
    t = len(paths)
    R = Counter(Y)
    for P in paths:
        for a in P:
            R[a] -= 1
            need(R[a] >= 0, "the paths exceed the multiset")
    R = +R

    def take(v):
        a = next((arc for arc, k in R.items() if k > 0 and arc[0] == v), None)
        if a is not None:
            R[a] -= 1
            if not R[a]:
                del R[a]
        return a
    returns = []
    for _ in range(t - 1):  # walks G -> I: a walk from G can only get stuck in C_I
        cur, w = G, []
        while True:
            a = take(cur)
            if a is None:
                break
            w.append(a)
            cur = a[1]
            if cur == 0 and not any(arc[0] == 0 for arc in R):
                break
        need(cur == 0, "a return walk does not end in C_I")
        returns.append(w)
    cycles = []
    while R:  # every remaining vertex is balanced: closed walks
        v0 = next(iter(R))[0]
        cur, w = v0, []
        while True:
            a = take(cur)
            need(a is not None, "unbalanced remainder")
            w.append(a)
            cur = a[1]
            if cur == v0:
                break
        cycles.append(w)
    W, pos = [], []
    for i, P in enumerate(paths):
        pos.append(list(range(len(W), len(W) + len(P))))
        W += P
        if i < t - 1:
            W += returns[i]
    while cycles:
        verts = [0] + [b for (a, b) in W]
        k = next((k for k, C in enumerate(cycles) if any(a in verts for (a, b) in C)), None)
        need(k is not None, "a closed walk touches no vertex of the trail (support not connected)")
        C = cycles.pop(k)
        i = next(i for i, (a, b) in enumerate(C) if a in verts)
        C = C[i:] + C[:i]
        v = C[0][0]
        at = verts.index(v)  # insert after the at-th vertex of W
        W = W[:at] + C + W[at:]
        pos = [[j + len(C) if j >= at else j for j in js] for js in pos]
    return W, pos


def main_one(trials, seed):
    rng = random.Random(seed)
    st = Counter()
    for _ in range(trials):
        inst = rand_inst(rng, rng.choice(["any", "atri", "near", "a1ns"]), zero=rng.choice([0, 0.2]))
        walk = rand_walk(rng, inst, rng.randint(0, 30))
        Y = Counter(walk)
        M = ydur(inst, Y) + rng.randint(0, 3)
        tmax, flow = static_maxflow(inst, [Y])
        need(tmax >= 1, "a plane carries at least one passenger")
        t = tmax if rng.random() < 0.7 else rng.randint(1, tmax)
        paths = flow_paths(inst, flow, t)
        W, pos = one_plane_trail(inst, Y, paths)
        need(Counter(W) == Y, "the trail does not fly the multiset")
        legs = time_walk(inst, W)
        routes = [legs]
        journeys = [[(0, j) for j in js] for js in pos]
        cost, mk = simulate(inst, routes, journeys)
        need(cost == ycost(inst, Y) and mk <= M and len(journeys) == t, "Theorem 3.1")
        for js, P in zip(pos, paths):
            need([W[j] for j in js] == P, "a passenger does not ride its path")
        if flowplan_ok(inst) and not any(a == b for (a, b) in W):
            FP.simulate(inst.d, inst.db, inst.c, inst.D, t, 1, routes, journeys)
            st["also flowplan.simulate"] += 1
        st["configurations"] += 1
        st["central legs"] += sum(k for (a, b), k in Y.items() if 1 <= a <= inst.n and 1 <= b <= inst.n)
        st["passengers"] += t
        # ablation: an arbitrary Euler trail flown without waiting
        adj = {}
        for (a, b), k in Y.items():
            adj.setdefault(a, []).extend([b] * k)
        for v in adj:
            rng.shuffle(adj[v])
        stack, path = [0], []
        while stack:
            v = stack[-1]
            if adj.get(v):
                stack.append(adj[v].pop())
            else:
                path.append(stack.pop())
        path.reverse()
        arb = time_walk(inst, list(zip(path, path[1:])))
        if timed_maxflow(inst, [arb], M) < tmax:
            st["ablation: arbitrary trail carries fewer than the max flow"] += 1
    print("one", dict(sorted(st.items())))


# --- Section 4: removing central legs ------------------------------------------------------------

def reroute(inst, P):
    """Lemma 4.1: the city x of the path C_I -> x -> C_G that replaces the path P."""
    G = inst.G
    via = lambda a, b: 0 if inst.d[a - 1] + inst.d[b - 1] <= inst.db[a - 1] + inst.db[b - 1] else G
    central = [(i, a, b) for i, (a, b) in enumerate(P) if 1 <= a <= inst.n and 1 <= b <= inst.n]
    gs = [c for c in central if via(c[1], c[2]) == G]
    if gs:
        i, a, b = gs[0]
        before = [c for c in central if c[0] < i]
        x = a
        start = before[-1][2] if before else P[0][1]
    else:
        x = P[-1][0]
        start = central[-1][2] if central else P[0][1]
    need(start == x, "Lemma 4.1: the two legs do not meet")
    return x


def role_of_hub_config(inst, Ys, t):
    """Proposition 7.2: a hub-only configuration with at least t passengers gives a role configuration
    with 2t - p landings: visits, links min(B, Bbar) per city, unlinked drop-offs and pick-ups deleted,
    then links and pairs of crossings dropped."""
    p = len(Ys)
    V = [visits(inst, Y) for Y in Ys]
    Dr, Pk, Cr = [[] for _ in range(p)], [[] for _ in range(p)], [[] for _ in range(p)]
    for k in range(p):
        A, Ab = list(V[k]["A"].elements()), list(V[k]["Abar"].elements())
        Cr[k] = [y for pair in itertools.zip_longest(A, Ab) for y in pair if y is not None]
    for x in range(1, inst.n + 1):
        drops = [k for k in range(p) for _ in range(V[k]["B"][x])]
        picks = [k for k in range(p) for _ in range(V[k]["Bbar"][x])]
        for u, v in zip(drops, picks):
            Dr[u].append(x)
            Pk[v].append(x)
    tp = sum((len(C) + 1) // 2 for C in Cr) + sum(len(D) for D in Dr)
    need(tp == static_maxflow(inst, Ys)[0], "Proposition 7.2: #A + #links is not the static maximum")
    need(tp >= t, "Proposition 7.2: fewer passengers than the flow")
    while tp > t:
        u = next((k for k in range(p) if Dr[k]), None)
        if u is not None:
            x = Dr[u].pop()
            v = next(k for k in range(p) if x in Pk[k])
            Pk[v].remove(x)
        else:
            k = next(k for k in range(p) if len(Cr[k]) >= 3)
            Cr[k] = Cr[k][:-2]
        tp -= 1
    return Dr, Pk, Cr


def remove_central(inst, Y):
    G = inst.G
    Y2 = Counter()
    for (a, b), k in Y.items():
        if 1 <= a <= inst.n and 1 <= b <= inst.n:
            h = 0 if inst.d[a - 1] + inst.d[b - 1] <= inst.db[a - 1] + inst.db[b - 1] else G
            Y2[(a, h)] += k
            Y2[(h, b)] += k
        else:
            Y2[(a, b)] += k
    return Y2


def main_removal(trials, seed):
    rng = random.Random(seed)
    st = Counter()
    for _ in range(trials):
        for mode in ("a1ns", "any"):
            inst = rand_inst(rng, mode)
            p = rng.randint(1, 4)
            Ys = [Counter(rand_walk(rng, inst, rng.randint(0, 10))) for _ in range(p)]
            Y2s = [remove_central(inst, Y) for Y in Ys]
            t1, _ = static_maxflow(inst, Ys)
            t2, _ = static_maxflow(inst, Y2s)
            for Y, Y2 in zip(Ys, Y2s):
                need(balanced(inst, Y2) and connected(Y2), "Lemma 4.1: not a connected flow")
                need(ycost(inst, Y2) == ycost(inst, Y), "Lemma 4.1: cost changed")
                need(not any(1 <= a <= inst.n and 1 <= b <= inst.n for (a, b) in Y2), "central leg left")
            need(t2 >= t1, "Lemma 4.1: fewer passengers")
            # the re-routing of the proof, as written: every path becomes C_I -> x -> C_G
            if t1:
                paths = flow_paths(inst, static_maxflow(inst, Ys)[1], t1)
                use = Counter()
                for P in paths:
                    x = reroute(inst, P)
                    use[(0, x)] += 1
                    use[(x, inst.G)] += 1
                cap = Counter()
                for Y2 in Y2s:
                    cap.update(Y2)
                need(all(use[a] <= cap[a] for a in use), "Lemma 4.1: the re-routing exceeds a capacity")
                st["re-routed passengers"] += t1
            # Proposition 7.2: the hub-only configuration gives a role configuration, then t passengers
            if t2 >= p:
                t = rng.randint(p, t2)
                rc = role_of_hub_config(inst, Y2s, t)
                Dr, Pk, Cr = rc
                need(all(len(C) % 2 == 1 for C in Cr) and Counter(sum(Dr, [])) == Counter(sum(Pk, [])),
                     "Proposition 7.2: not a role configuration")
                need(sum(len(D) + len(P) + len(C) for D, P, C in zip(Dr, Pk, Cr)) == 2 * t - p,
                     "Proposition 7.2: landings")
                for k in range(p):
                    lam = (2 * sum(inst.d[x - 1] for x in Dr[k]) + 2 * sum(inst.db[x - 1] for x in Pk[k])
                           + sum(inst.d[x - 1] + inst.db[x - 1] for x in Cr[k]))
                    need(lam <= ydur(inst, Y2s[k]), "Proposition 7.2: a load grew")
                need(sum(inst.c[x - 1] for k in range(p) for x in Dr[k] + Pk[k] + Cr[k])
                     <= sum(ycost(inst, Y) for Y in Y2s), "Proposition 7.2: cost grew")
                # and back: the role configuration is a connected flow configuration with t passengers
                back = []
                for k in range(p):
                    Y = Counter()
                    for x in Dr[k]:
                        Y[(0, x)] += 1
                        Y[(x, 0)] += 1
                    for x in Pk[k]:
                        Y[(inst.G, x)] += 1
                        Y[(x, inst.G)] += 1
                    for i, x in enumerate(Cr[k]):
                        if i % 2 == 0:
                            Y[(0, x)] += 1
                            Y[(x, inst.G)] += 1
                        else:
                            Y[(inst.G, x)] += 1
                            Y[(x, 0)] += 1
                    need(balanced(inst, Y) and connected(Y), "Proposition 7.2: not a route")
                    back.append(Y)
                need(static_maxflow(inst, back)[0] >= t, "Proposition 7.2: fewer passengers")
                st["Proposition 7.2 reductions"] += 1
            longer = any(ydur(inst, Y2) > ydur(inst, Y) for Y, Y2 in zip(Ys, Y2s))
            if a1ns_ok(inst):
                need(not longer, "Lemma 4.1: a plane got longer under (A1-NS)")
                st["(A1-NS) configurations"] += 1
                st["(A1-NS) central legs removed"] += sum(k for Y in Ys for (a, b), k in Y.items()
                                                          if 1 <= a <= inst.n and 1 <= b <= inst.n)
            else:
                st["without (A1-NS)"] += 1
                st["ablation: without (A1-NS), a plane gets longer"] += longer
    print("removal", dict(sorted(st.items())))


# --- Section 5: at most two planes, hub flights only -------------------------------------------------

def e_key(inst):
    return lambda x: (inst.d[x - 1] - inst.db[x - 1], x)


def visits(inst, Y):
    """Visits of a hub-only multiset: as many drop-offs (B) as possible at every city."""
    G = inst.G
    V = {"B": Counter(), "A": Counter(), "Abar": Counter(), "Bbar": Counter()}
    for x in range(1, inst.n + 1):
        nIx, nxI, nxG, nGx = Y[(0, x)], Y[(x, 0)], Y[(x, G)], Y[(G, x)]
        b = min(nIx, nxI)
        V["B"][x], V["A"][x], V["Abar"][x], V["Bbar"][x] = b, nIx - b, nxI - b, nGx - nxI + b
        need(min(V[k][x] for k in V) >= 0, "visit decomposition")
    need(sum(V["A"].values()) == sum(V["Abar"].values()) + 1, "Lemma 3.1 of the note (crossings)")
    return V


def two_plane_plan(inst, Ys, M, variant="proof", partner=None):
    """The timetable of Theorem 5.2 (and of Remark 5.3 with a partner map: the cross drop-offs of plane k
    are picked up by plane partner[k], an injective partial map). Returns (routes, journeys, blocks) with
    blocks the cross blocks, in flown order, as lists of (city, drop arrival, pick departure)."""
    G = inst.G
    p = len(Ys)
    if partner is None:
        need(p <= 2, "two planes at most without a partner map")
        partner = [1, 0] if p == 2 else [None]
    need(len({v for v in partner if v is not None}) == len([v for v in partner if v is not None]), "partner map not injective")
    source = {v: k for k, v in enumerate(partner) if v is not None}
    V = [visits(inst, Y) for Y in Ys]
    key = e_key(inst)
    selfl = [Counter() for _ in range(p)]
    cross = [Counter() for _ in range(p)]  # cross[k][x]: drop-offs of k picked up by partner[k]
    for x in range(1, inst.n + 1):
        r, q = [0] * p, [0] * p
        for k in range(p):
            selfl[k][x] = min(V[k]["B"][x], V[k]["Bbar"][x])
            r[k], q[k] = V[k]["B"][x] - selfl[k][x], V[k]["Bbar"][x] - selfl[k][x]
        for k in range(p):
            if partner[k] is not None and partner[k] != k:
                cross[k][x] = min(r[k], q[partner[k]])
    routes, journeys = [], []
    drop_leg, pick_leg = {}, {}
    for k in range(p):
        src = source.get(k)
        cdrops = sorted(cross[k].elements(), key=key)
        sdrops = sorted(selfl[k].elements(), key=key)
        udrops = list((V[k]["B"] - selfl[k] - cross[k]).elements())
        cpicks = sorted(cross[src].elements(), key=key) if src is not None and src != k else []
        spicks = sorted(selfl[k].elements(), key=key)
        upicks = list((V[k]["Bbar"] - selfl[k] - Counter(cpicks)).elements())
        dpart = [("c", x) for x in cdrops] + [("s", x) for x in sdrops]
        dpart += [("u", x) for x in udrops]
        if variant == "unsorted":
            cp = list(cpicks)
            random.Random(len(cp) * 7 + k).shuffle(cp)
            cpicks = cp
        elif variant == "nested":  # the earliest drop-off with the latest pick-up
            cpicks = list(reversed(cpicks))
        ppart = [("u", x) for x in upicks] + [("s", x) for x in spicks] + [("c", x) for x in cpicks]
        A, Ab = list(V[k]["A"].elements()), list(V[k]["Abar"].elements())
        legs, T = [], 0
        cnt = Counter()
        for tag, x in dpart:
            cnt[(tag, x)] += 1
            drop_leg[(k, tag, x, cnt[(tag, x)])] = (len(legs), T + inst.d[x - 1])
            legs += [(0, x, T, T + inst.d[x - 1]), (x, 0, T + inst.d[x - 1], T + 2 * inst.d[x - 1])]
            T += 2 * inst.d[x - 1]
        for i, x in enumerate(A):
            journeys.append([(k, len(legs)), (k, len(legs) + 1)])
            legs += [(0, x, T, T + inst.d[x - 1]), (x, G, T + inst.d[x - 1], T + inst.d[x - 1] + inst.db[x - 1])]
            T += inst.d[x - 1] + inst.db[x - 1]
            if i < len(Ab):
                y = Ab[i]
                legs += [(G, y, T, T + inst.db[y - 1]), (y, 0, T + inst.db[y - 1], T + inst.db[y - 1] + inst.d[y - 1])]
                T += inst.d[y - 1] + inst.db[y - 1]
        work = sum(2 * inst.db[x - 1] for _, x in ppart)
        need(T + work <= M, "a plane is longer than M")
        T = M - work
        cnt = Counter()
        for tag, x in ppart:
            cnt[(tag, x)] += 1
            pick_leg[(k, tag, x, cnt[(tag, x)])] = (len(legs) + 1, T + inst.db[x - 1])
            legs += [(G, x, T, T + inst.db[x - 1]), (x, G, T + inst.db[x - 1], T + 2 * inst.db[x - 1])]
            T += 2 * inst.db[x - 1]
        routes.append(legs)
    blocks = []
    for k in range(p):
        for x in range(1, inst.n + 1):
            for i in range(1, selfl[k][x] + 1):
                (dj, da), (pj, pd) = drop_leg[(k, "s", x, i)], pick_leg[(k, "s", x, i)]
                journeys.append([(k, dj), (k, pj)])
        v = partner[k]
        if v is not None and v != k:
            blk = []
            for x in range(1, inst.n + 1):
                for i in range(1, cross[k][x] + 1):
                    (dj, da), (pj, pd) = drop_leg[(k, "c", x, i)], pick_leg[(v, "c", x, i)]
                    journeys.append([(k, dj), (v, pj)])
                    blk.append((dj, x, da, pd))
            blocks.append([(x, da, pd) for _, x, da, pd in sorted(blk)])  # in flown order
    return routes, journeys, blocks


def block_values(inst, cities):
    """Lemma 5.1: f(j) = Pre(j) + d_j + db_j + Suf(j) for a block flown in this order."""
    d = [inst.d[x - 1] for x in cities]
    db = [inst.db[x - 1] for x in cities]
    k = len(cities)
    return [sum(2 * d[i] for i in range(j)) + d[j] + db[j] + sum(2 * db[i] for i in range(j + 1, k)) for j in range(k)]


def rand_hub_config(rng, inst, p):
    """Hub-only multisets for p planes built from visits; with probability 1/2 plane 1 drops off at
    cities where plane 2 picks up (many cross links)."""
    G, n = inst.G, inst.n
    city = lambda: rng.randint(1, n)
    Ys = []
    shared = [city() for _ in range(rng.randint(0, 5))] if rng.random() < 0.5 else []
    for k in range(p):
        Y = Counter()
        drops = [city() for _ in range(rng.randint(0, 3))] + (shared if k == 0 else [])
        picks = [city() for _ in range(rng.randint(0, 3))] + (shared if k == 1 else [])
        for x in drops:
            Y[(0, x)] += 1
            Y[(x, 0)] += 1
        for x in picks:
            Y[(G, x)] += 1
            Y[(x, G)] += 1
        m = rng.choice([0, 0, 1])
        for i in range(2 * m + 1):
            x = city()
            if i % 2 == 0:
                Y[(0, x)] += 1
                Y[(x, G)] += 1
            else:
                Y[(G, x)] += 1
                Y[(x, 0)] += 1
        Ys.append(Y)
    return Ys


def rand_role_config(rng, inst, p):
    """A balanced role configuration on p planes: links (drop, pick) at random cities, odd crossings."""
    n = inst.n
    Dr, Pk = [[] for _ in range(p)], [[] for _ in range(p)]
    for _ in range(rng.randint(0, 6)):
        x = rng.randint(1, n)
        Dr[rng.randrange(p)].append(x)
        Pk[rng.randrange(p)].append(x)
    Cr = [[rng.randint(1, n) for _ in range(rng.choice([1, 1, 3]))] for _ in range(p)]
    return Dr, Pk, Cr


def schedule_two(inst, Dr, Pk, Cr):
    """Corollary 5.5: the scheduled configuration of the proof (self links, then sorted cross blocks)."""
    p = len(Dr)
    key = e_key(inst)
    lid = 0
    Ds, Ps = [[] for _ in range(p)], [[] for _ in range(p)]
    cross_d, cross_p = [[] for _ in range(p)], [[] for _ in range(p)]
    for k in range(p):
        s = Counter(Dr[k]) & Counter(Pk[k])
        for x in sorted(s.elements(), key=key):
            Ds[k].append((x, lid))
            Ps[k].append((x, lid))
            lid += 1
        cross_d[k] = sorted((Counter(Dr[k]) - s).elements(), key=key)
        cross_p[k] = sorted((Counter(Pk[k]) - s).elements(), key=key)
    if p == 2:
        for u in range(2):
            v = 1 - u
            need(Counter(cross_d[u]) == Counter(cross_p[v]), "cross links do not balance")
            ids = []
            for x in cross_d[u]:
                ids.append((x, lid))
                lid += 1
            Ds[u] = ids + Ds[u]
            Ps[v] = Ps[v] + ids
    else:
        need(not cross_d[0] and not cross_p[0], "one plane: every link is a self link")
    return Ds, Ps, [list(c) for c in Cr]


def main_two(trials, seed):
    rng = random.Random(seed)
    st = Counter()
    for _ in range(trials):
        inst = rand_inst(rng, "hub", nmax=4, dmax=rng.choice([5, 12]), zero=rng.choice([0, 0.15]))
        Dz = [[0] * inst.n for _ in range(inst.n)]
        sym = AC.Inst(inst.d, inst.db, inst.c, Dz)  # no central flight (flowplan reads 0 as none)
        p = rng.randint(1, 2)
        if rng.random() < 0.5:
            Ys = [Counter(rand_walk(rng, inst, rng.randint(0, 12), hub_only=True)) for _ in range(p)]
        else:
            Ys = rand_hub_config(rng, inst, p)
        M = max(ydur(inst, Y) for Y in Ys) + rng.choice([0, 0, rng.randint(0, 6)])
        tmax, _ = static_maxflow(inst, Ys)
        need(tmax == sum(min(sum(Y[(0, x)] for Y in Ys), sum(Y[(x, inst.G)] for Y in Ys))
                         for x in range(1, inst.n + 1)), "static max flow of a hub-only configuration")
        routes, journeys, blocks = two_plane_plan(inst, Ys, M)
        cost, mk = simulate(inst, routes, journeys)
        need(cost == sum(ycost(inst, Y) for Y in Ys) and mk <= M and len(journeys) == tmax, "Theorem 5.2")
        need([Counter((a, b) for (a, b, _, _) in r) for r in routes] == Ys, "the planes do not fly their multisets")
        FP.simulate(sym.d, sym.db, sym.c, sym.D, tmax, p, routes, journeys)
        st["configurations"] += 1
        st["(Φ) fails"] += not phi_ok(inst)
        st["passengers"] += tmax
        for blk in blocks:
            if not blk:
                continue
            st["cross blocks"] += 1
            cities = [x for x, _, _ in blk]
            need(cities == sorted(cities, key=e_key(inst)), "a cross block is not sorted by d - dbar")
            f = block_values(inst, cities)
            need([da + (M - pd) for _, da, pd in blk] == [v - 0 for v in f], "Lemma 5.1: link terms")
            e = [inst.d[x - 1] - inst.db[x - 1] for x in cities]
            for j in range(len(f) - 1):
                need(f[j + 1] - f[j] == e[j] + e[j + 1], "Lemma 5.1: increments")
            delta = sum(2 * inst.d[x - 1] for x in cities)
            pi = sum(2 * inst.db[x - 1] for x in cities)
            need(max(f) <= max(delta, pi), "Lemma 5.1: bound")
            need(all(M - pd >= 0 and da <= pd for x, da, pd in blk), "a cross link is late")
        for variant in ("unsorted", "nested"):
            try:
                r2, j2, _ = two_plane_plan(inst, Ys, M, variant)
                simulate(inst, r2, j2)
            except Fail:
                st[f"ablation {variant}: a link is late"] += 1
        # Corollary 5.5: role configurations on at most two planes
        Dr, Pk, Cr = rand_role_config(rng, inst, p)
        if p == 2 and rng.random() < 0.5:  # one plane drops off where the other picks up
            sh_ = [rng.randint(1, inst.n) for _ in range(rng.randint(1, 5))]
            Dr[0] += sh_
            Pk[1] += sh_
        if p == 1:
            Pk[0] = list(Dr[0])
        S = schedule_two(inst, Dr, Pk, Cr)
        AC.check_sched(inst, S, p)
        lam = max(2 * sum(inst.d[x - 1] for x in Dr[k]) + 2 * sum(inst.db[x - 1] for x in Pk[k])
                  + sum(inst.d[x - 1] + inst.db[x - 1] for x in Cr[k]) for k in range(p))
        need(AC.tmpl(inst, S) == lam, "Corollary 5.5: M_tmpl > max load")
        if p == 2:
            Dsw, Psw, Crw = S
            for name, Sx in (("reversed cross block", (Dsw, [list(reversed(P)) for P in Psw], Crw)),
                             ("drop list reversed", ([D[::-1] for D in Dsw], Psw, Crw))):
                st[f"ablation ({name}): M_tmpl > max load"] += AC.tmpl(inst, Sx) > lam
        tr, tj = AC.template_plan(sym, S)
        tt = len(tj)
        c2, m2 = FP.simulate(sym.d, sym.db, sym.c, sym.D, tt, p, tr, tj)
        need(m2 == lam, "the template does not end at the max load")
        st["role configurations"] += 1
        # Proposition 5.6: one pick-up per plane (or one drop-off per plane), any order and matching
        q = rng.randint(2, 5)
        one = rng.choice(["pick", "drop"])
        Dq, Pq = [[] for _ in range(q)], [[] for _ in range(q)]
        for k in range(q):
            for _ in range(rng.randint(0, 1)):
                x = rng.randint(1, inst.n)
                (Pq if one == "pick" else Dq)[k].append(x)
        for k in range(q):
            for x in (Pq if one == "pick" else Dq)[k]:
                (Dq if one == "pick" else Pq)[rng.randrange(q)].append(x)
        Cq = [[rng.randint(1, inst.n) for _ in range(rng.choice([1, 1, 3]))] for _ in range(q)]
        for D in Dq:
            rng.shuffle(D)
        for P in Pq:
            rng.shuffle(P)
        lid, Ds, Ps = 0, [[] for _ in range(q)], [[] for _ in range(q)]
        pool = {}
        for k in range(q):
            for x in Dq[k]:
                Ds[k].append((x, lid))
                pool.setdefault(x, []).append(lid)
                lid += 1
        for x in pool:
            rng.shuffle(pool[x])
        for k in range(q):
            for x in Pq[k]:
                Ps[k].append((x, pool[x].pop()))
        Sq = (Ds, Ps, Cq)
        lamq = max(2 * sum(inst.d[x - 1] for x in Dq[k]) + 2 * sum(inst.db[x - 1] for x in Pq[k])
                   + sum(inst.d[x - 1] + inst.db[x - 1] for x in Cq[k]) for k in range(q))
        if phi_ok(inst):
            need(AC.tmpl(inst, Sq) == lamq, "Proposition 5.6: harmful waiting with one pick-up per plane")
            st["Proposition 5.6 schedules"] += 1
        else:  # targeted: the inequality of (Φ) that fails, used by one link
            y = min(range(1, inst.n + 1), key=lambda z: inst.d[z - 1] + inst.db[z - 1])
            x = max(range(1, inst.n + 1), key=lambda z: abs(inst.d[z - 1] - inst.db[z - 1]))
            if inst.db[x - 1] - inst.d[x - 1] > phi(inst):  # one pick-up per plane: plane 1 drops twice at x
                Sx = ([[(x, 0), (x, 1)], [], []], [[], [(x, 0)], [(x, 1)]], [[y], [y], [y]])
            else:  # one drop-off per plane: plane 1 picks up twice at x
                Sx = ([[], [(x, 0)], [(x, 1)]], [[(x, 0), (x, 1)], [], []], [[y], [y], [y]])
            lamx = max(2 * sum(inst.d[z - 1] for z, _ in Sx[0][k]) + 2 * sum(inst.db[z - 1] for z, _ in Sx[1][k])
                       + sum(inst.d[z - 1] + inst.db[z - 1] for z in Sx[2][k]) for k in range(3))
            st["ablation: without (Φ), Proposition 5.6 fails"] += AC.tmpl(inst, Sx) > lamx
            st["ablation: without (Φ), cases"] += 1
        # Remark 5.3: p in 3..4 planes whose cross links follow a cyclic partner map
        q = rng.randint(3, 4)
        Yq = rand_hub_config(rng, inst, q)
        shared = [[rng.randint(1, inst.n) for _ in range(rng.randint(0, 4))] for _ in range(q)]
        for k in range(q):
            for x in shared[k]:
                Yq[k][(0, x)] += 1
                Yq[k][(x, 0)] += 1
                Yq[(k + 1) % q][(inst.G, x)] += 1
                Yq[(k + 1) % q][(x, inst.G)] += 1
        Mq = max(ydur(inst, Y) for Y in Yq)
        part = [(k + 1) % q for k in range(q)]
        routes, journeys, blocks = two_plane_plan(inst, Yq, Mq, partner=part)
        cost, mk = simulate(inst, routes, journeys)
        need(cost == sum(ycost(inst, Y) for Y in Yq) and mk <= Mq, "Remark 5.3")
        FP.simulate(sym.d, sym.db, sym.c, sym.D, len(journeys), q, routes, journeys)
        for blk in blocks:
            cities = [x for x, _, _ in blk]
            f = block_values(inst, cities)
            delta = sum(2 * inst.d[x - 1] for x in cities)
            pi = sum(2 * inst.db[x - 1] for x in cities)
            need(not f or max(f) <= max(delta, pi), "Lemma 5.1 (Remark 5.3)")
        st["single-partner configurations (3-4 planes)"] += 1
        st["single-partner cross links"] += sum(len(b) for b in blocks)
    print("two", dict(sorted(st.items())))


# --- Section 6: examples ----------------------------------------------------------------------------

def best_tmpl(inst, Dr, Pk, Cr):
    """Least M_tmpl over the orders of the drop-offs and pick-ups and the matchings (sorted matching)."""
    d, db = inst.d, inst.db
    lam = max(2 * sum(d[x - 1] for x in Dr[k]) + 2 * sum(db[x - 1] for x in Pk[k]) + sum(d[x - 1] + db[x - 1] for x in Cr[k])
              for k in range(len(Dr)))
    best = None
    for dro in itertools.product(*[sorted(set(itertools.permutations(D))) for D in Dr]):
        for pko in itertools.product(*[sorted(set(itertools.permutations(P))) for P in Pk]):
            arr, dep = {}, {}
            for o in dro:
                pre = 0
                for x in o:
                    arr.setdefault(x, []).append(pre + d[x - 1])
                    pre += 2 * d[x - 1]
            for o in pko:
                suf = 0
                for x in reversed(o):
                    dep.setdefault(x, []).append(suf + db[x - 1])
                    suf += 2 * db[x - 1]
            m = lam
            for x in arr:
                a, b = sorted(arr[x]), sorted(dep[x], reverse=True)
                m = max(m, max(ai + bi for ai, bi in zip(a, b)))
            best = m if best is None else min(best, m)
    return best, lam


def role_configs(n, p, s):
    """Every balanced role configuration on p planes with s landings over cities 1..n (planes ordered)."""
    def msets(k):
        return list(itertools.combinations_with_replacement(range(1, n + 1), k))
    per_plane = []
    for a in range(0, s + 1):
        for b in range(0, s + 1 - a):
            for c in range(1, s + 1 - a - b, 2):
                for Dx in msets(a):
                    for Px in msets(b):
                        for Cx in msets(c):
                            per_plane.append((Dx, Px, Cx))
    for combo in itertools.combinations_with_replacement(range(len(per_plane)), p):
        planes = [per_plane[i] for i in combo]
        if sum(len(x[0]) + len(x[1]) + len(x[2]) for x in planes) != s:
            continue
        if Counter(x for P in planes for x in P[0]) != Counter(x for P in planes for x in P[1]):
            continue
        yield [list(P[0]) for P in planes], [list(P[1]) for P in planes], [list(P[2]) for P in planes]


def least_tmpl_cost(inst, p, s, M, cmax, template=True):
    """The least c(S) over the valid scheduled configurations S with |S| = s landings and M_tmpl(S) <= M
    whose cost is at most cmax (None if there is none): every role configuration whose loads are at most
    M (one plane at a time: its drop-offs, pick-ups and an odd number of crossings), then every order
    and the best matching (sorted, city by city)."""
    n, d, db, c = inst.n, inst.d, inst.db, inst.c
    roles = [(r, x) for r in "DPC" for x in range(1, n + 1)]
    w = {("D", x): 2 * d[x - 1] for x in range(1, n + 1)}
    w.update({("P", x): 2 * db[x - 1] for x in range(1, n + 1)})
    w.update({("C", x): d[x - 1] + db[x - 1] for x in range(1, n + 1)})
    pats = []

    def grow(i, cnt, load, size):
        if i == len(roles):
            if sum(cnt[("C", x)] for x in range(1, n + 1)) % 2 == 1:
                pats.append((dict(cnt), size, sum(c[x - 1] * k for (r, x), k in cnt.items())))
            return
        k = 0
        while load + k * w[roles[i]] <= M and size + k <= s:
            cnt[roles[i]] = k
            grow(i + 1, cnt, load + k * w[roles[i]], size + k)
            k += 1
            if w[roles[i]] == 0 and k > s:
                break
        cnt[roles[i]] = 0
    grow(0, Counter(), 0, 0)
    best = [None, None]

    def done(chosen):
        bal = Counter()
        for P, _, _ in chosen:
            for x in range(1, n + 1):
                bal[x] += P.get(("D", x), 0) - P.get(("P", x), 0)
        if any(bal.values()):
            return
        cost = sum(cc for _, _, cc in chosen)
        if best[0] is not None and cost >= best[0]:
            return
        Dr = [[x for x in range(1, n + 1) for _ in range(P.get(("D", x), 0))] for P, _, _ in chosen]
        Pk = [[x for x in range(1, n + 1) for _ in range(P.get(("P", x), 0))] for P, _, _ in chosen]
        Cr = [[x for x in range(1, n + 1) for _ in range(P.get(("C", x), 0))] for P, _, _ in chosen]
        if not template or best_tmpl(inst, Dr, Pk, Cr)[0] <= M:
            best[0], best[1] = cost, (Dr, Pk, Cr)

    def rec(start, chosen, size, cost):
        if len(chosen) == p:
            if size == s:
                done(chosen)
            return
        for i in range(start, len(pats)):
            P, sz, cc = pats[i]
            if size + sz > s or cost + cc > cmax or (best[0] is not None and cost + cc >= best[0]):
                continue
            chosen.append(pats[i])
            rec(i, chosen, size + sz, cost + cc)
            chosen.pop()
    rec(0, [], 0, 0)
    return best


def main_counter():
    """Example 6.1: (AΔ), (A1-NS), aligned, every flight a shortest route; R_te(14) <= 5 < 6 = F(14)."""
    inst = AC.Inst([2, 1], [3, 1], [0, 1], [[4, 3], [3, 2]])
    G = inst.G
    need(atri_ok(inst) and sr_ok(inst) and sh_ok(inst) and a1ns_ok(inst) and phi_ok(inst), "Example 6.1: hypotheses")
    need(not [(x, y) for x in (1, 2) for y in (1, 2) if inst.d[x - 1] < inst.d[y - 1] and inst.db[y - 1] < inst.db[x - 1]],
         "Example 6.1: aligned")
    t, p, M = 11, 5, 14
    drop = Counter({(0, 1): 3, (1, 0): 3, (0, 2): 1, (2, G): 1})     # three drop-offs in 1, a crossing at 2
    pick = Counter({(0, 2): 1, (2, G): 1, (G, 1): 2, (1, G): 2})     # a crossing at 2, two pick-ups in 1
    Ys = [drop, Counter(drop), pick, Counter(pick), Counter(pick)]
    for Y in Ys:
        need(balanced(inst, Y) and connected(Y) and ydur(inst, Y) <= M, "Example 6.1: configuration")
    need(static_maxflow(inst, Ys)[0] == t and sum(ycost(inst, Y) for Y in Ys) == 5, "Example 6.1: cost 5, 11 passengers")
    m, lam = best_tmpl(inst, [[1, 1, 1], [1, 1, 1], [], [], []], [[], [], [1, 1], [1, 1], [1, 1]], [[2]] * 5)
    need((m, lam) == (15, 14), f"Example 6.1: its best template {m}, max load {lam}")
    cost, S = least_tmpl_cost(inst, p, 2 * t - p, M, 6)
    need(cost == 6, f"Example 6.1: F(14) = {cost}")
    rcost, _ = least_tmpl_cost(inst, p, 2 * t - p, M, 6, template=False)
    need(rcost == 5, f"Example 6.1: role-load bound {rcost}")  # = R_te(14) by Proposition 7.2
    print(f"Example 6.1: R_te(14) = 5 (role-load bound, Proposition 7.2; max load {lam}, best template {m}); "
          f"F(14) = {cost} by Theorem 5.3 of the note and enumeration; a configuration of cost 6: {S}")


def main_examples():
    main_counter()
    # Example 6.3: three planes, (T) and (A1-NS) hold, (Φ) fails: R_te(50) <= 19 < 23 = F(50)
    inst = AC.Inst([19, 3], [11, 3], [1, 5], [[22, 16], [16, 6]])
    G = inst.G
    need(t_ok(inst) and a1ns_ok(inst) and not phi_ok(inst) and not sh_ok(inst), "Example 6.3: hypotheses")
    t, p, M = 5, 3, 50
    v = Counter({(0, 2): 1, (2, G): 1, (G, 1): 2, (1, G): 2})
    u = Counter({(0, 1): 1, (1, 0): 1, (0, 2): 1, (2, G): 1})
    Ys = [v, u, Counter(u)]
    for Y in Ys:
        need(balanced(inst, Y) and connected(Y) and ydur(inst, Y) <= M, "Example 6.3: configuration")
    need(static_maxflow(inst, Ys)[0] == t and sum(ycost(inst, Y) for Y in Ys) == 19, "Example 6.3: cost, passengers")
    best_cost, best_S = least_tmpl_cost(inst, p, 2 * t - p, M, 23)
    need(least_tmpl_cost(inst, p, 2 * t - p, M, 23, template=False)[0] == 19, "Example 6.3: role-load bound")
    need(best_cost == 23, f"Example 6.3: F(50) = {best_cost}")
    m, lam = best_tmpl(inst, [[], [1], [1]], [[1, 1], [], []], [[2], [2], [2]])
    need((m, lam) == (52, 50), "Example 6.3: the configuration's templates need 52")
    print("Example 6.3: R_te(50) = 19 (role-load bound, Proposition 7.2), F(50) = 23 (by Theorem 5.3 of the note); best template of the cost-19 "
          f"configuration {m} > max load {lam}; a cost-23 configuration: {best_S}")
    # Example 6.4: two planes, (SH) holds, (AΔ) fails; no timetable at M = 12 (every trail, every wait)
    inst = AC.Inst([1, 3, 4], [1, 3, 2], [0, 0, 0], [[2, 5, 3], [5, 6, 5], [3, 5, 4]])
    G = inst.G
    need(sh_ok(inst) and t_ok(inst) and phi_ok(inst) and a1ns_ok(inst) and not atri_ok(inst),
         "Example 6.4: hypotheses")
    Y1 = Counter({(0, 1): 2, (1, 2): 1, (1, G): 1, (2, 0): 1})
    Y2 = Counter({(0, 1): 1, (1, G): 1, (G, 2): 1, (2, 3): 1, (3, G): 1})
    M = 12
    need([ydur(inst, Y) for Y in (Y1, Y2)] == [11, 12], "Example 6.4: durations")
    need(static_maxflow(inst, [Y1, Y2])[0] == 3, "Example 6.4: three passengers")

    def trails(Y):
        out = []

        def rec(v, rem, path):
            if not +rem:
                if v == G:
                    out.append(list(path))
                return
            for a in sorted(+rem):
                if a[0] == v:
                    rem[a] -= 1
                    path.append(a)
                    rec(a[1], rem, path)
                    path.pop()
                    rem[a] += 1
        rec(0, Counter(Y), [])
        return out

    def timings(arcs, slack):
        """Every way to fly the walk within its duration + slack: waits before each leg."""
        for waits in itertools.product(range(slack + 1), repeat=len(arcs)):
            if sum(waits) <= slack:
                legs, clock = [], 0
                for (a, b), w in zip(arcs, waits):
                    clock += w
                    legs.append((a, b, clock, clock + inst.dur(a, b)))
                    clock += inst.dur(a, b)
                yield legs
    best = 0
    T1, T2 = trails(Y1), trails(Y2)
    for w1 in T1:
        for w2 in T2:
            for r1 in timings(w1, M - ydur(inst, Y1)):
                for r2 in timings(w2, M - ydur(inst, Y2)):
                    best = max(best, timed_maxflow(inst, [r1, r2], M))
    need(best == 2, "Example 6.4: a timetable carries 3")
    print(f"Example 6.4: {len(T1)} x {len(T2)} trail pairs, every wait: at most {best} passengers in time "
          "(static max flow 3)")
    # Example 6.5: a fixed key fails, another order works (under (Φ)); three planes
    cases = [([4, 1], [3, 1], [[1, 2], [1, 2], []], [[2], [2], [1, 1]], "d - dbar"),
             ([2, 4], [1, 4], [[], [1, 2], [1, 2]], [[2, 2], [], [1, 1]], "d"),
             ([6, 1, 4], [6, 2, 2], [[2, 2, 1], [], [3]], [[], [1, 3], [2, 2]], "d - dbar")]
    for d, db, Dr, Pk, name in cases:
        inst = AC.Inst(d, db, [0] * len(d), [[0] * len(d) for _ in d])
        need(phi_ok(inst), "Example 6.5: (Φ)")
        y = min(range(1, len(d) + 1), key=lambda x: d[x - 1] + db[x - 1])
        Cr = [[y] for _ in Dr]
        key = (lambda x: (d[x - 1] - db[x - 1], x)) if name == "d - dbar" else (lambda x: (d[x - 1], x))
        # FIFO by the key: drops and picks of every plane sorted by it
        arr, dep = {}, {}
        for D in Dr:
            pre = 0
            for x in sorted(D, key=key):
                arr.setdefault(x, []).append(pre + d[x - 1])
                pre += 2 * d[x - 1]
        for P in Pk:
            suf = 0
            for x in reversed(sorted(P, key=key)):
                dep.setdefault(x, []).append(suf + db[x - 1])
                suf += 2 * db[x - 1]
        lam = max(2 * sum(d[x - 1] for x in Dr[k]) + 2 * sum(db[x - 1] for x in Pk[k]) + d[y - 1] + db[y - 1]
                  for k in range(len(Dr)))
        fifo = max([lam] + [max(a + b for a, b in zip(sorted(arr[x]), sorted(dep[x], reverse=True))) for x in arr])
        best, _ = best_tmpl(inst, Dr, Pk, Cr)
        need(fifo > lam and best == lam, f"Example 6.5 ({name})")
        print(f"Example 6.5: order by {name}: M_tmpl {fifo} > max load {lam}; best order {best}")

# --- harmful waiting: the threshold in p (Example 6.2's searches) -------------------------------------

def waiting_family(dmax, pmax):
    """m_D planes each dropping off a times at city x then crossing, m_P planes each crossing then picking
    up b times at x (m_D a = m_P b), crossings at x or at a second city y, an (AΔ) central flight x-y,
    durations up to dmax. Harmful iff the sorted matching of drop arrivals and pick departures fails."""
    found = []
    for p in range(2, pmax + 1):
        for mD in range(1, p):
            mP = p - mD
            for a in range(1, 6):
                if (mD * a) % mP or mD * a // mP > 6:
                    continue
                b = mD * a // mP
                for dx, dbx, dy, dby in itertools.product(range(1, dmax + 1), repeat=4):
                    if max(abs(dx - dy), abs(dbx - dby)) > min(dx + dy, dbx + dby):
                        continue
                    for wD in {dy + dby, dx + dbx}:
                        for wP in {dy + dby, dx + dbx}:
                            M = max(2 * a * dx + wD, wP + 2 * b * dbx)
                            arr = sorted([(2 * i - 1) * dx for i in range(1, a + 1)] * mD)
                            dep = sorted([M - (2 * j - 1) * dbx for j in range(1, b + 1)] * mP)
                            if any(u > v for u, v in zip(arr, dep)):
                                found.append((p, mD * a + p, mD, a, mP, b, dx, dbx, dy, dby, M))
    return sorted(found)


def waiting_exhaustive_one(args):
    dd, p, k = args[:3]
    require_phi = args[3] if len(args) > 3 else True
    d, db = list(dd[:2]), list(dd[2:])
    inst = AC.Inst(d, db, [0, 0], [[0, 0], [0, 0]])
    if require_phi and not phi_ok(inst):  # for two cities, (Φ) iff an (AΔ) central flight exists
        return 0, []
    y = 1 if d[0] + db[0] <= d[1] + db[1] else 2
    ms = [m for size in range(k + 1) for m in itertools.combinations_with_replacement((1, 2), size)]
    opts = [(D, P) for D in ms for P in ms]
    cnt, bad = 0, []
    for combo in itertools.combinations_with_replacement(range(len(opts)), p):
        planes = [opts[i] for i in combo]
        if Counter(x for P in planes for x in P[0]) != Counter(x for P in planes for x in P[1]) or not any(P[0] for P in planes):
            continue
        cnt += 1
        lam = max(2 * sum(d[x - 1] for x in P[0]) + 2 * sum(db[x - 1] for x in P[1]) + d[y - 1] + db[y - 1]
                  for P in planes)
        fast = False
        for order in ((1, 2), (2, 1)):  # a global order of the two cities first (cheap), then every order
            arr, dep = {}, {}
            for P in planes:
                pre = 0
                for x in sorted(P[0], key=order.index):
                    arr.setdefault(x, []).append(pre + d[x - 1])
                    pre += 2 * d[x - 1]
                suf = 0
                for x in reversed(sorted(P[1], key=order.index)):
                    dep.setdefault(x, []).append(suf + db[x - 1])
                    suf += 2 * db[x - 1]
            if all(a + b <= lam for x in arr for a, b in zip(sorted(arr[x]), sorted(dep[x], reverse=True))):
                fast = True
                break
        if fast:
            continue
        m, lam2 = best_tmpl(inst, [list(P[0]) for P in planes], [list(P[1]) for P in planes], [[y]] * p)
        if m > lam2:
            bad.append((d, db, planes, lam2, m))
    return cnt, bad


def main_waiting(p, k, dmax, procs):
    fam = waiting_family(12, 5)
    need(fam and fam[0][0] == 5 and fam[0][1] == 11, "the family's least p and t")
    print(f"family: {len(fam)} harmful configurations with p <= 5 and durations <= 12; the least: {fam[0]}")
    cnt, bad = waiting_exhaustive_one(((19, 3, 11, 3), 3, 2, False))  # control: Example 6.3, without (Φ)
    need(bad, "control: the search misses Example 6.3")
    print(f"control (Example 6.3's durations, (Φ) not required, p = 3): {len(bad)} harmful of {cnt}")
    from multiprocessing import Pool
    tot, bads = 0, []
    with Pool(procs) as pool:
        for cnt, bad in pool.imap_unordered(waiting_exhaustive_one,
                                            [(dd, p, k) for dd in itertools.product(range(1, dmax + 1), repeat=4)],
                                            chunksize=8):
            tot += cnt
            bads += bad
    print(f"exhaustive, two cities, (Φ), p = {p}, at most {k} drop-offs and {k} pick-ups per plane, durations "
          f"<= {dmax}: {tot} configurations, {len(bads)} with harmful waiting")
    for b in bads[:3]:
        print("  harmful:", b)


# --- strong form (CP-SAT) ----------------------------------------------------------------------------

def cp_schedule(d, db, D, t, M, Ys, z=None, limit=60.0):
    """Exact: can the planes fly exactly their multisets (any order, waiting) within M and carry t
    passengers on clean timed journeys (with z: on arc a at most z(a) passengers)? Symmetric tables."""
    from ortools.sat.python import cp_model
    n = len(d)
    G = n + 1
    dur = FP.durations(d, db, D)
    tarcs = FP.build_arcs(n, dur, M)
    sarcs = {(a, b) for a in range(n + 2) for b in range(n + 2) if dur(a, b) is not None}
    out_a, in_a = {}, {}
    for k, (a, ta, b, tb, fl) in enumerate(tarcs):
        out_a.setdefault((a, ta), []).append(k)
        in_a.setdefault((b, tb), []).append(k)
    nodes = set(out_a) | set(in_a)
    m = cp_model.CpModel()
    ys = []
    for Y in Ys:
        yq = [0 if (fl and Y.get((a, b), 0) == 0) else m.NewBoolVar("") for (a, ta, b, tb, fl) in tarcs]
        for node in nodes:
            rhs = 1 if node == (0, 0) else (-1 if node == (G, M) else 0)
            m.Add(sum(yq[k] for k in out_a.get(node, [])) - sum(yq[k] for k in in_a.get(node, [])) == rhs)
        for a in sarcs:
            m.Add(sum(yq[k] for k, arc in enumerate(tarcs) if arc[4] and (arc[0], arc[2]) == a) == Y.get(a, 0))
        ys.append(yq)
    w = [0 if (fl and (b == 0 or a == G or (z is not None and z.get((a, b), 0) == 0))) else m.NewIntVar(0, t, "")
         for (a, ta, b, tb, fl) in tarcs]
    for node in nodes:
        rhs = t if node == (0, 0) else (-t if node == (G, M) else 0)
        m.Add(sum(w[k] for k in out_a.get(node, [])) - sum(w[k] for k in in_a.get(node, [])) == rhs)
    for k, (a, ta, b, tb, fl) in enumerate(tarcs):
        if fl and not isinstance(w[k], int):
            m.Add(w[k] <= sum(ys[q][k] for q in range(len(Ys)) if not isinstance(ys[q][k], int)))
    if z is not None:
        for a in sarcs:
            lst = [w[k] for k, arc in enumerate(tarcs) if arc[4] and (arc[0], arc[2]) == a and not isinstance(w[k], int)]
            if lst:
                m.Add(sum(lst) <= z.get(a, 0))
    s = cp_model.CpSolver()
    s.parameters.num_workers = 1
    s.parameters.max_time_in_seconds = limit
    stt = s.Solve(m)
    if stt == cp_model.INFEASIBLE:
        return False
    need(stt in (cp_model.OPTIMAL, cp_model.FEASIBLE), "CP-SAT did not finish")
    return True


def tiny_multisets(inst, Mcap):
    G = inst.G
    F = {a: w for a, w in flights(inst).items() if a[0] != a[1]}
    found = set()

    def dfs(v, rem, ms):
        if v == G:
            found.add(tuple(sorted(ms.items())))
        for (a, b), w in F.items():
            if a == v and w <= rem and (w > 0 or ms[(a, b)] < 2):
                ms[(a, b)] += 1
                dfs(b, rem - w, ms)
                ms[(a, b)] -= 1
                if not ms[(a, b)]:
                    del ms[(a, b)]
    dfs(0, Mcap, Counter())
    return [Counter(dict(x)) for x in found]


def sf_instance(args):
    idx, seed, p, dmax, family = args
    rng = random.Random(seed * 7919 + idx)
    while True:
        n = rng.choice((2, 2, 3))
        d = [rng.randint(1, dmax) for _ in range(n)]
        db = [rng.randint(1, dmax) for _ in range(n)]
        D = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                D[i][j] = D[j][i] = rng.randint(1, dmax + 2)
        inst = AC.Inst(d, db, [0] * n, D)
        if family == "sh" and sh_ok(inst):
            break
        if family == "t" and t_ok(inst) and not sh_ok(inst):
            break
        if family == "atri" and atri_ok(inst):
            break
    Mcap = 3 * dmax if p == 2 else 2 * dmax + 2
    ms = tiny_multisets(inst, Mcap)
    st = Counter()
    bad = []
    for tup in itertools.combinations_with_replacement(range(len(ms)), p):
        Ys = [ms[i] for i in tup]
        tmax, _ = static_maxflow(inst, Ys)
        if tmax <= p:
            continue
        M = max(ydur(inst, Y) for Y in Ys)
        st["configurations"] += 1
        if cp_schedule(d, db, D, tmax, M, Ys):
            st["schedulable"] += 1
        elif len(bad) < 2:
            bad.append((d, db, D, [sorted(Y.items()) for Y in Ys], tmax, M))
    return st, bad


def main_sf(count, seed, p, dmax, family, procs):
    from multiprocessing import Pool
    tot = Counter()
    bads = []
    with Pool(procs) as pool:
        for st, bad in pool.imap_unordered(sf_instance, [(i, seed, p, dmax, family) for i in range(count)]):
            tot.update(st)
            bads += bad
    print("sf", family, f"p={p}", dict(tot))
    for b in bads[:3]:
        print("  not schedulable:", b)
    if family == "atri":
        need(tot["configurations"] == tot["schedulable"], "the strong form fails under (AΔ)")


def main_fixedz():
    d, db, D = [1, 11], [11, 6], [[0, 10], [10, 0]]
    Ys = [Counter({(0, 1): 3, (0, 2): 1, (1, 2): 2, (1, 3): 1, (2, 0): 3}),
          Counter({(0, 1): 1, (0, 2): 1, (1, 0): 1, (1, 2): 2, (2, 3): 3, (3, 1): 2}),
          Counter({(0, 1): 2, (0, 2): 1, (1, 0): 2, (1, 2): 2, (2, 3): 3, (3, 1): 2})]
    z = Counter({(0, 1): 6, (1, 2): 6, (2, 3): 6})
    inst = AC.Inst(d, db, [0, 0], D)
    need(atri_ok(inst), "Example 6.6: (AΔ)")
    for Y in Ys:
        need(balanced(inst, Y) and connected(Y) and ydur(inst, Y) <= 80, "Example 6.6: configuration")
    fixed = cp_schedule(d, db, D, 6, 80, Ys, z=z, limit=600)
    free = cp_schedule(d, db, D, 6, 80, Ys, limit=600)
    need(not fixed and free, "Example 6.6")
    print("Example 6.6: with z fixed no timetable; with free passengers a timetable exists")


EXAMPLES = {  # name: (d, db, c, D symmetric without diagonal, t, p, levels)
    "6.1": ([2, 1], [3, 1], [0, 1], [[0, 3], [3, 0]], 11, 5, (13, 14, 15)),
    "6.1b": ([2, 1], [3, 1], [0, 1], [[0, 2], [2, 0]], 11, 5, (13, 14, 15)),
    "6.2": ([1, 3, 4, 7, 10, 10], [5, 7, 4, 9, 6, 7], [9, 9, 4, 4, 9, 1],
            [[0, 2, 3, 6, 9, 9], [2, 0, 3, 4, 7, 7], [3, 3, 0, 5, 6, 6], [6, 4, 5, 0, 3, 3], [9, 7, 6, 3, 0, 1],
             [9, 7, 6, 3, 1, 0]], 11, 5, (49, 50, 51)),
    "6.3": ([19, 3], [11, 3], [1, 5], [[0, 16], [16, 0]], 5, 3, (50,)),
    "6.7": ([4, 8, 12], [12, 7, 7], [1, 1, 2], [[0, 5, 8], [5, 0, 4], [8, 4, 0]], 5, 3, (36, 37, 38)),
    "5.7": ([3, 19], [3, 11], [5, 1], [[0, 16], [16, 0]], 7, 4, (50,)),  # the note's Proposition 5.7, (T)
}


def cp_rte(d, db, c, D, t, p, M, limit=600.0):
    """R_te(M): p plane units in the time-expanded network, t passenger units of static flow on the
    passenger arcs, passengers <= plane traversals on every flight (all times together). CP-SAT."""
    from ortools.sat.python import cp_model
    n = len(d)
    G = n + 1
    dur = FP.durations(d, db, D)
    tarcs = FP.build_arcs(n, dur, M)
    m = cp_model.CpModel()
    y = [m.NewIntVar(0, p, "") for _ in tarcs]
    out_a, in_a = {}, {}
    for k, (a, ta, b, tb, fl) in enumerate(tarcs):
        out_a.setdefault((a, ta), []).append(k)
        in_a.setdefault((b, tb), []).append(k)
    for nd in set(out_a) | set(in_a):
        rhs = p if nd == (0, 0) else (-p if nd == (G, M) else 0)
        m.Add(sum(y[k] for k in out_a.get(nd, [])) - sum(y[k] for k in in_a.get(nd, [])) == rhs)
    sarcs = [(a, b) for a in range(n + 2) for b in range(n + 2) if dur(a, b) is not None and b != 0 and a != G]
    z = {a: m.NewIntVar(0, t, "") for a in sarcs}
    for v in range(n + 2):
        m.Add(sum(z[a] for a in sarcs if a[0] == v) - sum(z[a] for a in sarcs if a[1] == v)
              == (t if v == 0 else -t if v == G else 0))
    for a in sarcs:
        m.Add(z[a] <= sum(y[k] for k, arc in enumerate(tarcs) if arc[4] and (arc[0], arc[2]) == a))
    m.Minimize(sum((c[b - 1] if fl and 1 <= b <= n else 0) * y[k] for k, (a, ta, b, tb, fl) in enumerate(tarcs)))
    sv = cp_model.CpSolver()
    sv.parameters.num_workers = 1
    sv.parameters.max_time_in_seconds = limit
    st = sv.Solve(m)
    if st == cp_model.INFEASIBLE:
        return None
    need(st == cp_model.OPTIMAL, "CP-SAT did not finish")
    return round(sv.ObjectiveValue())


def class_flow(d, db, c, D, t, p, M, cls, limit=600.0):
    """F(M) over the plans whose segments (route parts between hub visits) are visits (one landing) or,
    for cls = relay, C_I -> x -> y -> C_G and C_G -> x -> y -> C_I, or, for cls = seg2, any segment with
    two landings. Plane flow on layers (hub of departure, landings so far), passengers as in flowplan."""
    from ortools.sat.python import cp_model
    n = len(d)
    G = n + 1
    dur = FP.durations(d, db, D)
    hubs = (0, G)
    two = {"visits": set(), "relay": {(0, G), (G, 0)}, "seg2": {(0, 0), (0, G), (G, 0), (G, G)}}[cls]
    parcs = []
    for tau in range(M + 1):
        for x in range(n + 2):
            for L in (["H"] if x in hubs else ["F0", "FG", "S0", "SG"]):
                if tau < M:
                    parcs.append(((x, tau, L), (x, tau + 1, L), None, 0))
        for h in hubs:
            for x in range(1, n + 1):
                w = dur(h, x)
                if w is not None and tau + w <= M:
                    parcs.append(((h, tau, "H"), (x, tau + w, "F0" if h == 0 else "FG"), (h, x), c[x - 1]))
        for x in range(1, n + 1):
            for h in hubs:
                Lf, Ls = ("F0", "S0") if h == 0 else ("FG", "SG")
                for h2 in hubs:
                    w = dur(x, h2)
                    if w is not None and tau + w <= M:
                        parcs.append(((x, tau, Lf), (h2, tau + w, "H"), (x, h2), 0))
                        if (h, h2) in two:
                            parcs.append(((x, tau, Ls), (h2, tau + w, "H"), (x, h2), 0))
                if any(a == h for a, b in two):
                    for yy in range(1, n + 1):
                        w = dur(x, yy)
                        if w is not None and tau + w <= M:
                            parcs.append(((x, tau, Lf), (yy, tau + w, Ls), (x, yy), c[yy - 1]))
    m = cp_model.CpModel()
    y = [m.NewIntVar(0, p, "") for _ in parcs]
    out_, in_ = {}, {}
    for k, (u, v, fl, cc) in enumerate(parcs):
        out_.setdefault(u, []).append(k)
        in_.setdefault(v, []).append(k)
    for nd in set(out_) | set(in_):
        rhs = p if nd == (0, 0, "H") else (-p if nd == (G, M, "H") else 0)
        m.Add(sum(y[k] for k in out_.get(nd, [])) - sum(y[k] for k in in_.get(nd, [])) == rhs)
    tarcs = FP.build_arcs(n, dur, M)
    z = [m.NewIntVar(0, 0 if fl and (b == 0 or a == G) else t, "") for (a, ta, b, tb, fl) in tarcs]
    o2, i2 = {}, {}
    for k, (a, ta, b, tb, fl) in enumerate(tarcs):
        o2.setdefault((a, ta), []).append(k)
        i2.setdefault((b, tb), []).append(k)
    for nd in set(o2) | set(i2):
        rhs = t if nd == (0, 0) else (-t if nd == (G, M) else 0)
        m.Add(sum(z[k] for k in o2.get(nd, [])) - sum(z[k] for k in i2.get(nd, [])) == rhs)
    cap = {}
    for k, (u, v, fl, cc) in enumerate(parcs):
        if fl is not None:
            cap.setdefault((fl[0], u[1], fl[1]), []).append(y[k])
    for k, (a, ta, b, tb, fl) in enumerate(tarcs):
        if fl:
            m.Add(z[k] <= sum(cap.get((a, ta, b), [])))
    m.Minimize(sum(cc * y[k] for k, (u, v, fl, cc) in enumerate(parcs) if cc))
    sv = cp_model.CpSolver()
    sv.parameters.num_workers = 1
    sv.parameters.max_time_in_seconds = limit
    st = sv.Solve(m)
    if st == cp_model.INFEASIBLE:
        return None
    need(st == cp_model.OPTIMAL, "CP-SAT did not finish")
    return round(sv.ObjectiveValue())


def main_solvers():
    expect_rte = {"5.7": (30,), "6.1": (7, 5, 4), "6.1b": (7, 5, 4), "6.2": (35, 32, 29), "6.3": (19,), "6.7": (None, 10, 10)}
    expect_f = {"5.7": (34,), "6.1": (7, 6, 4), "6.1b": (7, 6, 4), "6.2": (35, 35, 29), "6.3": (23,), "6.7": (None, 10, 10)}
    for name, (d, db, c, D, t, p, levels) in EXAMPLES.items():
        inst = AC.Inst(d, db, c, D)
        need(atri_ok(inst) == (name not in ("6.3", "5.7")), f"Example {name}: (AΔ)")
        if name == "5.7":
            need(t_ok(inst) and not phi_ok(inst), "Proposition 5.7 with d_c = 16: (T) without (Φ)")
        rte = tuple(cp_rte(d, db, c, D, t, p, M) for M in levels)
        f = []
        for M in levels:
            try:
                r = FP._solve_cpsat(d, db, c, D, t, p, M, 1800, workers=1)
            except RuntimeError as e:
                raise Fail(f"CP-SAT: {e}")
            if r is not None:
                cost, mk = FP.simulate(d, db, c, D, t, p, r[1], r[2])
                need(cost == r[0] and mk <= M, "a CP-SAT plan does not simulate")
            f.append(r[0] if r else None)
        need(rte == expect_rte[name] and tuple(f) == expect_f[name], f"Example {name}: R_te {rte}, F {f}")
        line = f"Example {name}: levels {levels}: R_te {rte}, F {tuple(f)}"
        if name == "6.7":
            cl = {cls: tuple(class_flow(d, db, c, D, t, p, M, cls) for M in levels) for cls in ("relay", "seg2")}
            need(all(v is None for vs in cl.values() for v in vs), "Example 6.7: a class reaches 37 or 38")
            line += f"; one central flight per segment {cl['relay']}, two landings per segment {cl['seg2']}"
        print(line, flush=True)


def main_highs():
    expect = {"5.7": (34,), "6.1": (7, 6, 4), "6.1b": (7, 6, 4), "6.2": (35, 35, 29), "6.3": (23,)}
    for name in expect:
        d, db, c, D, t, p, levels = EXAMPLES[name]
        f = []
        for M in levels:
            r = FP.min_cost(d, db, c, D, t, p, M, time_limit=1800)
            if r is not None:
                cost, mk = FP.simulate(d, db, c, D, t, p, r[1], r[2])
                need(cost == r[0] and mk <= M, "a HiGHS plan does not simulate")
            f.append(r[0] if r else None)
        need(tuple(f) == expect[name], f"Example {name}: F {f}")
        print(f"Example {name}: levels {levels}: F by HiGHS {tuple(f)}", flush=True)


if __name__ == "__main__":
    mode = sys.argv[1]
    try:
        if mode == "paths":
            main_paths(int(sys.argv[2]), int(sys.argv[3]))
        elif mode == "one":
            main_one(int(sys.argv[2]), int(sys.argv[3]))
        elif mode == "removal":
            main_removal(int(sys.argv[2]), int(sys.argv[3]))
        elif mode == "two":
            main_two(int(sys.argv[2]), int(sys.argv[3]))
        elif mode == "examples":
            main_examples()
        elif mode == "sf":
            main_sf(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6],
                    int(sys.argv[7]) if len(sys.argv) > 7 else 4)
        elif mode == "waiting":
            main_waiting(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]) if len(sys.argv) > 5 else 4)
        elif mode == "fixedz":
            main_fixedz()
        elif mode == "solvers":
            main_solvers()
        elif mode == "highs":
            main_highs()
        else:
            raise SystemExit(__doc__)
    except Fail as e:
        print("FAIL:", e)
        raise SystemExit(1)
