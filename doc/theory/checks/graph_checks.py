"""Checks of the working paper doc/theory/general-graphs.md (MultiZenoTravel on a flight graph).

A flight graph U has the locations 0 = C_I, 1..n (cities) and n + 1 = C_G, a duration of at least 1
for some ordered pairs of different locations (the flights), and a landing cost for every city.
Nothing here imports another script of this directory: the flow model, the thread configurations
on graphs, their plans, the simulator, the search and the reduction are written for this paper.

  flow model      integer plane and passenger flows in the time-expanded network (CP-SAT, one
                  worker), any passenger on any flight, decomposed into routes and journeys and
                  simulated by `simulate`
  configuration   r return routes (simple paths C_G -> C_I of U), their flights dealt to the planes
                  in ordered blocks, a simple path of U for every way of a plane (Definition 4.1);
                  `evaluate` (earliest timetable, a longest path), `plan_of` (Theorem 4.2(a)),
                  `simulate`
  search          `search`: a configuration of cost <= C with a timetable <= M, or None; every
                  list of routes, every dealing into blocks, pruned by bounds valid for every
                  completion; `brute` enumerates without pruning
  reduction       `reduce_plan`: the proof of Theorem 4.2(b) run on a plan (threads of the plan on
                  its legs, the three moves, the configuration read with the planes' own walks made
                  simple), every state re-checked

usage (python3 graph_checks.py MODE ...; every mode but `selftest` needs ortools):
  selftest [count seed]         random configurations are plans; search against brute force
  examples                      the instances named in the paper
  least FAM count seed [nmin nmax rmax pmax pmin]
                                least makespans (costs 0): flow model, reduction, search, and the
                                metric closure when U has no hub flight
  fronts FAM count seed [nmin nmax rmax pmax span pmin zero]
                                F(M) with costs on a window of levels: flow model, reduction,
                                search; the closure as a relaxation; the sufficient condition
                                (zero: the percentage of cities of cost 0, default 0)
  drawn FAM count seed [nmin nmax rmax pmax pmin]
                                the reduction on plans drawn with random objectives
  scale FAM count seed [nmin nmax tmax]
                                at every level, the least number of planes for t passengers,
                                t up to tmax; the plan reduced (r = t - p grows with t)
  flights FAM count seed [nmin nmax K]
                                cliques with one flight per pair and a cost per flight, against U
  f2023 count seed              the reduction f of arXiv:2304.14659 on small graphs, both ways
  tally FILE ...                the figures of sections 5.2 and 5.3 from the JSON lines of several runs
FAM: path cycle star tree grid sparse hubflight directed (comma-separated lists are accepted).
An optional last argument out=FILE appends JSON lines.
"""
import itertools
import json
import random
import sys
import time

INF = float("inf")


class Failure(AssertionError):
    pass


def must(ok, *what):
    if not ok:
        raise Failure(" ".join(str(w) for w in what))


# ---------------------------------------------------------------- graphs

class Graph:
    def __init__(self, n, dur, c, name="", flight_cost=None):
        self.n, self.G, self.name = n, n + 1, name
        self.dur = dict(dur)
        self.c = list(c)
        # flight_cost: an optional cost per flight (the model of section 6); None = landing costs
        self.flight_cost = flight_cost
        for (a, b), v in self.dur.items():
            must(a != b and v >= 1, "bad flight", a, b, v)
        V = n + 2
        self.out = {a: sorted(b for (x, b) in self.dur if x == a) for a in range(V)}
        self.dist = [[0 if a == b else self.dur.get((a, b), INF) for b in range(V)] for a in range(V)]
        self.mincost = [[0 if a == b else (self.fcost(a, b) if (a, b) in self.dur else INF) for b in range(V)]
                        for a in range(V)]
        for k in range(V):
            for a in range(V):
                for b in range(V):
                    self.dist[a][b] = min(self.dist[a][b], self.dist[a][k] + self.dist[k][b])
                    self.mincost[a][b] = min(self.mincost[a][b], self.mincost[a][k] + self.mincost[k][b])
        self._paths, self._pareto = {}, {}

    def cost(self, v):
        return self.c[v - 1] if 1 <= v <= self.n else 0

    def fcost(self, a, b):
        return self.flight_cost[(a, b)] if self.flight_cost is not None else self.cost(b)

    def undirected(self):
        return all(self.dur.get((b, a)) == v for (a, b), v in self.dur.items())

    def hub_flight(self):
        return (0, self.G) in self.dur or (self.G, 0) in self.dur

    def plen(self, P):
        return sum(self.dur[(P[i], P[i + 1])] for i in range(len(P) - 1))

    def pcost(self, P):
        return sum(self.fcost(P[i], P[i + 1]) for i in range(len(P) - 1))

    def paths(self, a, b):
        """Every simple path from a to b, as a tuple of locations ((a,) if a = b)."""
        if (a, b) not in self._paths:
            found = []

            def go(P):
                x = P[-1]
                if x == b:
                    found.append(tuple(P))
                    return
                for y in self.out[x]:
                    if y not in P:
                        P.append(y)
                        go(P)
                        P.pop()
            go([a])
            self._paths[(a, b)] = found
        return self._paths[(a, b)]

    def pareto(self, a, b):
        """The simple paths from a to b that are minimal for (duration, cost): (duration, cost, path)."""
        if (a, b) not in self._pareto:
            pts = sorted((self.plen(P), self.pcost(P), P) for P in self.paths(a, b))
            keep = []
            for d, k, P in pts:
                if not keep or k < keep[-1][1]:
                    keep.append((d, k, P))
            self._pareto[(a, b)] = keep
        return self._pareto[(a, b)]

    def describe(self):
        es = sorted(self.dur.items())
        if self.undirected():
            txt = " ".join(f"{a}-{b}:{v}" for (a, b), v in es if a < b)
        else:
            txt = " ".join(f"{a}>{b}:{v}" for (a, b), v in es)
        return f"n={self.n} [{txt}] c={self.c}"

    def size(self):
        return (self.n, len(self.dur), sum(self.dur.values()), sum(self.c))


def undirected_graph(n, edges, c, name=""):
    dur = {}
    for (a, b), v in edges.items():
        dur[(a, b)] = dur[(b, a)] = v
    return Graph(n, dur, c, name)


def closure(U):
    """The metric closure: a flight a -> b of duration dist_U(a, b) for every pair of different locations
    joined by a route, except the two hubs."""
    dur = {}
    for a in range(U.n + 2):
        for b in range(U.n + 2):
            if a != b and {a, b} != {0, U.G} and U.dist[a][b] < INF:
                dur[(a, b)] = U.dist[a][b]
    return Graph(U.n, dur, U.c, U.name + "/closure")


def closure_condition(U):
    """Every pair of different locations joined by a route, the two hubs excepted, has a shortest route whose
    inner landings are free."""
    for a in range(U.n + 2):
        for b in range(U.n + 2):
            if a == b or {a, b} == {0, U.G} or U.dist[a][b] == INF:
                continue
            if not any(U.plen(P) == U.dist[a][b] and all(U.cost(v) == 0 for v in P[1:-1]) for P in U.paths(a, b)):
                return False
    return True


FAMILIES = ("path", "cycle", "star", "tree", "grid", "sparse", "hubflight", "directed")


def draw(fam, n, rng, K=3, costs=False, zero=0):
    V, G = n + 2, n + 1
    E = set()

    def add(a, b):
        if a != b:
            E.add((min(a, b), max(a, b)))
    if fam == "path":
        for a in range(V - 1):
            add(a, a + 1)
    elif fam == "cycle":
        k = rng.randint(1, n - 1)
        order = [0] + list(range(1, k + 1)) + [G] + list(range(k + 1, n + 1))
        for i in range(V):
            add(order[i], order[(i + 1) % V])
    elif fam == "star":
        for a in range(V):
            add(1, a)
    elif fam in ("tree", "sparse", "hubflight"):
        while True:
            E.clear()
            order = list(range(V))
            rng.shuffle(order)
            for i in range(1, V):
                add(order[i], order[rng.randrange(i)])
            if fam != "tree":
                for _ in range(rng.randint(1, 2)):
                    add(rng.randrange(V), rng.randrange(V))
            E.discard((0, G))
            if fam == "hubflight":
                E.add((0, G))
            U = undirected_graph(n, {e: 1 for e in E}, [0] * n)
            if U.dist[0][G] < INF and all(U.dist[0][v] < INF for v in range(V)):
                break
    elif fam == "grid":
        k = V // 2
        must(V == 2 * k and k >= 2, "grid needs an even number of locations")
        cells = [(i, j) for i in range(2) for j in range(k)]
        inner = [x for x in cells if x not in ((0, 0), (1, k - 1))]
        num = {(0, 0): 0, (1, k - 1): G}
        for idx, x in enumerate(inner):
            num[x] = idx + 1
        for (i, j) in cells:
            if j + 1 < k:
                add(num[(i, j)], num[(i, j + 1)])
            if i == 0:
                add(num[(0, j)], num[(1, j)])
    elif fam == "directed":
        while True:
            order = list(range(V))
            rng.shuffle(order)
            arcs = {(order[i], order[(i + 1) % V]) for i in range(V)}
            for _ in range(rng.randint(1, 3)):
                a, b = rng.randrange(V), rng.randrange(V)
                if a != b:
                    arcs.add((a, b))
            dur = {e: rng.randint(1, K) for e in sorted(arcs)}
            c = [rng.randint(0, 9) if costs and (zero == 0 or rng.randrange(100) >= zero) else 0 for _ in range(n)]
            return Graph(n, dur, c, fam)
    else:
        raise ValueError(fam)
    edges = {e: rng.randint(1, K) for e in sorted(E)}
    c = [rng.randint(0, 9) if costs and (zero == 0 or rng.randrange(100) >= zero) else 0 for _ in range(n)]
    return undirected_graph(n, edges, c, fam)


# ---------------------------------------------------------------- plans and their simulation

def simulate(U, t, p, routes, journeys):
    """Check a plan against Definition 1.2 of the note on the flights of U; return (cost, makespan).

    routes[q] is the list of the legs (a, b, departure, arrival) of plane q; journeys[k] is the list of
    the legs (q, index) that carry passenger k, in the order in which it rides them."""
    must(len(routes) == p and len(journeys) == t, "numbers of planes and passengers")
    cost = makespan = 0
    for legs in routes:
        must(legs, "a plane without leg")
        here, clock = 0, 0
        for (a, b, ta, tb) in legs:
            must(a == here and ta >= clock, "route not contiguous")
            must((a, b) in U.dur and tb == ta + U.dur[(a, b)], "not a flight")
            here, clock = b, tb
            cost += U.fcost(a, b)
        must(here == U.G, "a plane does not end in C_G")
        makespan = max(makespan, clock)
    seen = set()
    for J in journeys:
        must(J, "a passenger without leg")
        here, clock = 0, 0
        for (q, j) in J:
            must((q, j) not in seen, "two passengers on one leg")
            seen.add((q, j))
            a, b, ta, tb = routes[q][j]
            must(a == here and ta >= clock, "journey not contiguous")
            here, clock = b, tb
        must(here == U.G, "a passenger does not end in C_G")
    return cost, makespan


def landings_of(U, routes):
    cnt = [0] * (U.n + 2)
    for legs in routes:
        for (a, b, ta, tb) in legs:
            cnt[b] += 1
    return cnt[1:U.n + 1]


# ---------------------------------------------------------------- the flow model

class Unfinished(RuntimeError):
    pass


def flow_solve(U, t, p, M, limit=120, weights=None, minimise_planes=False, minimise_makespan=False):
    """Least cost of a plan with t passengers, p planes and makespan <= M: (cost, routes, journeys), or None.

    With `weights` (a function of a flight arc), the plane arcs are weighted by it instead (to draw plans
    that are far from optimal). With minimise_planes, p is ignored and the least number of planes is
    found: (p, routes, journeys). With minimise_makespan, the latest arrival of a plane in C_G is
    minimised instead of the cost: (makespan, routes, journeys)."""
    from ortools.sat.python import cp_model
    G, V = U.G, U.n + 2
    if U.dist[0][G] > M:
        return None
    ok = lambda a, tau: U.dist[0][a] <= tau and tau + U.dist[a][G] <= M
    arcs = []
    for tau in range(M):
        for a in range(V):
            if ok(a, tau) and ok(a, tau + 1):
                arcs.append((a, tau, a, tau + 1, False))
    for (a, b), d in sorted(U.dur.items()):
        for tau in range(M - d + 1):
            if ok(a, tau) and ok(b, tau + d):
                arcs.append((a, tau, b, tau + d, True))
    out, inn = {}, {}
    for k, (a, ta, b, tb, fl) in enumerate(arcs):
        out.setdefault((a, ta), []).append(k)
        inn.setdefault((b, tb), []).append(k)
    nodes = set(out) | set(inn) | {(0, 0), (G, M)}
    m = cp_model.CpModel()
    pmax = t if minimise_planes else p
    y = [m.NewIntVar(0, pmax, f"y{k}") for k in range(len(arcs))]
    z = [m.NewIntVar(0, t, f"z{k}") for k in range(len(arcs))]
    pv = m.NewIntVar(1, pmax, "p") if minimise_planes else p
    for var, units in ((y, pv), (z, t)):
        for node in nodes:
            net = sum(var[k] for k in out.get(node, [])) - sum(var[k] for k in inn.get(node, []))
            if node == (0, 0):
                m.Add(net == units)
            elif node == (G, M):
                m.Add(net == -units)
            else:
                m.Add(net == 0)
    for k, arc in enumerate(arcs):
        if arc[4]:
            m.Add(z[k] <= y[k])
    if minimise_planes:
        m.Minimize(pv)
    elif minimise_makespan:
        last = m.NewIntVar(U.dist[0][G], M, "last")
        late = {}
        for k, (a, ta, b, tb, fl) in enumerate(arcs):
            if fl and b == G:
                if tb not in late:
                    late[tb] = m.NewBoolVar(f"late{tb}")
                    m.Add(last >= tb * late[tb])
                m.Add(y[k] <= p * late[tb])
        m.Minimize(last)
    elif weights is not None:
        m.Minimize(sum(weights(arc) * y[k] for k, arc in enumerate(arcs) if arc[4]))
    else:
        m.Minimize(sum(U.fcost(arc[0], arc[2]) * y[k] for k, arc in enumerate(arcs) if arc[4]))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = limit
    solver.parameters.num_workers = 1
    st = solver.Solve(m)
    if st == cp_model.INFEASIBLE:
        return None
    if st != cp_model.OPTIMAL:
        raise Unfinished(f"CP-SAT status {solver.StatusName(st)}")
    yv = [solver.Value(v) for v in y]
    zv = [solver.Value(v) for v in z]
    pp = solver.Value(pv) if minimise_planes else p
    routes, journeys = decompose(U, arcs, out, yv, zv, pp, t, M)
    cost, mk = simulate(U, t, pp, routes, journeys)
    must(mk <= M, "makespan of the decomposed plan")
    if minimise_planes:
        return pp, routes, journeys
    if minimise_makespan:
        must(mk == solver.Value(last), "least makespan of the decomposed plan")
        return mk, routes, journeys
    if weights is None:
        must(cost == sum(U.fcost(arc[0], arc[2]) * yv[k] for k, arc in enumerate(arcs) if arc[4]), "cost")
    return cost, routes, journeys


def decompose(U, arcs, out, y, z, p, t, M):
    """Routes and journeys of a pair of flows (every arc goes forward in time)."""
    G = U.G
    rem, routes, flying = list(y), [], {}
    for q in range(p):
        node, legs = (0, 0), []
        while node != (G, M):
            k = next(k for k in out[node] if rem[k] > 0)
            rem[k] -= 1
            a, ta, b, tb, fl = arcs[k]
            if fl:
                flying.setdefault(k, []).append((q, len(legs)))
                legs.append((a, b, ta, tb))
            node = (b, tb)
        routes.append(legs)
    remz, journeys = list(z), []
    for _ in range(t):
        node, J = (0, 0), []
        while node != (G, M):
            k = next(k for k in out[node] if remz[k] > 0)
            remz[k] -= 1
            a, ta, b, tb, fl = arcs[k]
            if fl:
                J.append(flying[k].pop())
            node = (b, tb)
        journeys.append(J)
    return routes, journeys


def least_makespan(U, t, p, limit=300):
    """The least makespan of a plan and a plan that has it, or None if there is no plan."""
    G = U.G
    if U.dist[0][G] == INF or (t > p and U.dist[G][0] == INF):
        return None
    M = U.dist[0][G]
    cap = U.dist[0][G] + (t - 1) * (U.dist[0][G] + U.dist[G][0]) if t > 1 else M
    while M <= cap:
        got = flow_solve(U, t, p, M, limit)
        if got is not None:
            return M, got
        M += 1
    raise Failure("no plan below the one-plane bound")


def flow_min(U, t, p, limit=60):
    """The least makespan of a plan and a plan of least cost that has it; None without plan.

    One solve minimises the makespan on a horizon at which a plan exists: D + (t - p)(D + D'), D and D' the
    distances between the hubs (p - 1 planes cross once, one plane crosses t - p + 1 times and comes back
    t - p times), or a smaller level at which a short search finds a thread configuration, which is a plan
    (Theorem 4.2(a), and the plan is simulated). The horizon only bounds the model: the least makespan is
    the solver's."""
    D, Dback = U.dist[0][U.G], U.dist[U.G][0]
    if D == INF or (t > p and Dback == INF):
        return None
    H = D + (t - p) * (D + Dback) if t > p else D

    def found(M):
        try:
            cfg = search(U, p, t - p, M, INF, 3000)
        except Budget:
            return False
        if cfg is not None:
            check_config(U, cfg, p, t - p, want=(INF, M))
        return cfg is not None
    lo = hi = D
    while hi < H and not found(hi):
        lo, hi = hi + 1, min(2 * hi, H)
    while lo < hi:
        mid = (lo + hi) // 2
        if found(mid):
            hi = mid
        else:
            lo = mid + 1
    M, routes, journeys = flow_solve(U, t, p, hi, limit, minimise_makespan=True)
    return M, flow_solve(U, t, p, M, limit)


def flow_levels(U, t, p, span, limit=300, start=None):
    """M* and the list of (M, least cost, plan) for M* <= M <= M* + span, at the levels where the cost drops.
    With start = (M*, plan at M* of least cost), the scan for M* is skipped."""
    got = start if start is not None else least_makespan(U, t, p, limit)
    if got is None:
        return None
    M0, first = got
    pts = [(M0, first[0], first)]
    for M in range(M0 + 1, M0 + span + 1):
        if pts[-1][1] == 0:
            break
        res = flow_solve(U, t, p, M, limit)
        if res[0] < pts[-1][1]:
            pts.append((M, res[0], res))
    return M0, pts


# ---------------------------------------------------------------- thread configurations on a graph

class Config:
    """routes[k]: a simple path C_G -> C_I of U, as a tuple of locations; its flight (k, i), 1 <= i < len, goes
    from routes[k][i - 1] to routes[k][i]. blocks[q]: the flights of plane q, in order. ways[q][j]: the path of
    plane q to the origin of its (j + 1)-th flight (to C_G after its last one)."""

    def __init__(self, routes, blocks, ways):
        self.routes = [tuple(R) for R in routes]
        self.blocks = [list(B) for B in blocks]
        self.ways = [[tuple(W) for W in Ws] for Ws in ways]

    def orig(self, f):
        return self.routes[f[0]][f[1] - 1]

    def dest(self, f):
        return self.routes[f[0]][f[1]]

    def flights(self):
        return [(k, i) for k, R in enumerate(self.routes) for i in range(1, len(R))]

    def ends(self, q, j):
        """The two ends of the way j of plane q."""
        B = self.blocks[q]
        a = 0 if j == 0 else self.dest(B[j - 1])
        b = self.orig(B[j]) if j < len(B) else None
        return a, b

    def show(self):
        return (f"routes {[list(R) for R in self.routes]} blocks {self.blocks} "
                f"ways {[[list(W) for W in Ws] for Ws in self.ways]}")


def valid(U, cfg, p, r):
    """Definition 4.1: the routes and the ways are simple paths of U, every flight is in one block, once."""
    G = U.G
    must(len(cfg.routes) == r and len(cfg.blocks) == p and len(cfg.ways) == p, "sizes")
    for R in cfg.routes:
        must(R[0] == G and R[-1] == 0 and len(set(R)) == len(R), "route not a simple path from C_G to C_I", R)
        must(all((R[i], R[i + 1]) in U.dur for i in range(len(R) - 1)), "route not in U", R)
    must(sorted(f for B in cfg.blocks for f in B) == sorted(cfg.flights()), "blocks do not deal the flights")
    for q in range(p):
        must(len(cfg.ways[q]) == len(cfg.blocks[q]) + 1, "number of ways")
        for j, W in enumerate(cfg.ways[q]):
            a, b = cfg.ends(q, j)
            must(W[0] == a and W[-1] == (G if b is None else b), "ends of a way", q, j, W)
            must(len(set(W)) == len(W) and all((W[i], W[i + 1]) in U.dur for i in range(len(W) - 1)),
                 "way not a simple path of U", W)


def earliest(cfg, length, h):
    """The earliest timetable: (departures, latest arrival), or None if there is none.

    length(f) is the duration of the flight f, h[q][j] that of the way j of plane q. Only the flights that
    are in a block count (the search calls this with some flights not yet dealt)."""
    dep = {}
    present = {f for B in cfg.blocks for f in B}
    edges = []
    for q, B in enumerate(cfg.blocks):
        for j, f in enumerate(B):
            if j == 0:
                dep[f] = h[q][0]
            else:
                g = B[j - 1]
                edges.append((g, f, length(g) + h[q][j]))
    for (k, i) in present:
        if (k, i + 1) in present:
            edges.append(((k, i + 1), (k, i), -length((k, i))))
    for f in present:
        dep.setdefault(f, -INF)
    for _ in range(len(present) + 1):
        changed = False
        for (g, f, w) in edges:
            if dep[g] + w > dep[f]:
                dep[f] = dep[g] + w
                changed = True
        if not changed:
            break
    else:
        return None
    arr = 0
    for q, B in enumerate(cfg.blocks):
        arr = max(arr, dep[B[-1]] + length(B[-1]) + h[q][len(B)] if B else h[q][0])
    return dep, arr


def evaluate(U, cfg):
    """(cost, makespan, departures) of a valid configuration; makespan None if it has no timetable."""
    length = lambda f: U.dur[(cfg.orig(f), cfg.dest(f))]
    h = [[U.plen(W) for W in Ws] for Ws in cfg.ways]
    cost = sum(U.pcost(R) for R in cfg.routes) + sum(U.pcost(W) for Ws in cfg.ways for W in Ws)
    got = earliest(cfg, length, h)
    if got is None:
        return cost, None, None
    dep, arr = got
    for (k, i) in cfg.flights():          # the definition, not the longest path
        if i + 1 < len(cfg.routes[k]):
            must(dep[(k, i + 1)] <= dep[(k, i)] + length((k, i)), "thread inequality")
    return cost, arr, dep


def is_timetable(U, cfg, dep):
    """The inequalities of Definition 4.1 for the departures dep; returns the latest arrival."""
    length = lambda f: U.dur[(cfg.orig(f), cfg.dest(f))]
    arr = 0
    for q, B in enumerate(cfg.blocks):
        clock = 0
        for j, f in enumerate(B):
            must(clock + U.plen(cfg.ways[q][j]) <= dep[f], "block inequality", q, j)
            clock = dep[f] + length(f)
        arr = max(arr, clock + U.plen(cfg.ways[q][len(B)]))
    for (k, i) in cfg.flights():
        if i + 1 < len(cfg.routes[k]):
            must(dep[(k, i + 1)] <= dep[(k, i)] + length((k, i)), "route inequality", k, i)
    return arr


def plan_of(U, cfg, dep):
    """The plan of Theorem 4.2(a): routes and journeys of the configuration with the timetable dep."""
    p, r = len(cfg.blocks), len(cfg.routes)
    routes, wayleg, after = [], {}, {}
    for q, B in enumerate(cfg.blocks):
        legs, clock = [], 0
        for j in range(len(B) + 1):
            W = cfg.ways[q][j]
            idx = []
            for i in range(len(W) - 1):
                d = U.dur[(W[i], W[i + 1])]
                idx.append(len(legs))
                legs.append((W[i], W[i + 1], clock, clock + d))
                clock += d
            wayleg[(q, j)] = idx
            if j < len(B):
                f = B[j]
                must(dep[f] >= clock, "the timetable is too early for the plane")
                d = U.dur[(cfg.orig(f), cfg.dest(f))]
                legs.append((cfg.orig(f), cfg.dest(f), dep[f], dep[f] + d))
                clock = dep[f] + d
                after[f] = (q, j + 1)
        routes.append(legs)
    starts = [(q, 0) for q in range(p)] + [after[(k, len(cfg.routes[k]) - 1)] for k in range(r)]
    journeys = []
    for w in starts:
        J = []
        while True:
            q, j = w
            J += [(q, i) for i in wayleg[w]]
            if j == len(cfg.blocks[q]):
                break
            k, i = cfg.blocks[q][j]
            if i == 1:
                break
            w = after[(k, i - 1)]
        journeys.append(J)
    return routes, journeys


def check_config(U, cfg, p, r, want=None):
    """Validity, the timetable, the plan and its simulation; returns (cost, makespan)."""
    valid(U, cfg, p, r)
    cost, mk, dep = evaluate(U, cfg)
    must(mk is not None, "no timetable")
    routes, journeys = plan_of(U, cfg, dep)
    got = simulate(U, p + r, p, routes, journeys)
    must(got == (cost, mk), "the plan of the configuration", got, (cost, mk))
    if want is not None:
        must(cost <= want[0] and mk <= want[1], "configuration", (cost, mk), "wanted", want)
    return cost, mk


# ---------------------------------------------------------------- the search

class Budget(RuntimeError):
    pass


def deals(U, routes, p, prune, counter, budget):
    """Every dealing of the flights of the routes into at most p ordered blocks (planes are not named: a
    new block is always the next one), as lists of p blocks; prune(blocks) cuts a partial dealing."""
    flights = [(k, i) for k, R in enumerate(routes) for i in range(len(R) - 1, 0, -1)]
    blocks = [[] for _ in range(p)]

    def go(idx):
        counter[0] += 1
        if counter[0] > budget:
            raise Budget()
        if idx == len(flights):
            yield [list(B) for B in blocks]
            return
        f = flights[idx]
        used = sum(1 for B in blocks if B)
        for q in range(min(used + 1, p)):
            for pos in range(len(blocks[q]) + 1):
                blocks[q].insert(pos, f)
                if not prune(blocks):
                    yield from go(idx + 1)
                blocks[q].pop(pos)
    yield from go(0)


def search(U, p, r, M, C, budget=300000, counter=None):
    """A valid configuration with p planes and r routes, of cost <= C, with a timetable of latest arrival
    <= M; None if there is none. Raises Budget after `budget` nodes."""
    G = U.G
    counter = counter if counter is not None else [0]
    cand = [R for R in U.paths(G, 0) if U.pcost(R) <= C and
            all(U.dist[0][R[i]] + U.dur[(R[i], R[i + 1])] + U.dist[R[i + 1]][G] <= M for i in range(len(R) - 1))]
    for combo in itertools.combinations_with_replacement(range(len(cand)), r):
        routes = [cand[i] for i in combo]
        if sum(U.pcost(R) for R in routes) > C:
            continue
        shell = Config(routes, [[] for _ in range(p)], [[] for _ in range(p)])
        length = lambda f: U.dur[(shell.orig(f), shell.dest(f))]

        def tables(blocks, table):
            shell.blocks = blocks
            return [[table[a][G if b is None else b] for a, b in (shell.ends(q, j) for j in range(len(B) + 1))]
                    for q, B in enumerate(blocks)]

        def prune(blocks):
            # time: every way a shortest route, the threads on the dealt flights only; cost: the landings of
            # the dealt flights and the cheapest ways. Both only grow when a flight is inserted (section 5).
            got = earliest(shell, length, tables(blocks, U.dist))
            if got is None or got[1] > M:
                return True
            k = sum(U.fcost(shell.orig(f), shell.dest(f)) for B in blocks for f in B)
            return k + sum(sum(row) for row in tables(blocks, U.mincost)) > C

        for blocks in deals(U, routes, p, prune, counter, budget):
            cfg = choose_ways(U, Config(routes, blocks, [[] for _ in range(p)]), M, C)
            if cfg is not None:
                return cfg
    return None


def choose_ways(U, cfg, M, C):
    """Ways for a dealt configuration, of total cost <= C with a timetable <= M, or None: a depth-first
    search over the (duration, cost)-minimal simple paths of every way."""
    G = U.G
    slots = [(q, j) for q, B in enumerate(cfg.blocks) for j in range(len(B) + 1)]
    opts = []
    for (q, j) in slots:
        a, b = cfg.ends(q, j)
        opts.append(U.pareto(a, G if b is None else b))
    if any(not o for o in opts):
        return None
    base = sum(U.pcost(R) for R in cfg.routes)
    length = lambda f: U.dur[(cfg.orig(f), cfg.dest(f))]
    pick = [0] * len(slots)                       # option 0 is the fastest, the last one the cheapest
    cheapest = [o[-1][1] for o in opts]

    def timing():
        h = [[None] * (len(B) + 1) for B in cfg.blocks]
        for s, (q, j) in enumerate(slots):
            h[q][j] = opts[s][pick[s]][0]
        got = earliest(cfg, length, h)
        return got is not None and got[1] <= M

    def go(s, spent):
        if spent + sum(cheapest[s:]) > C:
            return False
        if s == len(slots):
            return True
        for o in range(len(opts[s])):
            pick[s] = o
            if timing() and go(s + 1, spent + opts[s][o][1]):
                return True
        pick[s] = 0
        return False

    if not timing() or not go(0, base):
        return None
    ways = [[None] * (len(B) + 1) for B in cfg.blocks]
    for s, (q, j) in enumerate(slots):
        ways[q][j] = opts[s][pick[s]][2]
    return Config(cfg.routes, cfg.blocks, ways)


def brute(U, p, r, limit=10 ** 7):
    """Every valid configuration (every list of routes, every dealing, every simple path for every way):
    the set of the points (cost, makespan) of those with a timetable, and their number."""
    G = U.G
    pts, count, counter = set(), 0, [0]
    cand = U.paths(G, 0)
    for combo in itertools.combinations_with_replacement(range(len(cand)), r):
        routes = [cand[i] for i in combo]
        for blocks in deals(U, routes, p, lambda b: False, counter, limit):
            shell = Config(routes, blocks, [[] for _ in range(p)])
            slots = [(q, j) for q, B in enumerate(blocks) for j in range(len(B) + 1)]
            opts = []
            for (q, j) in slots:
                a, b = shell.ends(q, j)
                opts.append(U.paths(a, G if b is None else b))
            for choice in itertools.product(*opts):
                ways = [[None] * (len(B) + 1) for B in blocks]
                for s, (q, j) in enumerate(slots):
                    ways[q][j] = choice[s]
                cost, mk, dep = evaluate(U, Config(routes, blocks, ways))
                if mk is not None:
                    count += 1
                    pts.add((cost, mk))
    return pts, count


def minimal(pts):
    return sorted(x for x in pts if not any(y != x and y[0] <= x[0] and y[1] <= x[1] for y in pts))


# ---------------------------------------------------------------- the reduction of Theorem 4.2(b)

class System:
    """A thread system on legs (the Lean development's `ThreadSys`): the legs [src, dst, dep, arr], the next
    leg of the plane, the first leg of every plane, the threads as lists of stops."""

    def __init__(self, U, M, routes):
        self.U, self.M = U, M
        self.leg, self.succ, self.starts = {}, {}, []
        for q, R in enumerate(routes):
            for j, (a, b, ta, tb) in enumerate(R):
                self.leg[(q, j)] = [a, b, ta, tb]
                if j + 1 < len(R):
                    self.succ[(q, j)] = (q, j + 1)
            self.starts.append((q, 0))
        self.threads = []
        self.first = landings_of(U, routes)
        self.moves = {"shortcut": 0, "loop": 0, "contracted": 0, "delay": 0}

    def step(self, x, y):
        o = self.succ.get(x)
        if o is None:
            return False
        return y == o or (self.leg[y][1] == self.leg[o][0] and self.leg[y][3] <= self.leg[o][2])

    def tracks(self):
        out = []
        for s in self.starts:
            T = [s]
            while T[-1] in self.succ:
                T.append(self.succ[T[-1]])
            out.append(T)
        return out

    def check(self):
        """`ThreadSys.OK`: every condition that the moves keep."""
        U, G = self.U, self.U.G
        pred = {}
        for x, o in self.succ.items():
            must(x in self.leg and o in self.leg and o not in pred, "succ is not a partial injection")
            pred[o] = x
            must(self.leg[x][1] == self.leg[o][0] and self.leg[x][3] <= self.leg[o][2], "not linked", x, o)
        for i, (a, b, ta, tb) in self.leg.items():
            must((a, b) in U.dur and tb == ta + U.dur[(a, b)] and tb <= self.M, "leg", i)
            if i not in self.succ:
                must(b == G, "a last leg does not arrive in C_G")
            if i not in pred:
                must(i in self.starts and a == 0, "a first leg")
        must(len(set(self.starts)) == len(self.starts) and all(s not in pred for s in self.starts), "starts")
        must(sum(len(T) for T in self.tracks()) == len(self.leg), "a leg on no plane")
        allstops = [x for T in self.threads for x in T]
        must(len(set(allstops)) == len(allstops), "a stop twice")
        for T in self.threads:
            must(all(x in self.succ for x in T), "not a stop")
            must(all(self.step(T[i], T[i + 1]) for i in range(len(T) - 1)), "not a step")
            must(self.leg[T[0]][1] == G and self.leg[self.succ[T[-1]]][0] == 0, "ends of a thread")
        now = [0] * (U.n + 2)
        for (a, b, ta, tb) in self.leg.values():
            now[b] += 1
        must(all(now[v + 1] <= self.first[v] for v in range(U.n)), "a new landing")


def threads_of_plan(S, journeys, r):
    """The threads of a plan (Lemma T1 of the Lean design): chains of the passengers, the partial injection
    psi on the legs, its tracks from the last legs of the chains."""
    G = S.U.G
    inchain, chains = {}, []
    for J in journeys:
        s = max(i for i, x in enumerate(J) if S.leg[x][0] == 0)
        e = min(i for i, x in enumerate(J) if i >= s and S.leg[x][1] == G)
        ch = J[s:e + 1]
        chains.append(ch)
        for pos, x in enumerate(ch):
            must(x not in inchain, "two chains on one leg")
            inchain[x] = (len(chains) - 1, pos)

    def psi(x):
        o = S.succ.get(x)
        if o is None:
            return None
        if o not in inchain:
            return o
        k, pos = inchain[o]
        return chains[k][pos - 1] if pos > 0 else None

    found = []
    for ch in chains:
        T = [ch[-1]]
        while psi(T[-1]) is not None:
            T.append(psi(T[-1]))
        if T[-1] in S.succ:              # psi is undefined because the next leg starts a chain, in C_I
            found.append(T)
    must(len(found) >= r, "fewer than r threads", len(found), r)
    S.threads = found[:r]


def one_move(S):
    """Apply one of the three moves if one applies."""
    L, succ = S.leg, S.succ
    for T in S.threads:
        for i in range(len(T)):                                # (i) shortcut back
            o = succ[T[i]]
            for j in range(len(T) - 1, i + 1, -1):
                if L[T[j]][1] == L[o][0] and L[T[j]][3] <= L[o][2]:
                    del T[i + 1:j]
                    S.moves["shortcut"] += 1
                    return True
        for i in range(len(T)):                                # (ii) forward loop
            for j in range(i + 1, len(T)):
                x, y = T[i], T[j]
                if L[y][1] == L[x][1] and L[x][3] <= L[succ[y]][2]:
                    for _ in range(j - i):
                        y1 = T[i + 1]
                        o, o1 = succ[x], succ[y1]
                        if y1 == o:                            # a flight: the leg y1 goes
                            del L[y1]
                            del succ[y1]
                            succ[x] = o1
                        else:                                  # a wait back: the two planes exchange their ends
                            succ[x], succ[y1] = o1, o
                        del T[i + 1]
                        S.moves["contracted"] += 1
                    S.moves["loop"] += 1
                    return True
        for i in range(len(T) - 2):                            # (iii) delay
            b, c = T[i + 1], T[i + 2]
            if succ[T[i]] == b and succ[b] == c and L[b][3] < L[c][2]:
                shift = L[c][2] - L[b][3]
                L[b][2] += shift
                L[b][3] += shift
                S.moves["delay"] += 1
                return True
    return False


def loop_erase(walk):
    P = []
    for v in walk:
        if v in P:
            del P[P.index(v) + 1:]
        else:
            P.append(v)
    return tuple(P)


def reduce_plan(U, t, p, routes, journeys, M, stats=None):
    """Theorem 4.2(b) as an algorithm: the configuration of a plan, checked; returns (config, cost, makespan)."""
    r = t - p
    cost0, mk0 = simulate(U, t, p, routes, journeys)
    must(mk0 <= M, "makespan of the plan")
    S = System(U, M, routes)
    threads_of_plan(S, journeys, r)
    S.check()
    while one_move(S):
        S.check()
    L, succ, G = S.leg, S.succ, U.G
    flown, routes_c, dep = {}, [], {}
    for k, T in enumerate(S.threads):
        fl = [T[i + 1] for i in range(len(T) - 1) if succ[T[i]] == T[i + 1]]
        must(fl and L[fl[0]][0] == G and L[fl[-1]][1] == 0, "the flown legs do not go from C_G to C_I")
        R = [G] + [L[f][1] for f in fl]
        must(len(set(R)) == len(R), "a thread comes back to a location", R)      # the normal form
        for i, f in enumerate(fl):
            must(L[f][0] == R[i], "the flown legs are not a walk")
            if i + 1 < len(fl):
                must(L[fl[i + 1]][2] <= L[f][3], "the next flown leg leaves too late")
            flown[f] = (k, i + 1)
            dep[(k, i + 1)] = L[f][2]
        routes_c.append(tuple(R))
    blocks, ways = [], []
    for T in S.tracks():
        B, Ws, walk, clock = [], [], [0], 0
        for x in T:
            if x in flown:
                W = loop_erase(walk)
                must(clock + U.plen(W) <= L[x][2], "a way is longer than the plane's walk")
                B.append(flown[x])
                Ws.append(W)
                walk, clock = [L[x][1]], L[x][3]
            else:
                walk.append(L[x][1])
        W = loop_erase(walk)
        must(clock + U.plen(W) <= M, "the last way ends after M")
        Ws.append(W)
        blocks.append(B)
        ways.append(Ws)
    cfg = Config(routes_c, blocks, ways)
    valid(U, cfg, p, r)
    must(is_timetable(U, cfg, dep) <= M, "the departures of the legs are not a timetable that ends by M")
    cost, mk = check_config(U, cfg, p, r, want=(cost0, M))
    # the landings of the configuration are among the plan's
    cr, cj = plan_of(U, cfg, evaluate(U, cfg)[2])
    must(all(a <= b for a, b in zip(landings_of(U, cr), landings_of(U, routes))), "landings not among the plan's")
    # more: its flights, as pairs (origin, destination), are among the plan's legs (so any cost per flight works)
    have = {}
    for R in routes:
        for (a, b, ta, tb) in R:
            have[(a, b)] = have.get((a, b), 0) + 1
    for R in cr:
        for (a, b, ta, tb) in R:
            have[(a, b)] = have.get((a, b), 0) - 1
    must(all(v >= 0 for v in have.values()), "flights not among the plan's legs")
    if stats is not None:
        for key, v in S.moves.items():
            stats[key] = stats.get(key, 0) + v
        stats["plans"] = stats.get("plans", 0) + 1
        stats["legs_removed"] = stats.get("legs_removed", 0) + sum(len(R) for R in routes) - sum(len(R) for R in cr)
    return cfg, cost, mk


# ---------------------------------------------------------------- runs

def emit(out, rec):
    if out:
        with open(out, "a") as fh:
            fh.write(json.dumps(rec) + "\n")


def cases(fams, count, seed, nmin, nmax, costs, zero=0, K=3):
    for fam in fams.split(","):
        rng = random.Random(f"{fam}/{seed}")
        for idx in range(count):
            n = rng.randint(nmin, nmax)
            if fam == "grid":
                n = rng.choice([x for x in (2, 4, 6) if nmin <= x <= nmax] or [4])
            if fam == "cycle":
                n = max(n, 2)
            yield fam, idx, draw(fam, n, rng, K=K, costs=costs, zero=zero)


def tally(recs):
    """The figures of sections 5.2 and 5.3 from the records of the runs (one per case)."""
    import re
    least = [x for x in recs if "M" in x]
    if least:
        fams = {}
        for x in least:
            fams.setdefault(x["fam"], []).append(x)
        for fam, rows in fams.items():
            ns = sorted({int(re.match(r"n=(\d+)", x["graph"]).group(1)) for x in rows})
            print(f"  {fam}: {len({x['graph'] for x in rows})} graphs, {len(rows)} cases, cities {ns}, longest route "
                  f"{max(len(R) - 1 for x in rows for R in x['routes'])} flights, largest least makespan "
                  f"{max(x['M'] for x in rows)}")
        by_r, by_p = {}, {}
        for x in least:
            by_r[x["r"]] = by_r.get(x["r"], 0) + 1
            by_p[x["p"]] = by_p.get(x["p"], 0) + 1
        print(f"  {len(least)} cases; by r: {dict(sorted(by_r.items()))}; by p: {dict(sorted(by_p.items()))}; the "
              f"configuration of the reduction has two different routes at "
              f"{sum(len({tuple(R) for R in x['routes']}) > 1 for x in least)}")
    fronts = [x for x in recs if "front" in x]
    if fronts:
        print(f"  {len(fronts)} fronts, {sum(len(x['front']) for x in fronts)} points; "
              f"{sum(len(x['front']) > 1 for x in fronts)} with several points on the window, at most "
              f"{max(len(x['front']) for x in fronts)}")


def main_tally(files):
    recs = []
    for name in files:
        with open(name) as fh:
            recs += [json.loads(line) for line in fh if line.strip()]
    print(f"tally of {len(files)} files, {len(recs)} records")
    tally(recs)


def smallest(items):
    return min(items, key=lambda x: x["size"]) if items else None


def family_point(U, p, r, M, C, budget, tally):
    """The search at a point of the flow model: a configuration within (C, M), and none strictly cheaper at
    the level (that would be a plan below the least cost). Counts the searches cut by the budget."""
    try:
        cfg = search(U, p, r, M, C, budget)
        must(cfg is not None, "MISS: no configuration within", (C, M))
        check_config(U, cfg, p, r, want=(C, M))
        tally["found"] += 1
    except Budget:
        tally["cut"] += 1
    if C > 0:
        try:
            must(search(U, p, r, M, C - 1, budget) is None, "a configuration cheaper than every plan")
            tally["none_below"] += 1
        except Budget:
            tally["cut_below"] += 1


def pairs_pr(rmax, pmax, n, pmin=1):
    """The (r, p) of a run. One plane is run on at most four cities and with at most two more passengers: the
    solver is slow to prove its least makespan."""
    return [(r, p) for r in range(1, rmax + 1) for p in range(pmin, pmax + 1) if p > 1 or (r <= 2 and n <= 4)]


def main_least(fams, count, seed, nmin=3, nmax=6, rmax=3, pmax=3, pmin=1, budget=20000, out=None):
    tot = {"cases": 0, "reduced": 0, "found": 0, "cut": 0, "none_below": 0, "cut_below": 0, "closure": 0,
           "closure_unfinished": 0, "noplan": 0, "unfinished": 0}
    stats, misses, recs, t0 = {}, [], [], time.time()
    for fam, idx, U in cases(fams, count, seed, nmin, nmax, False):
        clos = closure(U) if not U.hub_flight() else None
        for (r, p) in pairs_pr(rmax, pmax, U.n, pmin):
            t = p + r
            rec = {"fam": fam, "idx": idx, "graph": U.describe(), "p": p, "r": r}
            try:
                got = flow_min(U, t, p)
                if got is None:
                    tot["noplan"] += 1
                    continue
                M, (cost, routes, journeys) = got
                tot["cases"] += 1
                rec["M"] = M
                cfg, c2, m2 = reduce_plan(U, t, p, routes, journeys, M, stats)
                must(m2 == M, "a configuration faster than every plan")
                tot["reduced"] += 1
                rec["routes"] = [list(R) for R in cfg.routes]
                try:
                    cfg = search(U, p, r, M, 0, budget)
                    must(cfg is not None, "MISS: the search finds no configuration at the least makespan")
                    check_config(U, cfg, p, r, want=(0, M))
                    tot["found"] += 1
                except Budget:
                    tot["cut"] += 1
                try:
                    must(search(U, p, r, M - 1, 0, budget) is None, "a configuration below the least makespan")
                    tot["none_below"] += 1
                except Budget:
                    tot["cut_below"] += 1
                if clos is not None:
                    # the closure has the same least makespan (one solve on the horizon M, 20 s)
                    try:
                        gc = flow_solve(clos, t, p, M, 20, minimise_makespan=True)
                        must(gc is not None and gc[0] == M, "closure: least makespan", gc and gc[0], "against", M)
                        tot["closure"] += 1
                    except Unfinished:
                        tot["closure_unfinished"] += 1
                recs.append(rec)
                emit(out, rec)
            except Unfinished:
                tot["unfinished"] += 1
            except Failure as e:
                misses.append({"what": str(e), "size": U.size(), **rec})
    print(f"least {fams} count={count} seed={seed} n={nmin}..{nmax} r<={rmax} p={pmin}..{pmax}: {tot}")
    tally(recs)
    print(f"  reduction: {stats}")
    print(f"  misses: {len(misses)}" + (f"; smallest: {smallest(misses)}" if misses else ""),
          f"({time.time() - t0:.0f} s)")
    return misses


def main_fronts(fams, count, seed, nmin=3, nmax=5, rmax=3, pmax=3, span=6, pmin=1, zero=0, budget=20000, out=None):
    tot = {"cases": 0, "points": 0, "reduced": 0, "found": 0, "cut": 0, "none_below": 0, "cut_below": 0,
           "noplan": 0, "unfinished": 0, "closure_cases": 0, "closure_unfinished": 0, "closure_strict": 0,
           "condition": 0,
           "condition_equal": 0, "equal_without_condition": 0}
    stats, misses, strict, recs, t0 = {}, [], [], [], time.time()
    for fam, idx, U in cases(fams, count, seed, nmin, nmax, True, zero):
        clos = closure(U) if not U.hub_flight() else None
        cond = closure_condition(U) if clos is not None else None
        for (r, p) in pairs_pr(rmax, pmax, U.n, pmin):
            if True:
                t = p + r
                try:
                    start = flow_min(U, t, p)
                    if start is None:
                        tot["noplan"] += 1
                        continue
                    M0, pts = flow_levels(U, t, p, span, start=start)
                    tot["cases"] += 1
                    rec = {"fam": fam, "idx": idx, "graph": U.describe(), "p": p, "r": r,
                           "front": [(M, c) for M, c, _ in pts]}
                    for (M, cost, (c1, routes, journeys)) in pts:
                        tot["points"] += 1
                        try:
                            reduce_plan(U, t, p, routes, journeys, M, stats)
                            tot["reduced"] += 1
                            family_point(U, p, r, M, cost, budget, tot)
                        except Failure as e:
                            misses.append({"what": str(e), "size": U.size(), "level": M, "cost": cost, **rec})
                    if clos is not None:
                        # the closure on the same levels (20 s a solve): never above, equal under the condition
                        top = pts[-1][0] if pts[-1][1] == 0 else M0 + span
                        fu = {M: c for M, c, _ in pts}
                        same, cur = True, None
                        try:
                            for M in range(M0, top + 1):
                                cur = fu.get(M, cur)
                                res = flow_solve(clos, t, p, M, 20)
                                must(res is not None and res[0] <= cur, "closure above U", M, res and res[0], cur)
                                same = same and res[0] == cur
                            tot["closure_cases"] += 1
                            tot["condition"] += cond
                            if not same:
                                tot["closure_strict"] += 1
                                strict.append({"size": U.size(), **rec})
                            must(same or not cond, "closure: the condition holds and the fronts differ")
                            tot["condition_equal"] += bool(cond and same)
                            tot["equal_without_condition"] += bool(same and not cond)
                        except Unfinished:
                            tot["closure_unfinished"] += 1
                    recs.append(rec)
                    emit(out, rec)
                except Unfinished:
                    tot["unfinished"] += 1
                except Failure as e:
                    misses.append({"what": str(e), "size": U.size(), "graph": U.describe(), "p": p, "r": r})
    print(f"fronts {fams} count={count} seed={seed} n={nmin}..{nmax} r<={rmax} p={pmin}..{pmax} span={span} zero={zero}%: {tot}")
    tally(recs)
    print(f"  reduction: {stats}")
    if strict:
        print(f"  closure strictly below U; smallest: {smallest(strict)}")
    print(f"  misses: {len(misses)}" + (f"; smallest: {smallest(misses)}" if misses else ""),
          f"({time.time() - t0:.0f} s)")
    return misses


def main_drawn(fams, count, seed, nmin=3, nmax=6, rmax=3, pmax=3, pmin=1, out=None):
    tot = {"plans": 0, "reduced": 0, "noplan": 0, "unfinished": 0}
    stats, misses, t0 = {}, [], time.time()
    rng = random.Random(f"drawn/{seed}")
    for fam, idx, U in cases(fams, count, seed, nmin, nmax, True):
        for (r, p) in pairs_pr(rmax, pmax, U.n, pmin):
            if True:
                t = p + r
                try:
                    got = flow_min(U, t, p)
                    if got is None:
                        tot["noplan"] += 1
                        continue
                    M0 = got[0]
                    for slack in (0, 2, 5):
                        w = {}
                        weights = lambda arc: w.setdefault(arc, rng.randint(-3, 3))
                        res = flow_solve(U, t, p, M0 + slack, weights=weights)
                        _, routes, journeys = res
                        tot["plans"] += 1
                        try:
                            reduce_plan(U, t, p, routes, journeys, M0 + slack, stats)
                            tot["reduced"] += 1
                        except Failure as e:
                            misses.append({"what": str(e), "size": U.size(), "graph": U.describe(), "p": p, "r": r,
                                           "routes": routes, "journeys": journeys})
                except Unfinished:
                    tot["unfinished"] += 1
    print(f"drawn {fams} count={count} seed={seed} n={nmin}..{nmax} r<={rmax} p={pmin}..{pmax}: {tot}")
    print(f"  reduction: {stats}")
    print(f"  misses: {len(misses)}" + (f"; smallest: {smallest(misses)}" if misses else ""),
          f"({time.time() - t0:.0f} s)")
    return misses


def main_scale(fams, count, seed, nmin=3, nmax=5, tmax=12, out=None):
    """At every level M from dist(C_I, C_G) to three times it, and t = 2, 4, ..., tmax: the least number of
    planes p(t, M) of a plan, and the reduction of that plan (r = t - p). p(t, M) / t decreases to the least
    number of planes per passenger of the fractional model (section 15 of the general paper)."""
    tot = {"levels": 0, "plans": 0, "reduced": 0, "r>=2": 0, "r>=5": 0, "unfinished": 0, "rmax": 0}
    stats, misses, t0 = {}, [], time.time()
    for fam, idx, U in cases(fams, count, seed, nmin, nmax, False):
        base = U.dist[0][U.G]
        if base == INF or U.dist[U.G][0] == INF:
            continue
        for M in range(base, 3 * base + 1):
            tot["levels"] += 1
            for t in range(2, tmax + 1, 2):
                try:
                    got = flow_solve(U, t, None, M, minimise_planes=True)
                except Unfinished:
                    tot["unfinished"] += 1
                    continue
                must(got is not None, "no plan with t planes at a level above the distance")
                p, routes, journeys = got
                if p == t:
                    continue
                tot["plans"] += 1
                tot["r>=2"] += t - p >= 2
                tot["r>=5"] += t - p >= 5
                tot["rmax"] = max(tot["rmax"], t - p)
                try:
                    reduce_plan(U, t, p, routes, journeys, M, stats)
                    tot["reduced"] += 1
                except Failure as e:
                    misses.append({"what": str(e), "size": U.size(), "graph": U.describe(), "p": p, "t": t, "M": M})
                emit(out, {"fam": fam, "idx": idx, "M": M, "t": t, "p": p})
    print(f"scale {fams} count={count} seed={seed} n={nmin}..{nmax} t<={tmax}: {tot}")
    print(f"  reduction: {stats}")
    print(f"  misses: {len(misses)}" + (f"; smallest: {smallest(misses)}" if misses else ""),
          f"({time.time() - t0:.0f} s)")
    return misses


def main_selftest(count=40, seed=1):
    rng = random.Random(seed)
    made = timetabled = 0
    # (a) random configurations with a timetable are plans with the configuration's cost and makespan
    while timetabled < count * 25:
        fam = rng.choice(FAMILIES)
        n = rng.choice((2, 4)) if fam == "grid" else rng.randint(2, 5)
        U = draw(fam, n, rng, costs=True)
        cand = U.paths(U.G, 0)
        if not cand:
            continue
        p, r = rng.randint(1, 3), rng.randint(0, 3)
        routes = [rng.choice(cand) for _ in range(r)]
        blocks = [[] for _ in range(p)]
        for f in [(k, i) for k, R in enumerate(routes) for i in range(1, len(R))]:
            B = rng.choice(blocks)
            B.insert(rng.randint(0, len(B)), f)
        shell = Config(routes, blocks, [[] for _ in range(p)])
        ways, okay = [], True
        for q, B in enumerate(blocks):
            Ws = []
            for j in range(len(B) + 1):
                a, b = shell.ends(q, j)
                opts = U.paths(a, U.G if b is None else b)
                okay = okay and bool(opts)
                Ws.append(rng.choice(opts) if opts else None)
            ways.append(Ws)
        if not okay:
            continue
        cfg = Config(routes, blocks, ways)
        made += 1
        valid(U, cfg, p, r)
        if evaluate(U, cfg)[1] is not None:
            check_config(U, cfg, p, r)
            timetabled += 1
    print(f"selftest: {made} random configurations, {timetabled} with a timetable, each simulated as a plan "
          f"with its cost and its makespan")
    # (b) the search against the enumeration of every configuration
    queries = fronts = configs = 0
    for _ in range(count):
        fam = rng.choice(("path", "cycle", "sparse", "directed", "hubflight", "tree"))
        U = draw(fam, rng.randint(2, 3), rng, K=3, costs=True)
        p, r = rng.randint(1, 2), rng.randint(1, 2)
        if len(U.paths(U.G, 0)) > 4 or max((len(R) for R in U.paths(U.G, 0)), default=9) > 4:
            continue
        try:
            pts, cnt = brute(U, p, r, limit=200000)
        except Budget:
            continue
        configs += cnt
        front = minimal(pts)
        fronts += 1
        for (C, M) in front:
            for (C2, M2, want) in ((C, M, True), (C - 1, M, False), (C, M - 1, False)):
                if C2 < 0:
                    continue
                cfg = search(U, p, r, M2, C2, budget=10 ** 7)
                queries += 1
                must((cfg is not None) == want, "search against enumeration", U.describe(), p, r, (C2, M2))
                if cfg is not None:
                    check_config(U, cfg, p, r, want=(C2, M2))
    print(f"selftest: {fronts} fronts by enumeration of {configs} configurations with a timetable; the search "
          f"answers as the enumeration at {queries} queries")


# ---------------------------------------------------------------- section 6: flights with a cost, and f

def one_flight_clique(U, pick):
    """The clique on the locations of U with one flight per ordered pair (except the two hubs), standing for
    one simple path of U chosen by pick(pareto list), with the duration and the landing cost of that path as
    a cost of the flight."""
    dur, fc = {}, {}
    for a in range(U.n + 2):
        for b in range(U.n + 2):
            if a != b and {a, b} != {0, U.G} and U.pareto(a, b):
                d, k, P = pick(U.pareto(a, b))
                dur[(a, b)], fc[(a, b)] = d, k
    return Graph(U.n, dur, U.c, U.name + "/one-flight", flight_cost=fc)


def one_plane_levels(U, lo, hi):
    """F(M) for t = p = 1, lo <= M <= hi, without solver: the least cost of a walk from C_I to C_G that lasts
    at most M (the passenger stays on the plane)."""
    best = [[INF] * (U.n + 2) for _ in range(hi + 1)]       # best[tau][a]: least cost of being in a at tau
    best[0][0] = 0
    for tau in range(hi + 1):
        for a in range(U.n + 2):
            if best[tau][a] == INF:
                continue
            if tau < hi:
                best[tau + 1][a] = min(best[tau + 1][a], best[tau][a])
            for b in U.out[a]:
                d = U.dur[(a, b)]
                if tau + d <= hi:
                    best[tau + d][b] = min(best[tau + d][b], best[tau][a] + U.fcost(a, b))
    return {M: (None if best[M][U.G] == INF else best[M][U.G]) for M in range(lo, hi + 1)}


def one_flight_census(U, lo, hi):
    """Every clique with one flight per ordered pair of locations (the two hubs excepted), each flight having
    the duration and the cost of a simple path of U: how many satisfy the triangle inequality (A-Delta), how
    many have the F of U for t = p = 1 on the levels lo..hi, how many do both."""
    V = U.n + 2
    pairs = [(a, b) for a in range(V) for b in range(V) if a != b and {a, b} != {0, U.G} and U.paths(a, b)]
    opts = [sorted({(U.plen(P), U.pcost(P)) for P in U.paths(a, b)}) for (a, b) in pairs]
    want = one_plane_levels(U, lo, hi)
    total = metric = exact = both = 0
    for choice in itertools.product(*opts):
        dur = {e: x[0] for e, x in zip(pairs, choice)}
        K = Graph(U.n, dur, U.c, flight_cost={e: x[1] for e, x in zip(pairs, choice)})
        tri = all(dur[(a, b)] <= dur[(a, x)] + dur[(x, b)] for (a, b) in pairs for x in range(V)
                  if (a, x) in dur and (x, b) in dur)
        same = one_plane_levels(K, lo, hi) == want
        total += 1
        metric += tri
        exact += same
        both += tri and same
    return total, metric, exact, both


def level_costs(U, t, p, lo, hi):
    out = {}
    for M in range(lo, hi + 1):
        res = flow_solve(U, t, p, M)
        out[M] = None if res is None else res[0]
    return out


def flights_shortest(U):
    """Every flight of U is a shortest route."""
    return all(U.dist[a][b] == d for (a, b), d in U.dur.items())


def main_flights(fams, count, seed, nmin=3, nmax=4, K=5, out=None):
    """A clique with ONE flight per pair and a cost per flight, the fastest path or the cheapest path of U,
    against U on a window of levels (t = p = 1 without solver; t = 3, p = 2 and t = 4, p = 2 by the flow
    model, 30 s a solve). The cheapest one must have the F of U (Proposition 6.2), and the fastest one too
    when every flight of U is a shortest route (Proposition 6.4). Durations 1..K."""
    tot = {"cases": 0, "flights_shortest": 0, "fastest_equal": 0, "fastest_above": 0, "cheapest_equal": 0,
           "unfinished": 0}
    worst, t0 = [], time.time()
    for fam, idx, U in cases(fams, count, seed, nmin, nmax, True, K=K):
        if U.hub_flight():
            continue
        cliques = {"fastest": one_flight_clique(U, lambda L: L[0]), "cheapest": one_flight_clique(U, lambda L: L[-1])}
        for (t, p) in ((1, 1), (3, 2), (4, 2)):
            try:
                if t == 1:
                    M0 = U.dist[0][U.G]
                    levels = lambda V: one_plane_levels(V, M0, M0 + 8)
                else:
                    M0 = flow_min(U, t, p)[0]
                    levels = lambda V: {M: (flow_solve(V, t, p, M, 30) or [INF])[0] for M in range(M0, M0 + 5)}
                fu = levels(U)
                res = {name: levels(Kq) for name, Kq in cliques.items()}
            except Unfinished:
                tot["unfinished"] += 1
                continue
            tot["cases"] += 1
            # a flight of a clique is a path of U, so no clique is below U; the cheapest one is exact
            must(all(res[name][M] >= fu[M] for name in res for M in fu), "one-flight clique below U")
            must(res["cheapest"] == fu, "Proposition 6.2: the clique of the cheapest paths", U.describe(), t, p)
            tot["cheapest_equal"] += 1
            tot["fastest_equal"] += res["fastest"] == fu
            if flights_shortest(U):
                tot["flights_shortest"] += 1
                must(res["fastest"] == fu, "Proposition 6.4: the clique of the fastest paths", U.describe(), t, p)
            if res["fastest"] != fu:
                tot["fastest_above"] += 1
                worst.append({"size": U.size(), "graph": U.describe(), "t": t, "p": p})
    print(f"flights {fams} count={count} seed={seed} n={nmin}..{nmax} durations 1..{K}: {tot}")
    if worst:
        print(f"  the clique of the fastest paths is above U; smallest: {smallest(worst)}")
    print(f"  ({time.time() - t0:.0f} s)")


def reduction_f(U, limit=12):
    """f(U) of arXiv:2304.14659, section 2.4 (Definition 5.8 of the note): a city (i, w, e) for every city i,
    simple path w from C_I to i and simple path e from i to C_G; hub flights only."""
    cities = [(i, w, e) for i in range(1, U.n + 1) for w in U.paths(0, i) for e in U.paths(i, U.G)]
    if not cities or len(cities) > limit:
        return None
    dur, c = {}, []
    m = len(cities)
    for v, (i, w, e) in enumerate(cities, start=1):
        dur[(0, v)] = dur[(v, 0)] = U.plen(w)
        dur[(v, m + 1)] = dur[(m + 1, v)] = U.plen(e)
        c.append(U.pcost(w) + U.pcost(e))
    return Graph(m, dur, c, U.name + "/f")


def main_f2023(count, seed, out=None):
    """F of f(U) against F of U on a window of levels: where f(U) is above U (it misses plans, Example 5.9)
    and where it is below (it has a point that no plan of U reaches)."""
    tot = {"cases": 0, "equal": 0, "above_somewhere": 0, "below_somewhere": 0}
    above, below, t0 = [], [], time.time()
    for fam, idx, U in cases("path,cycle,sparse,tree", count, seed, 2, 3, True):
        if not U.undirected():
            continue
        W = reduction_f(U)
        if W is None:
            continue
        for (t, p) in ((2, 1), (2, 2), (3, 2), (4, 2)):
            got = least_makespan(U, t, p)
            gw = least_makespan(W, t, p)
            if got is None or gw is None:
                continue
            lo, hi = min(got[0], gw[0]), max(got[0], gw[0]) + 5
            try:
                fu, fw = level_costs(U, t, p, lo, hi), level_costs(W, t, p, lo, hi)
            except Unfinished:
                continue
            tot["cases"] += 1
            big = 10 ** 9
            ab = any((fw[M] if fw[M] is not None else big) > (fu[M] if fu[M] is not None else big) for M in fu)
            be = any((fw[M] if fw[M] is not None else big) < (fu[M] if fu[M] is not None else big) for M in fu)
            tot["equal"] += not ab and not be
            tot["above_somewhere"] += ab
            tot["below_somewhere"] += be
            rec = {"size": U.size(), "graph": U.describe(), "t": t, "p": p,
                   "F_U": [(M, fu[M]) for M in sorted(fu)], "F_f": [(M, fw[M]) for M in sorted(fw)]}
            if ab:
                above.append(rec)
            if be:
                below.append(rec)
    print(f"f2023 count={count} seed={seed}: {tot}")
    if above:
        print(f"  f(U) above U (plans of U missed); smallest: {smallest(above)}")
    if below:
        print(f"  f(U) below U (a point of f(U) that no plan of U reaches); smallest: {smallest(below)}")
    print(f"  ({time.time() - t0:.0f} s)")


# ---------------------------------------------------------------- the examples of the paper

def front_text(pts):
    return ", ".join(f"({c}, {M})" for M, c, _ in pts)


def main_examples():
    # Example 5.9 of the note: the path C_I - a - b - C_G with durations 1, 2, 1, costs 1, t = 3, p = 2
    U = undirected_graph(2, {(0, 1): 1, (1, 2): 2, (2, 3): 1}, [1, 1], "ex59")
    M0, pts = flow_levels(U, 3, 2, 6)
    print(f"Example 5.9 of the note (path, durations 1 2 1, costs 1, t = 3, p = 2): F(M) on {M0}..{M0 + 6}: "
          f"{front_text(pts)}")
    for (M, cost, (c1, routes, journeys)) in pts:
        cfg, c2, m2 = reduce_plan(U, 3, 2, routes, journeys, M)
        found = search(U, 2, 1, M, cost)
        check_config(U, found, 2, 1, want=(cost, M))
        must(search(U, 2, 1, M, cost - 1) is None and search(U, 2, 1, M - 1, cost) is None, "Example 5.9")
        print(f"  ({cost}, {M}): configuration of the reduction: {cfg.show()} -> ({c2}, {m2}); none cheaper at the "
              f"level, none at this cost one level below")
    pts_all, cnt = brute(U, 2, 1)
    print(f"  all {cnt} configurations with a timetable (r = 1, p = 2): front {minimal(pts_all)}")
    K = closure(U)
    print(f"  the metric closure: F on {M0 - 2}..{M0 + 6}: {level_costs(K, 3, 2, M0 - 2, M0 + 6)}")

    # Example 3.2: the smallest graph on which the closure is strictly below U
    for (t, p) in ((1, 1), (2, 1)):
        fu, fk = level_costs(U, t, p, 4, 13), level_costs(K, t, p, 4, 13)
        print(f"Example 3.2 (the same path, t = {t}, p = {p}): U {[(M, c) for M, c in fu.items() if c is not None][:1]}"
              f" closure {[(M, c) for M, c in fk.items() if c is not None][:1]}")
    one = undirected_graph(1, {(0, 1): 1, (1, 2): 1}, [1], "one city")
    must(closure(one).dur == one.dur, "one city: the closure is the graph")
    print("  with one city the closure is the graph itself")

    # Example 3.4: the condition is not necessary
    V = undirected_graph(2, {(0, 1): 1, (1, 3): 1, (1, 2): 1}, [0, 5], "pendant")
    print(f"Example 3.4 (a pendant city of cost 5 behind a free city): condition {closure_condition(V)}; "
          f"U {level_costs(V, 2, 1, 2, 8)} closure {level_costs(closure(V), 2, 1, 2, 8)}")
    must(closure_condition(V) and level_costs(V, 2, 1, 2, 8) == level_costs(closure(V), 2, 1, 2, 8), "Example 3.4")
    V2 = undirected_graph(2, {(0, 1): 1, (1, 3): 1, (1, 2): 1}, [5, 0], "pendant2")
    print(f"  the same with the costs exchanged: condition {closure_condition(V2)}; "
          f"U {level_costs(V2, 2, 1, 2, 8)} closure {level_costs(closure(V2), 2, 1, 2, 8)}")
    must(not closure_condition(V2) and level_costs(V2, 2, 1, 6, 8) == {6: 15, 7: 15, 8: 15} and
         level_costs(closure(V2), 2, 1, 8, 8) == {8: 10}, "Example 3.4, costs exchanged")
    V3 = undirected_graph(2, {(0, 1): 1, (1, 3): 1, (1, 2): 1}, [5, 5], "pendant3")
    f3, k3 = level_costs(V3, 2, 1, 5, 12), level_costs(closure(V3), 2, 1, 5, 12)
    print(f"  the same with costs 5 and 5: condition {closure_condition(V3)}; U {f3} closure {k3}")
    must(not closure_condition(V3) and f3 == k3, "Example 3.4")

    # Example 2.4: a directed graph, where the closure is not a network of the note
    D = Graph(2, {(0, 1): 1, (1, 3): 1, (3, 2): 1, (2, 0): 3, (1, 2): 2, (2, 1): 2}, [0, 0], "directed")
    for (t, p) in ((2, 1), (3, 1), (3, 2)):
        M, (c, routes, journeys) = least_makespan(D, t, p)
        cfg, c2, m2 = reduce_plan(D, t, p, routes, journeys, M)
        Mk = least_makespan(closure(D), t, p)[0]
        print(f"Example 2.4 (directed, t = {t}, p = {p}): least makespan {M}, of the closure {Mk}; "
              f"configuration {cfg.show()}")
        must(Mk == M and search(D, p, t - p, M - 1, 0) is None, "Example 2.4")
        must(all(R == (3, 2, 0) for R in cfg.routes), "Example 2.4: the return route")

    # Example 4.5: a hub flight
    H = undirected_graph(1, {(0, 1): 1, (1, 2): 1, (0, 2): 3}, [4], "hub flight")
    M0, pts = flow_levels(H, 2, 1, 8)
    print(f"Example 4.5 (one city of cost 4, hub flight of duration 3, t = 2, p = 1): F(M): {front_text(pts)}")
    must([(c, M) for M, c, _ in pts] == [(12, 6), (8, 7), (4, 8), (0, 9)], "Example 4.5: the front")
    one = undirected_graph(1, {(0, 1): 1, (1, 2): 1}, [4], "without the hub flight")
    must(level_costs(one, 2, 1, 5, 12) == {5: None, **{M: 12 for M in range(6, 13)}}, "Example 4.5 without hub flight")
    print("  without the hub flight: F(M) = 12 for 6 <= M <= 12")
    for (M, cost, (c1, routes, journeys)) in pts:
        cfg, c2, m2 = reduce_plan(H, 2, 1, routes, journeys, M)
        print(f"  ({cost}, {M}): {cfg.show()}")
        must(search(H, 1, 1, M, cost - 1) is None if cost else True, "Example 4.5")

    # Example 6.1: one flight per pair is not enough
    T = undirected_graph(2, {(0, 1): 1, (1, 2): 1, (0, 2): 5, (2, 3): 1}, [9, 1], "fast or cheap")
    fu = level_costs(T, 1, 1, 2, 8)
    fa = level_costs(one_flight_clique(T, lambda L: L[0]), 1, 1, 2, 8)
    fb = level_costs(one_flight_clique(T, lambda L: L[-1]), 1, 1, 2, 8)
    print(f"Example 6.1 (C_I-a 1, a-x 1, C_I-x 5, x-C_G 1, c_a = 9, c_x = 1, t = p = 1): U {fu}")
    print(f"  one flight per pair, the fastest path: {fa}")
    print(f"  one flight per pair, the cheapest path: {fb}")
    must(fa != fu and fb == fu, "Example 6.1")
    total, metric, exact, both = one_flight_census(T, 2, 8)
    print(f"  all {total} cliques with one flight per pair, each a simple path of U: {metric} satisfy the triangle "
          f"inequality, {exact} have the F of U for t = p = 1, {both} do both")
    must(both == 0 and metric > 0 and exact > 0, "Example 6.1: census")
    must(not flights_shortest(T), "Example 6.1: a flight that is not a shortest route")
    example_65()


def example_65():
    """Example 6.5: every flight is a shortest route, the clique of the fastest paths is exact and metric, and
    the configurations with direct ways (Definition 5.23 of the note) miss a point of the front."""
    # cities 1 = b1, 2 = b2 (cheap), 3 = a, 4 = a' (expensive); 5 = C_G
    U = undirected_graph(4, {(0, 1): 2, (1, 2): 3, (2, 5): 2, (0, 3): 1, (3, 2): 1, (1, 4): 1, (4, 5): 1},
                         [1, 1, 9, 9], "example 6.5")
    must(flights_shortest(U), "Example 6.5: flights")
    K = one_flight_clique(U, lambda L: L[0])
    V = U.n + 2
    must(all(K.dur[(a, b)] <= K.dur[(a, x)] + K.dur[(x, b)] for (a, b) in K.dur for x in range(V)
             if (a, x) in K.dur and (x, b) in K.dur), "Example 6.5: triangle inequality")
    fu, fk = one_plane_levels(U, 4, 9), one_plane_levels(K, 4, 9)
    must(fu == fk, "Example 6.5: the clique is exact")
    # t = p = 1: a configuration of Definition 5.23 is the plane C_I -> z -> C_G on two flights of K
    direct = sorted((K.fcost(0, z) + K.fcost(z, U.G), K.dur[(0, z)] + K.dur[(z, U.G)]) for z in range(1, U.n + 1))
    print(f"Example 6.5 ({U.describe()}, t = p = 1): F of U and of the clique of the fastest paths {fu}")
    print(f"  the plane C_I -> z -> C_G on two flights of the clique, z = 1..4: (cost, duration) {direct}")
    must(min(c for c, d in direct if d <= 7) > fu[7], "Example 6.5: direct ways")
    got = search(K, 1, 0, 7, fu[7])
    check_config(K, got, 1, 0, want=(fu[7], 7))
    print(f"  a configuration on the clique as a flight graph (Definition 4.1) within ({fu[7]}, 7): {got.show()}")


def main():
    args = sys.argv[1:]
    out = None
    if args and args[-1].startswith("out="):
        out = args.pop()[4:]
    if not args:
        print(__doc__)
        return 0
    mode, rest = args[0], args[1:]
    nums = [] if mode == "tally" else [int(x) for x in rest[1:]] if mode in (
        "least", "fronts", "drawn", "scale", "flights") else [int(x) for x in rest]
    misses = None
    if mode == "selftest":
        main_selftest(*nums)
    elif mode == "examples":
        main_examples()
    elif mode == "least":
        misses = main_least(rest[0], *nums, out=out)
    elif mode == "fronts":
        misses = main_fronts(rest[0], *nums, out=out)
    elif mode == "drawn":
        misses = main_drawn(rest[0], *nums, out=out)
    elif mode == "scale":
        misses = main_scale(rest[0], *nums, out=out)
    elif mode == "flights":
        main_flights(rest[0], *nums, out=out)
    elif mode == "f2023":
        main_f2023(*nums, out=out)
    elif mode == "tally":
        main_tally(rest)
    else:
        print(__doc__)
        return 2
    return 1 if misses else 0


if __name__ == "__main__":
    sys.exit(main())
