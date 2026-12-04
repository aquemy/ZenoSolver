"""Numerical checks of doc/theory/thread-configurations.md (thread configurations, t = p + r).

A thread configuration (Definition 2.1 of the paper) is r return routes through distinct cities, a partition of
their flights into at most p ordered blocks, a city for every connection C_I -> C_G and for every plane without
block. Its timetables are the solutions of a system of difference constraints and its makespan a longest path.

Three independent pieces are compared:

* the flow model of flowplan.py (CP-SAT, one worker): the least makespan and the fronts of all plans;
* the family, by `evaluate` (longest path), by an exhaustive enumeration (`brute`, tiny sizes) and by a search
  that prunes with the level and the cost budget (`find_config`); the plan of every configuration that is kept
  is built (planes from the timetable, passengers from Lemma 7.1 of guarantees.md) and simulated by
  flowplan.simulate, which shares no code with either;
* the reduction of the paper's proofs run as an algorithm on plans (`normalise`): the empty flow is cut into r
  threads and closed walks (Lemma 7.1), every loop of a thread is removed with the other threads fixed (Lemma
  3.1), every run is given to one plane and flown directly (Theorem 3.2, Steps 1 to 3); every state is
  re-checked, and the configuration obtained is evaluated and simulated.

Locations: 0 = C_I, 1..n the cities, n + 1 = C_G (flowplan.py). Needs ortools for every mode but `selftest`.

usage (from doc/theory/checks; the last argument of a mode that takes one is the number of processes):
  python3 thread_checks.py selftest [count seed]
      r = 1: the fronts of `brute` against guarantee_checks.run_front (independent code); r = 2, 3 on two cities
      and r = 2 on three: `find_config` against `brute` at every level; every configuration met is simulated.
  python3 thread_checks.py least F count seed r procs [nmin nmax K pmin pmax out]
      the least makespan of the flow model (t = p + r) against the family: a configuration at that level (search),
      none one below; which sub-families still reach it; the exchange of ends on the configuration found.
  python3 thread_checks.py fronts F count seed r procs [nmin nmax K pmin pmax out]
      fronts with costs 0..9: at every point of the flow model's front a configuration within its level and its
      cost (search), simulated.
  python3 thread_checks.py normal F count seed r procs [nmin nmax K pmin pmax weird out]
      the reduction on plans of the flow model: least-cost plans at every point of the front, and `weird` plans
      per level drawn with random objectives (extra flights, loops, closed walks).
  python3 thread_checks.py scale F count seed procs [nmin nmax K cap out]
      the scaling test: at every level, the fractional plan with the least number of planes per passenger (GLOP),
      made exact and multiplied by its denominator L (t = L passengers), reduced to a thread configuration with
      the same planes and passengers.
  python3 thread_checks.py stress count seed procs [tries]
      the reduction on plans drawn far from a configuration: return walks that come back to cities, flights dealt
      at random to the planes and delayed, threads that wait forward (r = 1 to 4; no solver).
  python3 thread_checks.py ablate count seed procs
      the reduction on tables with (T) only (`loose`): where (AΔ) is used.
  python3 thread_checks.py examples
      the instances named in the paper.
F is a family of guarantee_checks.py: line, l1, metric, tree, chord, map, and l1_total, metric_total, chord_total.
`out` is a file of JSON lines, one per finished job: a run that is started again skips the jobs it holds.
These are computations on samples: they check the statements and prove none.
"""
import itertools
import json
import os
import random
import sys
from collections import Counter, defaultdict

import flowplan as FP
import general_checks as GC
import guarantee_checks as GK

need = GK.need
INF = 10 ** 9
FLAGS = ("disjoint", "noflight", "nomix", "single", "same")


class Failure(AssertionError):
    """A step of the reduction that does not hold on a plan."""


def must(ok, *what):
    if not ok:
        raise Failure(" ".join(str(x) for x in what))


# ---------------------------------------------------------------------------------------------------------------------
# Instances
# ---------------------------------------------------------------------------------------------------------------------

class Inst:
    def __init__(self, d, db, D, c=None):
        self.d, self.db, self.D = list(d), list(db), [list(r) for r in D]
        self.n = len(d)
        self.G = self.n + 1
        self.c = list(c) if c is not None else [0] * self.n
        self.dur = FP.durations(self.d, self.db, self.D)
        self.W = GK.distances(self.d, self.db, self.D)
        self.w = [self.d[i] + self.db[i] for i in range(self.n)]
        self.phi = min(self.w)

    def key(self):
        return dict(d=self.d, db=self.db, D=self.D, c=self.c)

    def as_dict(self):
        return dict(d=self.d, db=self.db, D=self.D, c=self.c, t=1, p=1)

    def direct(self):
        """(AΔ) as the proofs use it: every flight exists and is a shortest route."""
        N = self.n + 2
        return all(self.dur(a, b) == self.W[a][b] for a in range(N) for b in range(N)
                   if a != b and {a, b} != {0, self.G})

    def size(self):
        return (self.n, sum(self.d) + sum(self.db))


def hop(I, a, b, z=None):
    """The flights by which a plane goes from a to b: none, the direct flight, or C_I -> z -> C_G."""
    if a == b:
        return []
    if a == 0 and b == I.G:
        return [(0, z), (z, I.G)]
    need(I.dur(a, b) is not None, "no direct flight", a, b)
    return [(a, b)]


def hop_len(I, a, b, z=None):
    return sum(I.dur(x, y) for x, y in hop(I, a, b, z))


# ---------------------------------------------------------------------------------------------------------------------
# Thread configurations (Definition 2.1): evaluation, plan, simulation
# ---------------------------------------------------------------------------------------------------------------------

def flights_of(I, routes):
    """The flights (k, i) of the routes: thread k flies ys[i] -> ys[i + 1], ys = C_G, route..., C_I."""
    fl = {}
    for k, rt in enumerate(routes):
        ys = [I.G] + list(rt) + [0]
        for i in range(len(ys) - 1):
            fl[(k, i)] = (ys[i], ys[i + 1], I.dur(ys[i], ys[i + 1]))
    return fl


def evaluate(I, cfg, simple=True):
    """The earliest timetable of a configuration cfg = dict(routes, blocks, conn, plain): routes a list of tuples
    of cities, blocks a list of lists of flights (k, i), conn[b] the cities of the connections of block b in the
    order in which its plane flies them, plain the cities of the planes without block. Returns None if it has no
    timetable, else dict(makespan, dep, legs, cost, landings); legs[q] are the legs (a, b, depart, arrive) of
    plane q. The makespan is the largest weight of a path of the precedence graph (Bellman-Ford)."""
    routes, blocks = cfg["routes"], cfg["blocks"]
    for rt in routes:
        need(len(rt) >= 1 and all(1 <= y <= I.n for y in rt), "a route needs a city", rt)
        need(not simple or len(set(rt)) == len(rt), "a route repeats a city", rt)
    fl = flights_of(I, routes)
    if any(v[2] is None for v in fl.values()):
        return None
    need(sorted(f for blk in blocks for f in blk) == sorted(fl) and all(blocks), "the blocks do not split the flights")
    need(len(cfg["conn"]) == len(blocks), "connections")
    ids = {f: j for j, f in enumerate(sorted(fl))}
    S, T = len(ids), len(ids) + 1
    edges = [(ids[(k, i + 1)], ids[(k, i)], -fl[(k, i)][2]) for (k, i) in fl if (k, i + 1) in fl]
    for blk, zs in zip(blocks, cfg["conn"]):
        zs = list(zs)
        loc, prev = 0, None
        for f in blk:
            a, b, ell = fl[f]
            z = zs.pop(0) if (loc == 0 and a == I.G) else None
            h = hop_len(I, loc, a, z)
            edges.append((S, ids[f], h) if prev is None else (ids[prev], ids[f], fl[prev][2] + h))
            loc, prev = b, f
        z = zs.pop(0) if loc == 0 else None
        edges.append((ids[prev], T, fl[prev][2] + hop_len(I, loc, I.G, z)))
        need(not zs, "too many connection cities")
    dist = [-INF] * (T + 1)
    dist[S] = 0
    for rnd in range(T + 2):
        changed = False
        for (u, v, wt) in edges:
            if dist[u] > -INF and dist[u] + wt > dist[v]:
                dist[v] = dist[u] + wt
                changed = True
        if not changed:
            break
    else:
        return None
    dep = {f: dist[ids[f]] for f in fl}
    legs, land = [], Counter()
    makespan = 0
    for blk, zs in zip(blocks, cfg["conn"]):
        zs = list(zs)
        loc, clock, mine = 0, 0, []
        for f in blk + [None]:
            a = fl[f][0] if f is not None else I.G
            z = zs.pop(0) if (loc == 0 and a == I.G) else None
            for (x, y) in hop(I, loc, a, z):
                mine.append((x, y, clock, clock + I.dur(x, y)))
                clock += I.dur(x, y)
            if f is not None:
                a, b, ell = fl[f]
                need(dep[f] >= clock, "a flight leaves before its plane is there")
                mine.append((a, b, dep[f], dep[f] + ell))
                loc, clock = b, dep[f] + ell
        legs.append(mine)
        makespan = max(makespan, clock)
    for z in cfg["plain"]:
        legs.append([(0, z, 0, I.d[z - 1]), (z, I.G, I.d[z - 1], I.w[z - 1])])
        makespan = max(makespan, I.w[z - 1])
    need(makespan == max([dist[T]] + [I.w[z - 1] for z in cfg["plain"]]), "the makespan is not the longest path")
    for mine in legs:
        for (a, b, ta, tb) in mine:
            if 1 <= b <= I.n:
                land[b] += 1
    for k, rt in enumerate(routes):  # the timetable: dep_{i+1} <= dep_i + ell_i
        for i in range(len(rt)):
            need(dep[(k, i + 1)] <= dep[(k, i)] + fl[(k, i)][2], "the timetable")
    return dict(makespan=makespan, dep=dep, legs=legs, cost=sum(I.c[b - 1] * v for b, v in land.items()), landings=land)


def plane_flow(I, legs, M):
    """The plane flow of routes given by their legs: (flight arcs, waiting arcs), planes waiting in C_G to M."""
    Yf, Yw = Counter(), Counter()
    for mine in legs:
        loc, clock = 0, 0
        for (a, b, ta, tb) in mine:
            need(a == loc and ta >= clock and tb == ta + I.dur(a, b), "a bad leg", (a, b, ta, tb))
            for tau in range(clock, ta):
                Yw[(a, tau)] += 1
            Yf[(a, ta, b, tb)] += 1
            loc, clock = b, tb
        need(loc == I.G and clock <= M, "a route does not end in C_G by M")
        for tau in range(clock, M):
            Yw[(I.G, tau)] += 1
    return Yf, Yw


def thread_path(I, flights, M):
    """The path of N_M of a thread whose flights (a, b, dep, arr) are given in order: back in C_G from M, the
    flights, a wait (back, or forward) between two of them, back in C_I to 0."""
    P = [(I.G, M)]

    def wait_to(tau):
        a, s = P[-1]
        while s != tau:
            s += 1 if tau > s else -1
            P.append((a, s))
    for (a, b, dep, arr) in flights:
        need(P[-1][0] == a, "a thread is not contiguous")
        wait_to(dep)
        P.append((b, arr))
    need(P[-1][0] == 0, "a thread does not end in C_I")
    wait_to(0)
    return P


def path_arcs(P):
    """The arcs of a path: ('f', (a, ta, b, tb)), ('w', (a, tau)) forward, ('r', (a, tau)) the reverse of a wait."""
    for (a, s), (b, u) in zip(P, P[1:]):
        if a != b:
            yield "f", (a, s, b, u)
        elif u == s + 1:
            yield "w", (a, s)
        else:
            assert u == s - 1
            yield "r", (a, u)


def simulate_flows(I, Yf, Yw, threads, p, M):
    """The plan (Y, Y - sum of chi_P) of Lemma 7.1, decomposed by flowplan.decompose and simulated by
    flowplan.simulate. Returns (cost, makespan)."""
    Cf, Cw = Counter(Yf), Counter(Yw)
    for P in threads:
        for kind, key in path_arcs(P):
            if kind == "f":
                Cf[key] -= 1
            elif kind == "w":
                Cw[key] -= 1
            else:
                Cw[key] += 1
    arcs = FP.build_arcs(I.n, I.dur, M)
    y = [Yf[(a, ta, b, tb)] if fl else Yw[(a, ta)] for (a, ta, b, tb, fl) in arcs]
    z = [Cf[(a, ta, b, tb)] if fl else Cw[(a, ta)] for (a, ta, b, tb, fl) in arcs]
    need(min(y) >= 0 and min(z) >= 0, "a negative flow")
    need(sum(y) == sum(Yf.values()) + sum(Yw.values()), "an arc outside the network")
    t = p + len(threads)
    routes, journeys = FP.decompose(I.n, arcs, y, z, p, t, M)
    return FP.simulate(I.d, I.db, I.c, I.D, t, p, routes, journeys)


def simulate_config(I, cfg, ev=None):
    """The plan of a configuration at its earliest timetable, simulated: its cost and makespan are those of
    `evaluate`."""
    ev = ev or evaluate(I, cfg)
    M = ev["makespan"]
    fl = flights_of(I, cfg["routes"])
    Yf, Yw = plane_flow(I, ev["legs"], M)
    threads = [thread_path(I, [(fl[(k, i)][0], fl[(k, i)][1], ev["dep"][(k, i)], ev["dep"][(k, i)] + fl[(k, i)][2])
                               for i in range(len(rt) + 1)], M) for k, rt in enumerate(cfg["routes"])]
    got = simulate_flows(I, Yf, Yw, threads, len(ev["legs"]), M)
    need(got == (ev["cost"], M), "the plan of a configuration does not simulate to its cost and makespan", got, cfg)
    return got


def features(cfg):
    routes, blocks = cfg["routes"], cfg["blocks"]
    r = len(routes)
    pairs = [(a, b) for a in range(r) for b in range(a + 1, r)]
    fset = [set(zip(("G",) + tuple(rt), tuple(rt) + ("I",))) for rt in routes]
    return dict(shared_city=any(set(routes[a]) & set(routes[b]) for a, b in pairs),
                shared_flight=any(fset[a] & fset[b] for a, b in pairs),
                mixed_block=any(len({k for k, i in blk}) > 1 for blk in blocks),
                same_routes=len(set(routes)) == 1,
                longest_block=max(len(b) for b in blocks),
                longest_route=max(len(rt) + 1 for rt in routes),
                planes_used=len(blocks))


def allowed(routes, flag):
    r = len(routes)
    if flag == "disjoint":
        return all(not (set(routes[a]) & set(routes[b])) for a in range(r) for b in range(a + 1, r))
    if flag == "noflight":
        fs = [set(zip(("G",) + tuple(rt), tuple(rt) + ("I",))) for rt in routes]
        return all(not (fs[a] & fs[b]) for a in range(r) for b in range(a + 1, r))
    if flag == "same":
        return len(set(routes)) == 1
    return True


# ---------------------------------------------------------------------------------------------------------------------
# The family by enumeration (tiny sizes) and by search
# ---------------------------------------------------------------------------------------------------------------------

def all_routes(I, M=None):
    """The return routes through distinct cities; with M, those whose flights all have omega <= M (Theorem 7.2)."""
    out = []
    for k in range(1, I.n + 1):
        for rt in itertools.permutations(range(1, I.n + 1), k):
            ys = [I.G] + list(rt) + [0]
            ok = True
            for a, b in zip(ys, ys[1:]):
                ell = I.dur(a, b)
                if ell is None or (M is not None and I.W[0][a] + ell + I.W[b][I.G] > M):
                    ok = False
                    break
            if ok:
                out.append(rt)
    return out


def pareto_cities(I, M=None):
    """The cities that are Pareto-minimal for (w, c), with w <= M."""
    zs = []
    for i in sorted(range(I.n), key=lambda i: (I.w[i], I.c[i])):
        if (M is None or I.w[i] <= M) and (not zs or I.c[i] < I.c[zs[-1] - 1]):
            zs.append(i + 1)
    return zs


def n_conn(I, fl, blk):
    loc, k = 0, 0
    for f in blk:
        k += loc == 0 and fl[f][0] == I.G
        loc = fl[f][1]
    return k + (loc == 0)


def set_lists(items, p):
    """Every way to split a list into at most p unordered blocks, each block an ordered list."""
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for part in set_lists(rest, p):
        if len(part) < p:
            yield [[first]] + part
        for bi, blk in enumerate(part):
            for pos in range(len(blk) + 1):
                yield part[:bi] + [blk[:pos] + [first] + blk[pos:]] + part[bi + 1:]


def brute(I, r, p, simulate=0, rng=None):
    """Every thread configuration with r threads and p planes: the list of the Pareto-minimal (cost, makespan).
    With `simulate`, that fraction of the configurations is simulated."""
    zs = pareto_cities(I)
    points = set()
    count = 0
    for routes in itertools.combinations_with_replacement(all_routes(I), r):
        fl = flights_of(I, routes)
        for blocks in set_lists(sorted(fl), p):
            ks = [n_conn(I, fl, blk) for blk in blocks]
            for conn in itertools.product(*[itertools.product(zs, repeat=k) for k in ks]):
                for plain in itertools.combinations_with_replacement(zs, p - len(blocks)):
                    cfg = dict(routes=list(routes), blocks=blocks, conn=list(conn), plain=list(plain))
                    ev = evaluate(I, cfg)
                    if ev is None:
                        continue
                    count += 1
                    points.add((ev["cost"], ev["makespan"]))
                    if simulate and rng.random() < simulate:
                        simulate_config(I, cfg, ev)
    return GK.pareto(points), count


def find_config(I, r, p, M, K=None, flags=()):
    """A thread configuration with r threads and p planes, makespan at most M and cost at most K (any cost if K
    is None), in the sub-family of `flags`; None if there is none. Exhaustive: every multiset of r routes whose
    flights fit the level, every partition of their flights into at most p ordered blocks (a flight is inserted
    at every place of every block, or opens one), pruned when the timetable of the blocks built so far, with
    every hop a shortest route and every connection at Phi_0, has no solution within M (a relaxation of every
    configuration that extends them: inserting a flight between two flights of a block replaces a hop by a longer
    way, by the triangle inequality of shortest routes), or when a lower bound of the cost of every extension
    (`lower_cost`) exceeds K. At a leaf the connections are tried on every Pareto-minimal city and the
    configuration is evaluated exactly."""
    zs = pareto_cities(I, M)
    if not zs:
        return None
    W, G = I.W, I.G
    cheap = min(I.c[z - 1] for z in zs)
    routes_all = all_routes(I, M)
    for routes in itertools.combinations_with_replacement(routes_all, r):
        if any(not allowed(routes, f) for f in flags):
            continue
        if K is not None and sum(I.c[y - 1] for rt in routes for y in rt) > K:
            continue
        fl = flights_of(I, routes)
        order = sorted(fl)
        nF = len(order)
        if "single" in flags and nF > p:
            continue
        ids = {f: j for j, f in enumerate(order)}
        A = [fl[f][0] for f in order]
        Bd = [fl[f][1] for f in order]
        L = [fl[f][2] for f in order]
        thr = [(ids[(k, i + 1)], ids[(k, i)], -fl[(k, i)][2]) for (k, i) in order if (k, i + 1) in fl]
        lst = [M - L[j] - W[Bd[j]][G] for j in range(nF)]
        est0 = [W[0][A[j]] for j in range(nF)]

        def relax(dist, chain):
            dist = list(dist)
            changed = True
            while changed:
                changed = False
                for (u, v, wt) in thr:
                    if dist[u] + wt > dist[v]:
                        dist[v] = dist[u] + wt
                        changed = True
                for (u, v, wt) in chain:
                    if dist[u] + wt > dist[v]:
                        dist[v] = dist[u] + wt
                        changed = True
                if changed and any(dist[j] > lst[j] for j in range(nF)):
                    return None
            return None if any(dist[j] > lst[j] for j in range(nF)) else dist

        base = relax(est0, [])
        if base is None:
            continue

        def chain_of(blocks):
            return [(u, v, L[u] + W[Bd[u]][A[v]]) for blk in blocks for u, v in zip(blk, blk[1:])]

        dests = sum(I.c[b - 1] for b in Bd if 1 <= b <= I.n)

        def lower_cost(blocks, j0):
            """The landings of the flights of the routes, and those by which a plane reaches the origin of a
            flight of its block from elsewhere, unless a flight not yet in a block could still bring it there."""
            later = {Bd[j] for j in range(j0, nF)}
            tot = dests
            for blk in blocks:
                loc = 0
                for j in blk:
                    if 1 <= A[j] <= I.n and A[j] != loc and A[j] not in later:
                        tot += I.c[A[j] - 1]
                    loc = Bd[j]
            return tot

        def leaf(blocks):
            named = [[order[j] for j in blk] for blk in blocks]
            ks = [n_conn(I, fl, blk) for blk in named]
            for conn in itertools.product(*[itertools.product(zs, repeat=k) for k in ks]):
                rest = p - len(blocks)
                plain = [min(zs, key=lambda z: (I.c[z - 1], I.w[z - 1]))] * rest
                cfg = dict(routes=list(routes), blocks=named, conn=[list(x) for x in conn], plain=plain)
                ev = evaluate(I, cfg)
                if ev is not None and ev["makespan"] <= M and (K is None or ev["cost"] <= K):
                    return cfg
            return None

        def dfs(j, blocks, dist):
            if j == nF:
                return leaf(blocks)
            k = order[j][0]
            cands = []
            if "single" not in flags:
                for bi, blk in enumerate(blocks):
                    if "nomix" in flags and order[blk[0]][0] != k:
                        continue
                    for pos in range(len(blk) + 1):
                        cands.append(blocks[:bi] + [blk[:pos] + [j] + blk[pos:]] + blocks[bi + 1:])
            if len(blocks) < p:
                cands.append(blocks + [[j]])
            for nb in cands:
                if K is not None and lower_cost(nb, j + 1) + (p - min(p, len(nb) + nF - j - 1)) * cheap > K:
                    continue
                nd = relax(dist, chain_of(nb))
                if nd is None:
                    continue
                got = dfs(j + 1, nb, nd)
                if got is not None:
                    return got
            return None

        got = dfs(0, [], base)
        if got is not None:
            return got
    return None


# ---------------------------------------------------------------------------------------------------------------------
# The reduction of the proofs, as an algorithm on plans
# ---------------------------------------------------------------------------------------------------------------------

class State:
    def __init__(self, I, M, p, Yf, Yw, threads):
        self.I, self.M, self.p, self.Yf, self.Yw, self.threads = I, M, p, Yf, Yw, threads

    def check(self, simple=False):
        """Y is an integral flow of p units from (C_I, 0) to (C_G, M); every thread is a path of H(Y) from
        (C_G, M) to (C_I, 0) without repeated node; together the threads use every flight arc and every waiting
        arc forward at most Y times (the invariant of Lemma 3.1). With `simple`, the nodes of every thread at
        each location are consecutive."""
        I, M = self.I, self.M
        bal = Counter()
        for (a, ta, b, tb), v in self.Yf.items():
            must(v >= 0 and I.dur(a, b) is not None and tb == ta + I.dur(a, b) and 0 <= ta and tb <= M, "a bad flight arc")
            bal[(a, ta)] += v
            bal[(b, tb)] -= v
        for (a, tau), v in self.Yw.items():
            must(v >= 0 and 0 <= tau < M, "a bad waiting arc")
            bal[(a, tau)] += v
            bal[(a, tau + 1)] -= v
        for node, v in bal.items():
            must(v == (self.p if node == (0, 0) else (-self.p if node == (I.G, M) else 0)), "Y is not a flow", node)
        use_f, use_w = Counter(), Counter()
        for P in self.threads:
            must(P[0] == (I.G, M) and P[-1] == (0, 0) and len(set(P)) == len(P), "a thread is not a path")
            for kind, key in path_arcs(P):
                if kind == "f":
                    use_f[key] += 1
                elif kind == "w":
                    use_w[key] += 1
            if simple:
                seen, prev = set(), None
                for (a, tau) in P:
                    if a != prev:
                        must(a not in seen, "a thread comes back to a location", a)
                        seen.add(a)
                    prev = a
        must(all(self.Yf[k] >= v for k, v in use_f.items()), "the threads use a flight arc more than Y")
        must(all(self.Yw[k] >= v for k, v in use_w.items()), "the threads wait forward more than Y")

    def landings(self):
        land = Counter()
        for (a, ta, b, tb), v in self.Yf.items():
            if 1 <= b <= self.I.n and v:
                land[b] += v
        return land

    def simulate(self):
        return simulate_flows(self.I, self.Yf, self.Yw, self.threads, self.p, self.M)


def state_of_flows(I, M, p, r, Yf, Yw, Cf, Cw, stats):
    """Lemma 7.1: E = Y - C, read as a flow on H(Y), is cut into r paths from (C_G, M) to (C_I, 0); the closed
    walks met on the way and those left over are dropped."""
    out = defaultdict(list)
    for key in set(Yf) | set(Cf):
        v = Yf[key] - Cf[key]
        must(v >= 0, "more passengers than planes on a flight")
        if v:
            out[key[:2]].append([key[2:], v])
    for key in set(Yw) | set(Cw):
        v = Yw[key] - Cw[key]
        a, tau = key
        if v > 0:
            out[(a, tau)].append([(a, tau + 1), v])
        elif v < 0:
            out[(a, tau + 1)].append([(a, tau), -v])
    threads = []
    for _ in range(r):
        P, pos = [(I.G, M)], {(I.G, M): 0}
        while P[-1] != (0, 0):
            e = next((e for e in out[P[-1]] if e[1] > 0), None)
            must(e is not None, "the empty flow stops")
            e[1] -= 1
            nxt = e[0]
            if nxt in pos:
                i = pos[nxt]
                for nd in P[i + 1:]:
                    del pos[nd]
                P = P[:i + 1]
                stats["closed"] += 1
            else:
                pos[nxt] = len(P)
                P.append(nxt)
        threads.append(P)
    stats["closed"] += any(e[1] > 0 for lst in out.values() for e in lst)
    return State(I, M, p, Counter(Yf), Counter(Yw), threads)


def state_of_plan(I, M, routes, journeys, stats):
    Yf, Yw = plane_flow(I, routes, M)
    legs = [[routes[q][j] for (q, j) in jr] for jr in journeys]
    Cf, Cw = plane_flow(I, legs, M)
    return state_of_flows(I, M, len(routes), len(journeys) - len(routes), Yf, Yw, Cf, Cw, stats)


def state_of_arcs(I, M, p, t, arcs, y, z, stats):
    Yf, Yw, Cf, Cw = Counter(), Counter(), Counter(), Counter()
    for k, (a, ta, b, tb, fl) in enumerate(arcs):
        if fl:
            Yf[(a, ta, b, tb)] += y[k]
            Cf[(a, ta, b, tb)] += z[k]
        else:
            Yw[(a, ta)] += y[k]
            Cw[(a, ta)] += z[k]
    return state_of_flows(I, M, p, t - p, Yf, Yw, Cf, Cw, stats)


def drop_cycles(P):
    out, pos = [], {}
    for nd in P:
        if nd in pos:
            for x in out[pos[nd] + 1:]:
                del pos[x]
            out = out[:pos[nd] + 1]
        else:
            pos[nd] = len(out)
            out.append(nd)
    return out


def remove_loops(st, stats):
    """Lemma 3.1 as an algorithm: while a thread leaves a location y at (y, tau1) and comes back at (y, tau2), the
    part Q between is replaced by waits at y: back if tau2 <= tau1; forward if tau2 > tau1, with Y - chi_Q +
    chi_W for Y (the planes of Q stay on the ground). The other threads are not changed. The invariant is checked
    after every removal."""
    while True:
        found = None
        for k, P in enumerate(st.threads):
            last = {}
            for idx, (a, tau) in enumerate(P):
                if a in last and P[idx - 1][0] != a:
                    found = (k, last[a], idx)
                    break
                last[a] = idx
            if found:
                break
        if not found:
            return
        k, i, j = found
        P = st.threads[k]
        y, tau1 = P[i]
        tau2 = P[j][1]
        if tau2 <= tau1:
            mid = [(y, s) for s in range(tau1 - 1, tau2, -1)]
            stats["loops_back"] += 1
        else:
            for kind, key in path_arcs(P[i:j + 1]):
                if kind == "f":
                    st.Yf[key] -= 1
                elif kind == "w":
                    st.Yw[key] -= 1
                else:
                    st.Yw[key] += 1
            for s in range(tau1, tau2):
                st.Yw[(y, s)] += 1
            mid = [(y, s) for s in range(tau1 + 1, tau2)]
            stats["loops_forward"] += 1
        st.threads[k] = drop_cycles(P[:i + 1] + mid + P[j:])
        st.check()


def runs_of(P):
    """The maximal sub-paths of flight arcs and forward waits of a thread, as lists of nodes."""
    out, cur = [], None
    for x, y in zip(P, P[1:]):
        if x[0] != y[0] or y[1] == x[1] + 1:
            cur = (cur or [x]) + [y]
        elif cur:
            out.append(cur)
            cur = None
    must(cur is None, "a thread ends with a forward arc")
    return out


def crossing_city(I, legs):
    """A city of a segment of these legs that joins C_I to C_G, of least weight."""
    start = None
    for idx, (a, ta, b, tb) in enumerate(legs):
        if a == 0:
            start = idx
        if b == I.G and start is not None:
            return min((legs[j][2] for j in range(start, idx)), key=lambda z: (I.w[z - 1], I.c[z - 1]))
    raise Failure("no segment from C_I to C_G between two points of a route")


def straighten(st, stats):
    """Steps 1 and 2 of Theorem 3.2: every run goes to one plane (the plane flow with every run replaced by one
    arc is cut into p routes), and every plane flies directly from one of its runs to the next, each run as one
    flight (C_G -> z -> C_I for a run between the hubs) that arrives when the run did. Returns the new state and
    the configuration read from it. Checked: the plane is at the origin of each run by the time the run began,
    the new flight leaves no earlier than the run did, the plane is in C_G by M."""
    I, M, p = st.I, st.M, st.p
    runs, owner = [], []
    for k, P in enumerate(st.threads):
        for R in runs_of(P):
            must(any(a != b for (a, s), (b, u) in zip(R, R[1:])), "a run without flight")
            runs.append(R)
            owner.append(k)
    Yf, Yw = Counter(st.Yf), Counter(st.Yw)
    short = defaultdict(list)
    for rid, R in enumerate(runs):
        for kind, key in path_arcs(R):
            if kind == "f":
                Yf[key] -= 1
            else:
                Yw[key] -= 1
        short[R[0]].append(rid)
    must(min(list(Yf.values()) + list(Yw.values()) + [0]) >= 0, "the runs are not within Y")
    outf = defaultdict(list)
    for key, v in Yf.items():
        if v:
            outf[key[:2]].append(key)
    new_legs, new_flights, blocks, conn, plain = [], {}, [], [], []
    for q in range(p):
        node, items = (0, 0), []
        while node != (I.G, M):
            if short[node]:
                rid = short[node].pop()
                items.append(("run", rid))
                node = runs[rid][-1]
                continue
            key = next((key for key in outf[node] if Yf[key] > 0), None)
            if key is not None:
                Yf[key] -= 1
                items.append(("leg", key))
                node = key[2:]
            else:
                must(Yw[node] > 0, "the plane flow stops")
                Yw[node] -= 1
                node = (node[0], node[1] + 1)
        loc, clock, gap, mine, blk, zs = 0, 0, [], [], [], []
        for kind, x in items + [("end", None)]:
            if kind == "leg":
                gap.append(x)
                continue
            u, dep_old = runs[x][0] if kind == "run" else (I.G, M)
            z = None
            if loc == 0 and u == I.G:
                z = crossing_city(I, gap)
                zs.append(z)
            for (a, b) in hop(I, loc, u, z):
                must(I.dur(a, b) is not None, "no direct flight", a, b)
                mine.append((a, b, clock, clock + I.dur(a, b)))
                clock += I.dur(a, b)
            must(clock <= dep_old, "a plane reaches a run's origin later than on its old route" if kind == "run"
                 else "a plane reaches C_G after M")
            if kind == "end":
                break
            v, arr = runs[x][-1]
            if u == I.G and v == 0:
                zr = min((a for (a, s) in runs[x] if 1 <= a <= I.n), key=lambda z: (I.w[z - 1], I.c[z - 1]))
                dep2 = arr - I.d[zr - 1]
                dep1 = dep2 - I.db[zr - 1]
                fls = [(I.G, zr, dep1, dep2), (zr, 0, dep2, arr)]
            else:
                must(I.dur(u, v) is not None, "no direct flight for a run", u, v)
                fls = [(u, v, arr - I.dur(u, v), arr)]
            must(fls[0][2] >= dep_old, "a run is shorter than its direct flight")
            mine += fls
            new_flights[x] = fls
            blk.append(x)
            loc, clock, gap = v, arr, []
        new_legs.append(mine)
        if blk:
            blocks.append(blk)
            conn.append(zs)
        else:
            plain.append(zs[0])
    must(not any(Yf.values()) and not any(Yw.values()) and not any(short.values()), "the plane flow is not p routes")
    r = len(st.threads)
    per = [[rid for rid in range(len(runs)) if owner[rid] == k] for k in range(r)]
    name = {}
    threads, routes = [], []
    for k in range(r):
        fls = []
        for rid in per[k]:
            name[rid] = [(k, len(fls) + j) for j in range(len(new_flights[rid]))]
            fls += new_flights[rid]
        threads.append(thread_path(I, fls, M))
        routes.append(tuple(f[1] for f in fls[:-1]))
    Yf2, Yw2 = plane_flow(I, new_legs, M)
    new = State(I, M, p, Yf2, Yw2, threads)
    new.check(simple=True)
    stats["straighten"] += 1
    cfg = dict(routes=routes, blocks=[[f for rid in blk for f in name[rid]] for blk in blocks], conn=conn, plain=plain)
    return new, cfg


def normalise(I, st, stats=None):
    """The whole reduction on a state (a plan with its threads): Lemma 3.1, then Steps 1 to 3 of Theorem 3.2
    until no thread waits forward. Returns the configuration, evaluated; checked: it has a timetable of makespan
    at most M, its landings form a sub-multiset of the plan's, and its plan simulates. Raises Failure where a step
    does not hold."""
    stats = stats if stats is not None else Counter()
    M = st.M
    land0 = st.landings()
    st.check()
    remove_loops(st, stats)
    st.check(simple=True)
    must(all(st.landings()[b] <= v for b, v in land0.items()) and set(st.landings()) <= set(land0),
         "Lemma 3.1 adds a landing")
    nruns = sum(len(runs_of(P)) for P in st.threads)
    while True:
        st, cfg = straighten(st, stats)
        if not any(kind == "w" for P in st.threads for kind, key in path_arcs(P)):
            break
        now = sum(len(runs_of(P)) for P in st.threads)
        must(now < nruns, "the number of runs does not decrease")
        nruns = now
    try:
        ev = evaluate(I, cfg)
    except AssertionError as e:
        raise Failure(f"the reduction does not end on a configuration: {e}")
    must(ev is not None and ev["makespan"] <= M, "the configuration has no timetable within M")
    must(all(ev["landings"][b] <= land0[b] for b in ev["landings"]), "the landings are not among the plan's")
    simulate_config(I, cfg, ev)
    return cfg, ev


def exchanges(I, cfg, M):
    """Candidate (ii): for every city that two threads of the configuration visit, the configuration with the ends
    of the two threads exchanged there (the same flights, on the same planes). Returns a list of (kept, simple):
    kept if the exchanged system has a timetable within M, simple if its routes repeat no city."""
    out = []
    routes = cfg["routes"]
    for k1 in range(len(routes)):
        for k2 in range(k1 + 1, len(routes)):
            for y in set(routes[k1]) & set(routes[k2]):
                i, j = routes[k1].index(y) + 1, routes[k2].index(y) + 1
                ren = {}
                for s in range(len(routes[k1]) + 1 - i):
                    ren[(k1, i + s)] = (k2, j + s)
                for s in range(len(routes[k2]) + 1 - j):
                    ren[(k2, j + s)] = (k1, i + s)
                nr = list(routes)
                nr[k1] = tuple(routes[k1][:i]) + tuple(routes[k2][j:])
                nr[k2] = tuple(routes[k2][:j]) + tuple(routes[k1][i:])
                new = dict(routes=nr, blocks=[[ren.get(f, f) for f in blk] for blk in cfg["blocks"]],
                           conn=cfg["conn"], plain=cfg["plain"])
                ev = evaluate(I, new, simple=False)
                out.append((ev is not None and ev["makespan"] <= M, all(len(set(rt)) == len(rt) for rt in nr)))
    return out


# ---------------------------------------------------------------------------------------------------------------------
# The flow model
# ---------------------------------------------------------------------------------------------------------------------

def random_plan(I, t, p, M, rng, limit=0.3):
    """A feasible plan of makespan at most M drawn with a random objective on the planes' and the passengers'
    arcs (weights of both signs: extra flights, loops, closed walks of empty flights). Returns (arcs, y, z)."""
    from ortools.sat.python import cp_model
    n, G = I.n, I.G
    arcs = FP.build_arcs(n, I.dur, M)
    out_arcs, in_arcs = defaultdict(list), defaultdict(list)
    for k, (a, ta, b, tb, fl) in enumerate(arcs):
        out_arcs[(a, ta)].append(k)
        in_arcs[(b, tb)].append(k)
    m = cp_model.CpModel()
    y = [m.NewIntVar(0, p, "") for _ in arcs]
    z = [m.NewIntVar(0, t, "") for _ in arcs]
    for var, units in ((y, p), (z, t)):
        for node in set(out_arcs) | set(in_arcs):
            rhs = units if node == (0, 0) else (-units if node == (G, M) else 0)
            m.Add(sum(var[k] for k in out_arcs[node]) - sum(var[k] for k in in_arcs[node]) == rhs)
    for k, arc in enumerate(arcs):
        if arc[4]:
            m.Add(z[k] <= y[k])
    m.Minimize(sum(rng.randint(-3, 2) * y[k] + rng.randint(-2, 2) * z[k] for k in range(len(arcs))))
    sv = cp_model.CpSolver()
    sv.parameters.num_workers = 1
    sv.parameters.max_time_in_seconds = limit
    sv.parameters.random_seed = rng.randint(0, 10 ** 6)
    st = sv.Solve(m)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None
    return arcs, [sv.Value(v) for v in y], [sv.Value(v) for v in z]


class Unfinished(RuntimeError):
    """A solve of the flow model that did not finish within LIMIT seconds: the case is left out and counted."""


LIMIT = 150


def flow_solve(I, t, p, M):
    try:
        return GK.solve(I.d, I.db, I.c, I.D, t, p, M, LIMIT)
    except RuntimeError as e:
        if "did not finish" in str(e):
            raise Unfinished(str(e))
        raise


def flow_levels(I, t, p):
    """The front of all plans with its plans: [(cost, M, routes, journeys)]."""
    lo = max(GK.lower_bounds(I.d, I.db, I.D, t, p)[:2])
    floor_cost = (2 * t - p) * min(I.c)
    pts, M = [], lo
    while True:
        r = flow_solve(I, t, p, M)
        if r is not None:
            if not pts or r[0] < pts[-1][0]:
                pts.append((r[0], M, r[1], r[2]))
            if r[0] == floor_cost:
                return pts
        M += 1


# ---------------------------------------------------------------------------------------------------------------------
# Jobs (resumable)
# ---------------------------------------------------------------------------------------------------------------------

def run_jobs(fn, jobs, procs, out=None):
    done = {}
    if out and os.path.exists(out):
        with open(out) as f:
            for line in f:
                try:
                    rec = json.loads(line)
                except ValueError:
                    continue
                done[rec["job"]] = rec["res"]
    todo = [j for j in jobs if json.dumps(j) not in done]
    sink = open(out, "a") if out else None

    def keep(job, res):
        done[json.dumps(job)] = res
        if sink:
            sink.write(json.dumps(dict(job=json.dumps(job), res=res)) + "\n")
            sink.flush()
    if procs <= 1:
        for j in todo:
            keep(j, fn(j))
    elif todo:
        from multiprocessing import Pool
        with Pool(procs) as pool:
            for j, res in pool.imap_unordered(_tagged, [(fn.__name__, j) for j in todo], chunksize=1):
                keep(j, res)
    if sink:
        sink.close()
    return [done[json.dumps(j)] for j in jobs]


def _tagged(arg):
    name, job = arg
    return job, globals()[name](job)


def draw_inst(fam, seed, nmin, nmax, K, costs=False):
    rng = random.Random(seed)
    d, db, D = GK.draw(fam, rng, nmin, nmax, K)
    c = [rng.randint(0, 9) for _ in d] if costs else None
    I = Inst(d, db, D, c)
    need(fam in ("tight", "loose") or I.direct(), "(AΔ) fails", d, db, D)
    return I, rng


def smallest(items):
    return min(items, key=lambda x: (len(x["d"]), x["p"], x["M"], sum(x["d"]) + sum(x["db"]))) if items else None


# ---------------------------------------------------------------------------------------------------------------------
# Modes
# ---------------------------------------------------------------------------------------------------------------------

def main_selftest(count=12, seed=1):
    rng = random.Random(seed)
    sims = cfgs = 0
    for i in range(count):  # r = 1 against the run configurations of guarantee_checks.py
        I, _ = draw_inst(rng.choice(["chord", "map", "l1", "metric"]), rng.randrange(10 ** 6), 2, 3, 4, costs=True)
        for p in (1, 2, 3):
            mine, cnt = brute(I, 1, p, simulate=0.05, rng=rng)
            cfgs += cnt
            theirs = GK.run_front([x for x in I.d], I.db, I.D, I.c, p)
            need(mine == theirs, "r = 1: brute against run_front", I.key(), p, mine, theirs)
    print(f"selftest: r = 1, {count} instances with 2 or 3 cities and costs, p = 1, 2, 3: the front of the thread "
          f"configurations by enumeration ({cfgs} configurations with a timetable, connections and planes without block on "
          f"the Pareto-minimal cities) is the front of the run "
          f"configurations of guarantee_checks.py at each")
    cases = levels = 0
    for i in range(count):
        for (n, r, ps) in ((2, 2, (1, 2, 3)), (2, 3, (1,)), (3, 2, (1,))):
            if (n, r) != (2, 2) and i >= max(1, count // 6):
                continue
            I, _ = draw_inst(rng.choice(["chord", "map", "l1", "metric"]), rng.randrange(10 ** 6), n, n, 3, costs=True)
            for p in ps:
                front, cnt = brute(I, r, p, simulate=0.002, rng=rng)
                cfgs += cnt
                cases += 1
                for (cost, M) in front:
                    for (K, lvl, want) in ((cost, M, True), (cost - 1, M, False), (cost, M - 1, None)):
                        got = find_config(I, r, p, lvl, K)
                        if want is None:
                            want = any(c2 <= K and m2 <= lvl for c2, m2 in front)
                        need((got is not None) == want, "search against enumeration", I.key(), r, p, K, lvl)
                        if got is not None:
                            simulate_config(I, got)
                            sims += 1
                        levels += 1
                Mmin = front[0][1]
                need(find_config(I, r, p, Mmin - 1) is None and find_config(I, r, p, Mmin) is not None, "search, costs 0")
    print(f"selftest: r = 2 on two cities with p = 1, 2, 3; r = 3 on two cities and r = 2 on three with p = 1 (one "
          f"block) on {max(1, count // 6)} instances each: {cases} (instance, r, p); the search answers as the "
          f"enumeration at {levels} (cost, level) queries on and next to the fronts; {sims} configurations found "
          f"were simulated")


def least_one(job):
    fam, seed, r, nmin, nmax, K, pmin, pmax = job
    I, rng = draw_inst(fam, seed, nmin, nmax, K)
    rows = []
    for p in range(pmin, pmax + 1):
        t = p + r
        if p == 1 and I.n > 2:
            continue
        work, seg, ret = GK.lower_bounds(I.d, I.db, I.D, t, p)
        try:
            M = least(I, r, p)
        except Unfinished:
            rows.append(dict(p=p, unfinished=True))
            continue
        cfg = find_config(I, r, p, M)
        row = dict(p=p, M=M, B=ret, work=work, seg=seg, found=cfg is not None, d=I.d, db=I.db, D=I.D)
        row["below"] = find_config(I, r, p, M - 1) is not None
        if cfg is not None:
            simulate_config(I, cfg)
            row["cfg"] = dict(routes=[list(x) for x in cfg["routes"]], blocks=cfg["blocks"], conn=cfg["conn"], plain=cfg["plain"])
            row["feat"] = features(cfg)
            ex = exchanges(I, cfg, M)
            row["exch"] = [len(ex), sum(a for a, b in ex), sum(b for a, b in ex)]
            row["blocks"] = sum(len(b) for b in cfg["blocks"])
            row["sub"] = {f: find_config(I, r, p, M, flags=(f,)) is not None for f in FLAGS}
            row["sub"]["nomix+noflight"] = find_config(I, r, p, M, flags=("nomix", "noflight")) is not None
        else:
            res = flow_solve(I, t, p, M)
            row["plan"] = [res[1], res[2]]
        rows.append(row)
    return rows


def show_plan(I, routes, journeys, indent="    "):
    name = lambda a: "C_I" if a == 0 else ("C_G" if a == I.G else str(a))  # noqa: E731
    for q, legs in enumerate(routes):
        print(f"{indent}plane {q + 1}: " + "  ".join(f"{name(a)}->{name(b)} [{x},{y}]" for a, b, x, y in legs))
    stats = Counter()
    routes = [[tuple(leg) for leg in legs] for legs in routes]
    st = state_of_plan(I, max(leg[3] for legs in routes for leg in legs), routes, [[tuple(x) for x in jr] for jr in journeys], stats)
    for k, P in enumerate(st.threads):
        print(f"{indent}thread {k + 1}: " + "  ".join(f"{name(a)}->{name(b)} [{s},{u}]" for kind, (a, s, b, u) in
                                                       ((kd, ky) for kd, ky in path_arcs(P) if kd == "f")))


def main_least(fam, count, seed, r, procs, nmin=2, nmax=4, K=5, pmin=1, pmax=4, out=None):
    res = run_jobs(least_one, [[fam, seed * 100003 + i, r, nmin, nmax, K, pmin, pmax] for i in range(count)], procs, out)
    rows = [row for rs in res for row in rs if not row.get("unfinished")]
    left = sum(1 for rs in res for row in rs if row.get("unfinished"))
    miss = [row for row in rows if not row["found"]]
    below = [row for row in rows if row["below"]]
    print(f"least {fam} r = {r}: {len(res)} instances ({nmin} to {nmax} cities), p = {pmin}..{pmax}, t = p + {r}: "
          f"{len(rows)} cases ({left} left out, a solve not finished in {LIMIT} s); a thread configuration at the least "
          f"makespan of the flow model at {len(rows) - len(miss)}, none one below at {len(rows) - len(below)}")
    ok = [row for row in rows if row["found"]]
    print(f"  cases by p: {sorted(Counter(row['p'] for row in rows).items())}; least makespan above the three bounds at "
          f"{sum(row['M'] > max(row['B'], row['work'], row['seg']) for row in rows)}; flights of the longest route of the "
          f"configuration found: {sorted(Counter(row['feat']['longest_route'] for row in ok).items())}")
    print(f"  least makespan = return bound B at {sum(row['M'] == row['B'] for row in rows)}, = work bound at "
          f"{sum(row['M'] == row['work'] for row in rows)}, = segment bound at {sum(row['M'] == row['seg'] for row in rows)}")
    ft = Counter()
    for row in ok:
        for k, v in row["feat"].items():
            if isinstance(v, bool):
                ft[k] += v
    print("  the configuration found: " + ", ".join(f"{k} at {v}" for k, v in sorted(ft.items())) +
          f"; longest block {max((row['feat']['longest_block'] for row in ok), default=0)} flights")
    ex = [sum(row["exch"][i] for row in ok) for i in range(3)]
    print(f"  exchange of ends at a common city: {ex[0]} exchanges, {ex[1]} keep a timetable within the level, "
          f"{ex[2]} give routes through distinct cities")
    lost = [row for row in ok if row["exch"][1] < row["exch"][0]]
    if lost:
        s = min(lost, key=lambda x: (len(x["d"]), x["p"], x["blocks"], x["M"]))
        print(f"    smallest configuration with an exchange that leaves no timetable within the level: d = {s['d']}, "
              f"dbar = {s['db']}, D = {s['D']}, p = {s['p']}, M = {s['M']}, {s['cfg']}")
    for f in list(FLAGS) + ["nomix+noflight"]:
        for lo in (1, 2, r + 1, r + 2):
            sel = [row for row in ok if row["p"] >= lo]
            bad = [row for row in sel if not row["sub"][f]]
            s = smallest(bad)
            print(f"  sub-family {f}, p >= {lo}: reaches the least makespan at {len(sel) - len(bad)} of {len(sel)}" +
                  (f"; smallest loss: d = {s['d']}, dbar = {s['db']}, D = {s['D']}, p = {s['p']}, M = {s['M']}" if s else ""))
    for row in miss[:5]:
        I = Inst(row["d"], row["db"], row["D"])
        print("  MISS:", row["d"], row["db"], row["D"], "p =", row["p"], "M =", row["M"])
        show_plan(I, *row["plan"])
    need(not below, "a configuration below the least makespan of the flow model")
    need(not miss, "the family misses a least makespan")


def fronts_one(job):
    fam, seed, r, nmin, nmax, K, pmin, pmax = job
    I, rng = draw_inst(fam, seed, nmin, nmax, K, costs=True)
    rows = []
    for p in range(pmin, pmax + 1):
        t = p + r
        if p == 1 and (I.n > 2 or I.phi > 8):
            continue
        try:
            pts = flow_levels(I, t, p)
            ns = [(c, M) for c, M, _, _ in flow_levels(Inst(I.d, I.db, GK.no_flights(I.n), I.c), t, p)]
        except Unfinished:
            rows.append(dict(p=p, unfinished=True))
            continue
        row = dict(p=p, points=[[c, M] for c, M, _, _ in pts], miss=[], sub=[], ns=[list(x) for x in ns], d=I.d, db=I.db,
                   D=I.D, c=I.c)
        for (cost, M, routes, journeys) in pts:
            cfg = find_config(I, r, p, M, cost)
            if cfg is None:
                row["miss"].append([cost, M, routes, journeys])
            else:
                got = simulate_config(I, cfg)
                need(got[0] == cost, "a configuration cheaper than the flow model", I.key(), p, M, got)
                row["sub"].append({f: find_config(I, r, p, M, cost, flags=(f,)) is not None for f in FLAGS}
                                  if I.n <= 3 else None)
        rows.append(row)
    return rows


def main_fronts(fam, count, seed, r, procs, nmin=2, nmax=3, K=5, pmin=1, pmax=3, out=None):
    res = run_jobs(fronts_one, [[fam, seed * 100003 + i, r, nmin, nmax, K, pmin, pmax] for i in range(count)], procs, out)
    rows = [row for rs in res for row in rs if not row.get("unfinished")]
    left = sum(1 for rs in res for row in rs if row.get("unfinished"))
    pts = sum(len(row["points"]) for row in rows)
    miss = [(row, m) for row in rows for m in row["miss"]]
    print(f"fronts {fam} r = {r}: {len(res)} instances ({nmin} to {nmax} cities) with costs 0..9, p = {pmin}..{pmax}, "
          f"t = p + {r}: {len(rows)} fronts ({left} left out, a solve not finished in {LIMIT} s), {pts} points; a thread "
          f"configuration within the level and the cost at "
          f"{pts - len(miss)} points; {sum(row['points'] != row['ns'] for row in rows)} fronts differ from the front "
          f"without central flight")
    for f in FLAGS:
        for lo in (1, 2, r + 1):
            sel = [(row, pt, sub) for row in rows if row["p"] >= lo and not row["miss"]
                   for pt, sub in zip(row["points"], row["sub"]) if sub is not None]
            bad = [dict(d=row["d"], db=row["db"], D=row["D"], c=row["c"], p=row["p"], M=pt[1], cost=pt[0])
                   for row, pt, sub in sel if not sub[f]]
            s = smallest(bad)
            print(f"  sub-family {f}, p >= {lo}, at most three cities: reaches {len(sel) - len(bad)} of {len(sel)} points" +
                  (f"; smallest loss: d = {s['d']}, dbar = {s['db']}, D = {s['D']}, c = {s['c']}, p = {s['p']}, point "
                   f"({s['cost']}, {s['M']})" if s else ""))
    for row, m in miss[:5]:
        print("  MISS:", row["d"], row["db"], row["D"], row["c"], "p =", row["p"], "point", m[:2])
        show_plan(Inst(row["d"], row["db"], row["D"], row["c"]), m[2], m[3])
    need(not miss, "the family misses a point of a front")


def reduce_state(I, st, stats, fails, tag):
    try:
        cfg, ev = normalise(I, st, stats)
    except Failure as e:
        fails.append(dict(tag=tag, why=str(e), d=I.d, db=I.db, D=I.D, c=I.c, p=st.p, M=st.M, r=len(st.threads)))
        return None
    stats["reduced"] += 1
    ex = exchanges(I, cfg, st.M)
    if any(not a for a, b in ex):
        fails.append(dict(tag="exchange", d=I.d, db=I.db, D=I.D, c=I.c, p=st.p, M=st.M, r=len(st.threads),
                          cfg=dict(routes=[list(x) for x in cfg["routes"]], blocks=cfg["blocks"], conn=cfg["conn"],
                                   plain=cfg["plain"]), makespan=ev["makespan"]))
    stats["exch"] += len(ex)
    stats["exch_kept"] += sum(a for a, b in ex)
    stats["exch_simple"] += sum(b for a, b in ex)
    for k, v in features(cfg).items():
        if isinstance(v, bool):
            stats["cfg_" + k] += v
    return cfg, ev


def normal_one(job):
    fam, seed, r, nmin, nmax, K, pmin, pmax, weird = job
    I, rng = draw_inst(fam, seed, nmin, nmax, K, costs=True)
    stats, fails = Counter(), []
    for p in range(pmin, pmax + 1):
        t = p + r
        if p == 1 and (I.n > 2 or I.phi > 8):
            continue
        try:
            levels = flow_levels(I, t, p)
        except Unfinished:
            stats["unfinished"] += 1
            continue
        for (cost, M, routes, journeys) in levels:
            stats["plans"] += 1
            st = state_of_plan(I, M, routes, journeys, stats)
            got = reduce_state(I, st, stats, fails, "front")
            if got is not None:
                need(got[1]["cost"] == cost, "the reduction of a least-cost plan is cheaper", I.key(), p, M)
            for j in range(weird):
                rp = random_plan(I, t, p, M + rng.randint(0, 2), rng)
                if rp is None:
                    stats["no_random_plan"] += 1
                    continue
                arcs, y, z = rp
                Mw = max(tb for (a, ta, b, tb, fl) in arcs)
                stats["plans"] += 1
                stats["weird"] += 1
                reduce_state(I, state_of_arcs(I, Mw, p, t, arcs, y, z, stats), stats, fails, "random")
    return dict(stats=dict(stats), fails=trim(fails))


def trim(fails):
    """The failures of a job, with only the smallest of its exchange notes."""
    lost = [f for f in fails if f["tag"] == "exchange"]
    keep = [f for f in fails if f["tag"] != "exchange"]
    if lost:
        keep.append(min(lost, key=lambda x: (x["r"], len(x["d"]), x["p"], sum(len(b) for b in x["cfg"]["blocks"]), x["M"])))
    return keep


def report_reduction(label, res):
    stats, fails = Counter(), []
    for x in res:
        stats.update(x["stats"])
        fails += x["fails"]
    print(f"{label}: {stats['plans']} plans ({stats['weird']} drawn at random); reduced to a thread "
          f"configuration within the level, with landings among the plan's, simulated: {stats['reduced']}")
    if stats["unfinished"]:
        print(f"  left out: {stats['unfinished']} (instance, p), a solve of the flow model not finished in {LIMIT} s")
    print(f"  closed parts cut from a thread, and plans with empty flow left over (Lemma 7.1): {stats['closed']}; loops removed (Lemma 3.1): {stats['loops_back']} "
          f"by waiting back, {stats['loops_forward']} by planes left on the ground; passes of Steps 1 and 2: "
          f"{stats['straighten']}")
    print(f"  the configurations: threads with a common city at {stats['cfg_shared_city']}, with a common flight at "
          f"{stats['cfg_shared_flight']}, a plane on two threads at {stats['cfg_mixed_block']}, equal routes at "
          f"{stats['cfg_same_routes']}; exchanges of ends at a common city: {stats['exch']}, {stats['exch_kept']} "
          f"keep a timetable within the level, {stats['exch_simple']} give routes through distinct cities")
    lost = [f for f in fails if f["tag"] == "exchange"]
    fails = [f for f in fails if f["tag"] != "exchange"]
    if lost:
        print("  smallest configuration with an exchange that leaves no timetable within the level:",
              min(lost, key=lambda x: (x["r"], len(x["d"]), x["p"], sum(len(b) for b in x["cfg"]["blocks"]), x["M"])))
    for f in fails[:8]:
        print("  FAILURE:", f)
    return stats, fails


def main_normal(fam, count, seed, r, procs, nmin=2, nmax=4, K=5, pmin=1, pmax=4, weird=2, out=None):
    res = run_jobs(normal_one, [[fam, seed * 100003 + i, r, nmin, nmax, K, pmin, pmax, weird] for i in range(count)], procs, out)
    stats, fails = report_reduction(f"normal {fam} r = {r}: {len(res)} instances ({nmin} to {nmax} cities), costs "
                                    f"0..9, p = {pmin}..{pmax}, t = p + {r}", res)
    need(not fails, "the reduction fails on a plan")


def scale_one(job):
    fam, seed, nmin, nmax, K, cap = job
    I, rng = draw_inst(fam, seed, nmin, nmax, K)
    inst = I.as_dict()
    stats, fails, rs = Counter(), [], []
    B = GK.bottleneck(I.d, I.db, I.D)[0]
    for M in range(I.phi, 3 * I.phi + 1):
        (val, (arcs, Y, C, w)), = GC.frac_planes(inst, M, ("all",), cert=True)
        stats["levels"] += 1
        if val > 1 - 1e-7:
            need(M < B, "one plane per passenger at or above the return bound", I.key(), M, B)
            stats["rho1"] += 1
            continue
        need(M >= B, "fewer planes than passengers below the return bound", I.key(), M, B)
        got = GC.certify_plan(inst, M, "all", arcs, Y, C)
        if got is None:
            stats["not_exact"] += 1
            continue
        rho, L, y, z = got
        t, p = L, int(rho * L)
        need(abs(float(rho) - val) < 1e-6, "the exact plan is not the solver's optimum", I.key(), M)
        if GC.certify_bound(inst, M, "all", arcs, w) == rho:  # the duals, in rationals: no fractional plan has fewer
            stats["certified"] += 1
        if t > cap:
            stats["too_large"] += 1
            continue
        stats["plans"] += 1
        rs.append(t - p)
        reduce_state(I, state_of_arcs(I, M, p, t, arcs, y, z, stats), stats, fails, f"lp t={t} p={p}")
    return dict(stats=dict(stats), fails=trim(fails), rs=rs)


def main_scale(fam, count, seed, procs, nmin=2, nmax=4, K=5, cap=60, out=None):
    res = run_jobs(scale_one, [[fam, seed * 100003 + i, nmin, nmax, K, cap] for i in range(count)], procs, out)
    stats, fails = report_reduction(f"scale {fam}: {len(res)} instances ({nmin} to {nmax} cities), every level from "
                                    f"Phi_0 to 3 Phi_0", res)
    rs = sorted(r for x in res for r in x["rs"])
    print(f"  {stats['levels']} levels: one plane per passenger at {stats['rho1']} (all below the return bound B); "
          f"fewer at the others (all at B or above), where the fractional optimum was made exact and scaled to "
          f"(t, p) = (L, rho L), rho within 1e-6 of the solver's value at each and proved least by the duals in rationals "
          f"at {stats['certified']}: {stats['plans']} plans, r = t - p from {rs[0] if rs else '-'} to "
          f"{rs[-1] if rs else '-'} (median {rs[len(rs) // 2] if rs else '-'}); left out: {stats['too_large']} with "
          f"t > {cap}, {stats['not_exact']} not made exact. Each reduced plan is a thread configuration with the "
          f"same p and t at the same level")
    need(not fails, "the reduction fails on a scaled plan")


def random_state(I, r, p, rng):
    """A plan with r threads that is far from a configuration: return walks that may come back to a city, their
    flights dealt at random to the planes in a random order, every flight delayed at random; a thread waits back
    or forward between two of its flights. None if the draw is not a plan (a thread waits forward where no plane
    is on the ground)."""
    cities = list(range(1, I.n + 1))
    walks = []
    for k in range(r):
        w = [rng.choice(cities)]
        while rng.random() < 0.6 and len(w) < 5:
            w.append(rng.choice([x for x in cities if x != w[-1]]))
        walks.append(w)
    fl = {}
    for k, w in enumerate(walks):
        ys = [I.G] + w + [0]
        for i in range(len(ys) - 1):
            fl[(k, i)] = (ys[i], ys[i + 1])
    order = sorted(fl)
    rng.shuffle(order)
    blocks = [[] for _ in range(p)]
    for f in order:
        blocks[rng.randrange(p)].append(f)
    dep, legs = {}, []
    for blk in blocks:
        loc, clock, mine = 0, 0, []
        for f in blk + [None]:
            a = fl[f][0] if f is not None else I.G
            for (x, y) in hop(I, loc, a, rng.choice(cities)):
                mine.append((x, y, clock, clock + I.dur(x, y)))
                clock += I.dur(x, y)
            if f is not None:
                a, b = fl[f]
                dep[f] = clock + rng.choice([0, 0, 0, 1, 2, 4])
                mine.append((a, b, dep[f], dep[f] + I.dur(a, b)))
                loc, clock = b, dep[f] + I.dur(a, b)
        legs.append(mine)
    M = max(mine[-1][3] for mine in legs) + rng.randint(0, 1)
    Yf, Yw = plane_flow(I, legs, M)
    threads = []
    for k, w in enumerate(walks):
        P = thread_path(I, [(fl[(k, i)][0], fl[(k, i)][1], dep[(k, i)], dep[(k, i)] + I.dur(*fl[(k, i)]))
                            for i in range(len(w) + 1)], M)
        threads.append(drop_cycles(P))
    st = State(I, M, p, Yf, Yw, threads)
    try:
        st.check()
    except Failure:
        return None
    return st


def stress_one(job):
    seed, tries = job
    rng = random.Random(seed)
    I, _ = draw_inst(rng.choice(["chord", "map", "l1", "metric", "tree", "line"]), rng.randrange(10 ** 6), 2, 4, 4, costs=True)
    stats, fails = Counter(), []
    for _ in range(tries):
        r, p = rng.randint(1, 4), rng.randint(1, 4)
        st = random_state(I, r, p, rng)
        stats["draws"] += 1
        if st is None:
            continue
        stats["plans"] += 1
        stats["weird"] += 1
        stats["r%d" % r] += 1
        before = stats["straighten"]
        need(st.simulate()[1] <= st.M, "a drawn plan does not simulate")
        if reduce_state(I, st, stats, fails, "stress") is not None:
            stats["step3"] += stats["straighten"] - before > 1
    return dict(stats=dict(stats), fails=trim(fails))


def main_stress(count, seed, procs, tries=200):
    res = run_jobs(stress_one, [[seed * 100003 + i, tries] for i in range(count)], procs)
    stats, fails = report_reduction(f"stress: {count} instances (2 to 4 cities, six families), {tries} draws each of "
                                    f"walks that may come back to a city, flights dealt at random to 1 to 4 planes "
                                    f"and delayed at random, r = 1 to 4", res)
    print(f"  {stats['draws']} draws, {stats['plans']} of them plans (r = 1, 2, 3, 4: {stats['r1']}, {stats['r2']}, "
          f"{stats['r3']}, {stats['r4']}); Step 3 (a second pass of Steps 1 and 2) at {stats['step3']}")
    need(not fails, "the reduction fails on a drawn plan")


def ablate_one(job):
    seed, r = job
    I, rng = draw_inst("loose", seed, 2, 4, 4, costs=True)
    stats, fails = Counter(), []
    stats["direct"] += I.direct()
    for p in (1, 2, 3):
        t = p + r
        try:
            levels = flow_levels(I, t, p)
        except Unfinished:
            stats["unfinished"] += 1
            continue
        for (cost, M, routes, journeys) in levels:
            stats["plans"] += 1
            st = state_of_plan(I, M, routes, journeys, stats)
            reduce_state(I, st, stats, fails, "front")
            if find_config(I, r, p, M, cost) is None:
                stats["front_miss"] += 1
                fails.append(dict(tag="miss", why="no configuration within the level and the cost", d=I.d, db=I.db, D=I.D,
                                  c=I.c, p=p, M=M, r=r))
    return dict(stats=dict(stats), fails=fails, direct=I.direct())


def main_ablate(count, seed, procs):
    res = run_jobs(ablate_one, [[seed * 100003 + i, 2] for i in range(count)], procs)
    stats, fails = Counter(), []
    for x in res:
        stats.update(x["stats"])
        fails += x["fails"]
    red = [f for f in fails if f["tag"] not in ("miss", "exchange")]
    miss = [f for f in fails if f["tag"] == "miss"]
    print(f"ablate: {len(res)} tables of the family `loose` ((T) only; {stats['direct']} satisfy (AΔ)), r = 2, p = 1, 2, "
          f"3: {stats['plans']} least-cost plans on the fronts; the reduction fails on {len(red)} "
          f"({Counter(f['why'] for f in red).most_common(3)}); no configuration within the level and the cost at "
          f"{len(miss)} points")
    for f in (smallest(red), smallest(miss)):
        if f:
            print("  smallest:", f)
    need(all(f["tag"] == "exchange" for x in res if x["direct"] for f in x["fails"]), "a failure on a table with (AΔ)")


def least(I, r, p):
    """The least makespan of the flow model with t = p + r, searched from the bounds of Theorem 2.6."""
    work, seg, ret = GK.lower_bounds(I.d, I.db, I.D, p + r, p)
    M = max(work, seg)
    zero = Inst(I.d, I.db, I.D)
    while flow_solve(zero, p + r, p, M) is None:
        M += 1
    return M


EXAMPLES = {
    # Example 4.4 of guarantees.md: five cities, t = 4, p = 2
    "4.4": dict(d=[5, 3, 4, 1, 5], db=[1, 5, 2, 3, 3], c=[9, 0, 9, 9, 3],
                D=[[0, 4, 1, 4, 2], [4, 0, 3, 2, 2], [1, 3, 0, 3, 1], [4, 2, 3, 0, 4], [2, 2, 1, 4, 0]]),
    # Example 5.10 of the note
    "5.10": dict(d=[1, 3], db=[3, 1], D=[[0, 2], [2, 0]], c=[6, 1]),
}


def main_examples():
    e = EXAMPLES["4.4"]
    I = Inst(e["d"], e["db"], e["D"], e["c"])
    need(I.direct(), "Example 4.4: (AΔ)")
    # plane 1: 2 -> C_I twice (the last flights of the two threads), C_I -> 4 -> C_G, C_G -> 5; plane 2: 5 -> 2, C_G -> 2
    cfg = dict(routes=[(5, 2), (2,)], blocks=[[(0, 2), (1, 1), (0, 0)], [(0, 1), (1, 0)]], conn=[[4], []], plain=[])
    ev = evaluate(I, cfg)
    need(ev is not None and (ev["cost"], ev["makespan"]) == (15, 22), "Example 4.4: the configuration", ev and (ev["cost"], ev["makespan"]))
    need(simulate_config(I, cfg, ev) == (15, 22), "Example 4.4: simulated")
    got = find_config(I, 2, 2, 22, 15)
    need(got is not None and simulate_config(I, got) == (15, 22), "Example 4.4: the search at (15, 22)")
    need(flow_solve(I, 4, 2, 22)[0] == 15 and flow_solve(I, 4, 2, 21)[0] == 18, "Example 4.4: the flow model")
    need(flow_solve(Inst(I.d, I.db, GK.no_flights(5), I.c), 4, 2, 22)[0] == 18, "Example 4.4: without central flight")
    print("examples: Example 4.4 of guarantees.md (five cities, t = 4, p = 2): the point (15, 22) of the front is the "
          "thread configuration with the routes C_G, 5, 2, C_I and C_G, 2, C_I, one plane flying 2 -> C_I, 2 -> C_I "
          "and C_G -> 5, the other 5 -> 2 and C_G -> 2; simulated; the search finds a configuration there too; the flow "
          "model has least cost 15 at 22, 18 at 21, and 18 at 22 without central flight")
    # Example 4.3: the ends of two threads cannot be exchanged at a common city
    I = Inst([4, 5], [4, 3], [[0, 1], [1, 0]])
    cfg = dict(routes=[(1,), (2, 1)], blocks=[[(1, 2), (0, 1)], [(1, 1), (1, 0), (0, 0)]], conn=[[1], []], plain=[])
    need(least(I, 2, 2) == 24 and simulate_config(I, cfg) == (0, 24), "Example 4.3: the configuration")
    need(exchanges(I, cfg, 24) == [(False, True)], "Example 4.3: the exchange")
    print("examples: Example 4.3 (d = (4, 5), dbar = (4, 3), d_c = 1, t = 4, p = 2): least makespan 24, reached by the "
          "configuration with the routes C_G, 1, C_I and C_G, 2, 1, C_I; with the ends of the two threads exchanged at "
          "city 1, on the same planes, it has no timetable within 24")
    # Examples 4.4 to 4.7: the restricted families lose a least makespan
    for (label, d, db, D, r, p, M, flag, Mf) in (
            ("4.4", [1, 3], [2, 1], [[0, 3], [3, 0]], 2, 2, 9, "disjoint", 10),
            ("4.4", [1, 3], [2, 1], [[0, 3], [3, 0]], 2, 2, 9, "noflight", 10),
            ("4.5", [1, 3], [3, 1], [[0, 2], [2, 0]], 2, 3, 10, "nomix", 12),
            ("4.6", [1, 3], [3, 1], [[0, 2], [2, 0]], 2, 4, 8, "single", 10),
            ("4.7", [2, 6, 5], [10, 5, 8], [[0, 5, 3], [5, 0, 3], [3, 3, 0]], 2, 3, 28, "same", 29)):
        I = Inst(d, db, D)
        need(I.direct() and least(I, r, p) == M, "Example", label, "the least makespan")
        got = find_config(I, r, p, M)
        need(got is not None and simulate_config(I, got) == (0, M), "Example", label, "the configuration")
        need(all(find_config(I, r, p, m, flags=(flag,)) is None for m in range(M, Mf)), "Example", label, flag)
        sub = find_config(I, r, p, Mf, flags=(flag,))
        need(sub is not None and simulate_config(I, sub) == (0, Mf), "Example", label, flag, "at", Mf)
        print(f"examples: Example {label} (d = {d}, dbar = {db}, table {D}, t = {p + r}, p = {p}): least makespan {M}, "
              f"reached by a thread configuration; in the sub-family `{flag}` the least makespan is {Mf}")
    e = EXAMPLES["5.10"]
    I = Inst(e["d"], e["db"], e["D"], e["c"])
    for (r, p) in ((2, 1), (2, 2), (2, 3), (3, 2), (3, 3)):
        t = p + r
        ff = [(c, M) for c, M, _, _ in flow_levels(I, t, p)]
        if r == 2:
            bf = brute(I, r, p)[0]
            need(ff == bf, "Example 5.10: the front", r, p, ff, bf)
        for (c, M) in ff:
            got = find_config(I, r, p, M, c)
            need(got is not None and simulate_config(I, got) == (c, M), "Example 5.10: a point of the front", r, p, c, M)
        print(f"examples: Example 5.10 of the note with t = {t}, p = {p}: the front of all plans {ff} is the front of "
              f"the thread configurations (" + ("every configuration enumerated" if r == 2 else "a configuration "
              "found and simulated at each point") + ")", flush=True)


def main():
    a = sys.argv[1:]
    if not a:
        print(__doc__)
        return
    mode, a = a[0], a[1:]
    num = lambda xs: [int(x) for x in xs]  # noqa: E731
    if mode == "selftest":
        main_selftest(*num(a))
    elif mode in ("least", "fronts"):
        fn = main_least if mode == "least" else main_fronts
        out = a[10] if len(a) > 10 else None
        fn(a[0], *num(a[1:10]), out=out)
    elif mode == "normal":
        out = a[11] if len(a) > 11 else None
        main_normal(a[0], *num(a[1:11]), out=out)
    elif mode == "scale":
        out = a[8] if len(a) > 8 else None
        main_scale(a[0], *num(a[1:8]), out=out)
    elif mode == "stress":
        main_stress(*num(a))
    elif mode == "ablate":
        main_ablate(*num(a))
    elif mode == "examples":
        main_examples()
    else:
        print(__doc__)


if __name__ == "__main__":
    main()
