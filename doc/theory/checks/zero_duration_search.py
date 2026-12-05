#!/usr/bin/env python3
"""Thread configurations against an exhaustive search of plans, with flights of duration 0.

The flow model of flowplan.py is not a model of the plans when a flight between two different
locations lasts 0 (a flow may hold a closed part that no plane flies), so this script searches
the plans of Definition 1.2 of the note directly (lean/ZenoFront/Model/Plan.lean): every plane
flies a list of legs, a route from C_I at time 0 that ends in C_G; every leg carries at most one
passenger; the legs of a passenger, in some order, form a route from C_I at 0 to C_G. The cost
is that of the landings in cities, the makespan the latest end of a plane.

A *shape* is the p walks of the planes and, for every passenger, an ordered list of legs. All
the constraints on the departures are lower bounds (dep(next) >= dep(prev) + duration), so the
earliest schedule (a longest path) gives the least makespan of a shape, if no cycle is positive.
All costs are at least 1, so the plans of cost at most a budget have boundedly many legs and the
search over them is exhaustive. The thread configurations are enumerated (routes, blocks, cities
of the connections) and each is evaluated by a longest path. Standard library only.

For an instance, with F the front of the thread configurations and C its largest cost (that of
its fastest point), the script searches every plan of cost at most C - 1 + extra for a point
that no point of F weakly dominates. With extra = 0 this decides whether some plan is cheaper
than every thread configuration that is no slower; a plan faster than every configuration is
looked for only up to the cost C - 1 + extra.

usage: python3 zero_duration_search.py seed count n p r maxd zero|pos [extra]
    `count` random instances with n cities, durations in 0..maxd (central tables symmetric or
    not, half each), costs in 1..3, that satisfy the triangle inequality on all flights;
    `zero`: at least one flight of duration 0 between two different locations; `pos`: none
    (a control: Theorem 5.24(b) of the note says that no violation exists).
These are computations on samples: they check a statement and prove none.
"""
import itertools
import random
import sys

CI, CG = "I", "G"


def dur(net, a, b):
    d, db, dc = net
    if a == CI and isinstance(b, int):
        return d[b]
    if b == CI and isinstance(a, int):
        return d[a]
    if a == CG and isinstance(b, int):
        return db[b]
    if b == CG and isinstance(a, int):
        return db[a]
    if isinstance(a, int) and isinstance(b, int):
        return dc[a][b]
    return None


def locs(n):
    return [CI] + list(range(n)) + [CG]


def atri(net, n):
    L = locs(n)
    for a in L:
        for b in L:
            if a == b:
                continue
            tab = dur(net, a, b)
            if tab is None:
                continue
            for x in L:
                tax, txb = dur(net, a, x), dur(net, x, b)
                if tax is None or txb is None:
                    continue
                if tab > tax + txb:
                    return False
    return True


def hub2(net, n):
    """(T): the triangles through either hub."""
    d, db, dc = net
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            if d[j] > d[i] + dc[i][j] or d[i] > dc[i][j] + d[j]:
                return False
            if db[j] > db[i] + dc[i][j] or db[i] > dc[i][j] + db[j]:
                return False
    return True


def positive(net, n):
    L = locs(n)
    return all(dur(net, a, b) != 0 for a in L for b in L if a != b)


# ---------------------------------------------------------------- longest path

def earliest(nnodes, arcs, src_nodes):
    """Largest potentials: x[v] >= x[u] + w for arcs (u, v, w); x >= 0 at src_nodes.
    Returns None if a positive cycle is reachable."""
    NEG = -10**9
    x = [NEG] * nnodes
    for s in src_nodes:
        x[s] = 0
    for _ in range(nnodes + 1):
        ch = False
        for (u, v, w) in arcs:
            if x[u] > NEG and x[u] + w > x[v]:
                x[v] = x[u] + w
                ch = True
        if not ch:
            return x
    return None


# ---------------------------------------------------------------- thread configurations

def all_routes(n):
    out = []
    for k in range(1, n + 1):
        out.extend(itertools.permutations(range(n), k))
    return out


def cuts(seq, p):
    """All ways to cut seq into p consecutive pieces."""
    m = len(seq)
    for bars in itertools.combinations_with_replacement(range(m + 1), p - 1):
        prev = 0
        out = []
        for b in bars:
            out.append(seq[prev:b])
            prev = b
        out.append(seq[prev:])
        yield out


def thread_points(net, c, n, p, r, forbid_cc=False):
    """All points (cost, makespan) of the valid thread configurations with a timetable.
    Returns a dict point -> one configuration. `forbid_cc`: leave out the configurations in
    which a plane flies from a city to another city between two flights of the routes."""
    d, db, dc = net
    pts = {}
    routes = all_routes(n)
    for R in itertools.combinations_with_replacement(routes, r):
        flights = [(k, i) for k in range(r) for i in range(len(R[k]) + 1)]

        def dest(f):
            k, i = f
            return R[k][i] if i < len(R[k]) else CI

        def orig(f):
            k, i = f
            return CG if i == 0 else R[k][i - 1]

        idx = {f: j + 1 for j, f in enumerate(flights)}  # node 0 = source
        ln = {f: dur(net, orig(f), dest(f)) for f in flights}
        tharcs = [(idx[(k, i + 1)], idx[(k, i)], -ln[(k, i)]) for k in range(r) for i in range(len(R[k]))]
        seen_blocks = set()
        for perm in itertools.permutations(flights):
            for B in cuts(perm, p):
                key = tuple(sorted(B))
                if key in seen_blocks:
                    continue
                seen_blocks.add(key)
                # the ways: (plane, a, b)
                arcs = list(tharcs)
                ends = []  # per plane: (node, delta, loc)
                conn = []  # connection ways: list of (kind, plane, pos)
                cost0 = 0
                ok = True
                wayarcs = []  # (u, v, base weight, conn index or None)
                for k, blk in enumerate(B):
                    a, u, delta = CI, 0, 0
                    for f in blk:
                        b = orig(f)
                        v = idx[f]
                        if a == b:
                            wayarcs.append((u, v, delta, None))
                        elif a == CI and b == CG:
                            wayarcs.append((u, v, delta, len(conn)))
                            conn.append(1)
                        else:
                            h = dur(net, a, b)
                            if forbid_cc and isinstance(a, int) and isinstance(b, int):
                                ok = False
                            wayarcs.append((u, v, delta + h, None))
                            if isinstance(b, int):
                                cost0 += c[b]
                        if isinstance(dest(f), int):
                            cost0 += c[dest(f)]
                        a, u, delta = dest(f), v, ln[f]
                    # to C_G
                    if a == CG:
                        ends.append((u, delta, None))
                    elif a == CI:
                        ends.append((u, delta, len(conn)))
                        conn.append(1)
                    else:
                        ends.append((u, delta + dur(net, a, CG), None))
                if not ok:
                    continue
                for zs in itertools.product(range(n), repeat=len(conn)):
                    cost = cost0 + sum(c[z] for z in zs)
                    A = list(tharcs)
                    for (u, v, w, ci_) in wayarcs:
                        A.append((u, v, w + (d[zs[ci_]] + db[zs[ci_]] if ci_ is not None else 0)))
                    x = earliest(len(flights) + 1, A, [0])
                    if x is None:
                        continue
                    mk = 0
                    for (u, delta, ci_) in ends:
                        mk = max(mk, x[u] + delta + (d[zs[ci_]] + db[zs[ci_]] if ci_ is not None else 0))
                    pt = (cost, mk)
                    if pt not in pts:
                        pts[pt] = (R, B, zs)
    return pts


def pareto(points):
    pts = sorted(set(points))
    out = []
    best = None
    for (cst, mk) in pts:
        if best is None or mk < best:
            out.append((cst, mk))
            best = mk
    return out


# ---------------------------------------------------------------- plans

def walks(net, c, n, budget):
    """All walks C_I -> C_G of flights (no flight from a location to itself), of landing cost
    at most budget: list of (cost, duration, tuple of locations)."""
    out = []

    def rec(path, cost, tm):
        a = path[-1]
        if a == CG and len(path) > 1:
            out.append((cost, tm, tuple(path)))
        for b in locs(n):
            if b == a:
                continue
            h = dur(net, a, b)
            if h is None:
                continue
            nc = cost + (c[b] if isinstance(b, int) else 0)
            if nc > budget:
                continue
            # a hub is entered from a city only, so the recursion is bounded by the budget
            path.append(b)
            rec(path, nc, tm + h)
            path.pop()

    rec([CI], 0, 0)
    return out


def best_plan_below(net, c, n, p, t, budget, tthr, want_all=False):
    """Search the plans of cost <= budget for a point (C, mk) with mk < tthr(C).
    Returns the list of violations found (stops at the first unless want_all), and the Pareto
    set of all plan points found with cost <= budget."""
    W = walks(net, c, n, budget)
    W.sort(key=lambda w: (w[0], w[1], str(w[2])))
    viol = []
    planpts = set()
    for combo in itertools.combinations_with_replacement(range(len(W)), p):
        cost = sum(W[i][0] for i in combo)
        if cost > budget:
            continue
        lb = max(W[i][1] for i in combo)
        # legs
        legs = []  # (src, dst, dur)
        planearcs = []
        lastleg = []
        for i in combo:
            path = W[i][2]
            prev = None
            for j in range(len(path) - 1):
                legs.append((path[j], path[j + 1], dur(net, path[j], path[j + 1])))
                me = len(legs) - 1
                if prev is not None:
                    planearcs.append((prev + 1, me + 1, legs[prev][2]))
                else:
                    planearcs.append((0, me + 1, 0))
                prev = me
            lastleg.append(prev)
        nl = len(legs)
        if sum(1 for l in legs if l[0] == CI) < t or sum(1 for l in legs if l[1] == CG) < t:
            continue
        bysrc = {}
        for j, l in enumerate(legs):
            bysrc.setdefault(l[0], []).append(j)
        limit = tthr(cost)
        best = [None]

        def finish(paxarcs):
            x = earliest(nl + 1, planearcs + paxarcs, [0])
            if x is None:
                return
            mk = max(x[j + 1] + legs[j][2] for j in lastleg)
            if best[0] is None or mk < best[0]:
                best[0] = mk

        used = [False] * nl

        def pax(q, minfirst, paxarcs):
            if q == t:
                finish(paxarcs)
                return
            for j in bysrc.get(CI, []):
                if j < minfirst or used[j]:
                    continue
                used[j] = True
                ext(q, j, j, {CI, legs[j][1]}, paxarcs)
                used[j] = False

        def ext(q, first, j, visited, paxarcs):
            a = legs[j][1]
            if a == CG:
                pax(q + 1, first + 1, paxarcs)
                return
            for j2 in bysrc.get(a, []):
                if used[j2] or legs[j2][1] in visited:
                    continue
                used[j2] = True
                visited.add(legs[j2][1])
                ext(q, first, j2, visited, paxarcs + [(j + 1, j2 + 1, legs[j][2])])
                visited.discard(legs[j2][1])
                used[j2] = False

        pax(0, 0, [])
        if best[0] is not None:
            planpts.add((cost, best[0]))
            if best[0] < limit:
                viol.append((cost, best[0], [W[i][2] for i in combo]))
                if not want_all:
                    return viol, pareto(planpts)
    return viol, pareto(planpts)


def check_instance(net, c, n, p, r, extra=0, verbose=False):
    t = p + r
    tp = thread_points(net, c, n, p, r)
    front = pareto(tp.keys())
    if not front:
        return ("nothreads", None, None)
    cfast = front[-1][0]

    def tthr(C):
        m = 10**9
        for (cst, mk) in front:
            if cst <= C:
                m = min(m, mk)
        return m

    budget = cfast - 1 + extra
    viol, planfront = best_plan_below(net, c, n, p, t, budget, tthr)
    return (viol, front, planfront)


def rand_instance(rng, n, maxd, zero_required=True, need="atri"):
    while True:
        d = [rng.randint(0, maxd) for _ in range(n)]
        db = [rng.randint(0, maxd) for _ in range(n)]
        sym = rng.random() < 0.5
        dc = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if i < j:
                    dc[i][j] = rng.randint(0, maxd)
                    dc[j][i] = dc[i][j] if sym else rng.randint(0, maxd)
        net = (d, db, dc)
        if need == "atri" and not atri(net, n):
            continue
        if zero_required and positive(net, n):
            continue
        if not zero_required and not positive(net, n):
            continue
        c = [rng.randint(1, 3) for _ in range(n)]
        return net, c


if __name__ == "__main__":
    seed = int(sys.argv[1])
    count = int(sys.argv[2])
    n = int(sys.argv[3])
    p = int(sys.argv[4])
    r = int(sys.argv[5])
    maxd = int(sys.argv[6])
    zero = sys.argv[7] == "zero"
    extra = int(sys.argv[8]) if len(sys.argv) > 8 else 0
    rng = random.Random(seed)
    nviol = 0
    neq = 0
    for it in range(count):
        net, c = rand_instance(rng, n, maxd, zero_required=zero)
        viol, front, planfront = check_instance(net, c, n, p, r, extra=extra)
        if viol == "nothreads":
            print("NOTHREADS", net, c, flush=True)
            continue
        if viol:
            nviol += 1
            print("VIOLATION", "net", net, "c", c, "n p r", n, p, r, "threads", front, "plan", viol[0], flush=True)
        else:
            neq += 1
    print(f"done seed={seed} n={n} p={p} r={r} maxd={maxd} zero={zero} extra={extra}: {count} instances, {nviol} violations, {neq} without", flush=True)
