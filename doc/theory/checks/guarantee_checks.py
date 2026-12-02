"""Numerical checks of doc/theory/guarantees.md: what is exact and what is bracketed for every instance, by (n, p, t).

The oracle is the flow model of flowplan.py (CP-SAT, one worker per solve): F(M), the least cost of a feasible plan of
makespan at most M, for any central table; with an empty table it is F_NS(M), the least cost of a plan without central
flights. Every plan of the model is decomposed and simulated by flowplan.simulate. These are computations on samples,
not proofs.

usage (from doc/theory/checks; `procs` processes, default 2; needs ortools except `sched`):
  python3 guarantee_checks.py sched
      the scheduling value C*(r, p; a, b) (r jobs of length a and r of length b on p machines) by a dynamic programme
      against its closed forms and bounds (Lemma 2.4), for a, b <= 7, p <= 5, r <= 3p.
  python3 guarantee_checks.py onecity <count> <seed> [procs]
      one city (Lemma 2.3, Proposition 2.5): random role configurations at one city, a schedule whose template value is
      the largest role load, built by the sorted matching; the least makespan of the flow model against
      w + 2 C*(t - p, p; d, dbar), and the template of an optimal configuration simulated.
  python3 guarantee_checks.py fastest <family> <count> <seed> [procs]
      Theorem 2.6: the lower bounds (work, segments, and the return bound of Theorem 7.2 when t > p) <= least makespan
      <= least makespan without central flights <= the one-city closed form, for p <= 4 and p <= t <= 3p; the search
      for the least makespan starts at the bound of Proposition 3.7(b) of the note; where the bracket closes; the
      ratios by t / p.
  python3 guarantee_checks.py exact <family> <count> <seed> [procs]
      Theorem 3.1 (t = p: F(M) = t gamma_w(M) at every level) and Theorem 3.2 (p divides t: the fastest point).
  python3 guarantee_checks.py envelope <family> <count> <seed> [procs [cmin]]
      costs drawn from cmin (default 0) to 9. Theorem 4.1 (min(F_NS, C_x) <= F <= F_NS at every level), Corollary 4.2 (the cheapest point) and Proposition 4.3
      (the closed-form envelopes and the stretch), on instances with costs.
  python3 guarantee_checks.py more <family> <count> <seed> [procs]
      Proposition 7.3 on random routes, crossing cities and costs (chain plans simulated), and Corollary 4.2 with one
      cheapest city (M_cheap = w_z + 2 C*). With the family hside (the least table that (H) allows, which violates
      (T) in general): Theorem 3.1 and the bracket of Theorem 2.6 under (H) alone.
  python3 guarantee_checks.py divisible <family> <count> <seed> [procs]
      Example 4.4: when p divides t, (t, p) = (4, 2), (6, 3), (6, 2), (8, 4), how often does the front of all plans
      differ from the front without central flights? Instances with costs 0..9.
  python3 guarantee_checks.py divisiblelp <family> <count> <seed>
      the same question in the fractional relaxation (GLOP), which sees it at every multiple of (t, p) at once: the
      least landing cost of a fractional plan with one unit of planes and q = 2, 3 units of passengers, with and
      without central flights, at every level from (2q - 1) Phi_0 to the level where the cost is least; instances
      with 2 to 5 cities, costs drawn from 0, 1, 1, 2, 3, 5, 9. A strict gap gives, multiplied by a denominator, an
      integer instance with p | t where central flights pay; the first gap of each instance is confirmed by CP-SAT.
  python3 guarantee_checks.py rung <family> <count> <seed> [procs]
      t = p + 1 (section 7): B <= least makespan <= B_p, with equality when a best return route has at most p flights;
      the chain plan of Proposition 7.3 built and simulated; the least makespan against the least run configuration
      (Theorem 7.7), p <= 5.
  python3 guarantee_checks.py rungfronts <family> <count> <seed> [procs]
      t = p + 1 with costs: the front of all plans against the front of the run configurations (Theorem 7.7), p <= 4.
  python3 guarantee_checks.py rungbig <family> <count> <seed> [procs]
      t = p + 1 with p = n + 1, 10, 20 and 40 planes: the least makespan is B (Corollary 7.4); and the fractional
      relaxation (general_checks.frac_planes, GLOP): one plane per passenger below B, fewer at B.
  python3 guarantee_checks.py examples
      the instances named in the paper.
  python3 guarantee_checks.py solver <zeno> <families> <count> <seed>
      section 6: what the solver reports and certifies today. `zeno front --threads 1 --refine-seconds 10` on <count>
      instances of each family of the comma-separated list, with costs 1..9, for ten cells (t, p): the achieved
      points against the front of the flow model (for p = 1, against `zeno front --no-handover`, exact by Corollary
      5.18 of the note) and against the front without central flights, and what its report says is certified. One
      process; the counts of certified gaps depend on the time limit of the solver's refinement.

Families. Under (AΔ), crossed, every flight at least 1 (general_checks.draw_family): line, l1, metric, tree, chord, and
map (points of the plane, rounded Euclidean distances closed by shortest paths). Under (T) alone: tight (hub durations
drawn independently, the least central table that (T) allows, at least 1) and loose (the same plus a random excess on
every central flight); these may be aligned. Under (H) alone: hside (mode `more` only). The last argument `procs` does
not change a result. Every mode but `fastest` and `more hside` starts its search for the least makespan at the lower
bound of Theorem 2.6; those two start at the bound of Proposition 3.7(b) of the note.
"""
import itertools
import math
import random
import sys

import flowplan as FP
import general_checks as GC

INF = 10 ** 9


def need(ok, *what):
    if not ok:
        raise AssertionError(" ".join(str(x) for x in what))


# ---------------------------------------------------------------------------------------------------------------------
# Instances
# ---------------------------------------------------------------------------------------------------------------------

def map_inst(rng, n, K):
    """Points of the plane, rounded Euclidean distances (at least 1) closed by shortest paths; no hub-hub flight."""
    while True:
        pts = [(rng.uniform(0, K), rng.uniform(0, K)) for _ in range(n + 2)]
        N = n + 2
        W = [[0 if i == j else max(1, round(math.dist(pts[i], pts[j]))) for j in range(N)] for i in range(N)]
        W[0][N - 1] = W[N - 1][0] = 10 ** 6
        for k in range(N):
            for i in range(N):
                for j in range(N):
                    W[i][j] = min(W[i][j], W[i][k] + W[k][j])
        inst = GC.from_metric(W, n, 0, 0)
        if GC.RC.crossed_pairs(inst["d"], inst["db"]) and GC.RC.atri_sym(inst["d"], inst["db"], inst["D"]):
            return inst


def hubs_inst(rng, n, K, loose):
    d = [rng.randint(1, K) for _ in range(n)]
    db = [rng.randint(1, K) for _ in range(n)]
    D = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            D[i][j] = D[j][i] = max(1, abs(d[i] - d[j]), abs(db[i] - db[j])) + (rng.randint(0, K) if loose else 0)
    return dict(d=d, db=db, D=D)


def hside_inst(rng, n, K):
    """Hub durations drawn independently, the least central table that (H) allows, at least 1: (H) holds, and (T)
    fails as soon as two cities have |dbar_i - dbar_j| > max(|d_i - d_j|, 1)."""
    d = [rng.randint(1, K) for _ in range(n)]
    db = [rng.randint(1, K) for _ in range(n)]
    D = [[0 if i == j else max(1, abs(d[i] - d[j])) for j in range(n)] for i in range(n)]
    return dict(d=d, db=db, D=D)


def draw(fam, rng, nmin, nmax, K):
    if fam == "map":
        x = map_inst(rng, rng.randint(nmin, nmax), 2 * K)
    elif fam in ("tight", "loose"):
        x = hubs_inst(rng, rng.randint(nmin, nmax), K, fam == "loose")
    elif fam == "hside":
        x = hside_inst(rng, rng.randint(nmin, nmax), K)
    else:
        x = GC.draw_family(fam, rng, nmin, nmax, K)
    d, db, D = list(x["d"]), list(x["db"]), [list(r) for r in x["D"]]
    need(fam == "hside" or hub_triangles(d, db, D), "(T) fails", d, db, D)
    return d, db, D


def hub_triangles(d, db, D):
    n = len(d)
    return all(D[i][j] >= max(abs(d[i] - d[j]), abs(db[i] - db[j])) for i in range(n) for j in range(n) if i != j)


def crossed_pairs(d, db):
    n = len(d)
    return [(x, y) for x in range(n) for y in range(n) if d[x] < d[y] and db[y] < db[x]]


def distances(d, db, D):
    """Shortest routes between the locations 0 = C_I, 1..n, n + 1 = C_G."""
    n = len(d)
    N = n + 2
    dur = FP.durations(d, db, D)
    W = [[0 if a == b else (dur(a, b) if dur(a, b) is not None else INF) for b in range(N)] for a in range(N)]
    for k in range(N):
        for a in range(N):
            for b in range(N):
                W[a][b] = min(W[a][b], W[a][k] + W[k][b])
    return W


def phi0(d, db):
    return min(a + b for a, b in zip(d, db))


# ---------------------------------------------------------------------------------------------------------------------
# The scheduling value C* (Definition 2.2, Lemma 2.4)
# ---------------------------------------------------------------------------------------------------------------------

def cstar(r, p, a, b, witness=False):
    """Least max_k (a x_k + b y_k) over x, y in N^p with sum x = sum y = r (a dynamic programme over the planes)."""
    if r == 0:
        return (0, [(0, 0)] * p) if witness else 0
    for C in sorted({a * x + b * y for x in range(r + 1) for y in range(r + 1)}):
        pats = [(x, y) for x in range(r + 1) for y in range(r + 1) if a * x + b * y <= C]
        pats = [q for q in pats if not any(o != q and o[0] >= q[0] and o[1] >= q[1] for o in pats)]
        reach = [{(0, 0): None}]
        for _ in range(p):
            nxt = {}
            for (X, Y) in reach[-1]:
                for (x, y) in pats:
                    key = (min(r, X + x), min(r, Y + y))
                    if key not in nxt:
                        nxt[key] = ((X, Y), (min(x, r - X), min(y, r - Y)))
            reach.append(nxt)
        if (r, r) in reach[-1]:
            if not witness:
                return C
            out, key = [], (r, r)
            for layer in reversed(reach[1:]):
                key, pat = layer[key]
                out.append(pat)
            return C, out
    raise AssertionError("cstar")


def cstar_bounds(r, p, a, b):
    """Lemma 2.4(d): max(beta ceil(r/p), ceil(r w / p)) <= C* <=
    min(w ceil(r/p), max(beta ceil(r/p), floor((r w + (p - 1) alpha) / p)))."""
    al, be, w = min(a, b), max(a, b), a + b
    return (max(be * math.ceil(r / p), math.ceil(r * w / p)),
            min(w * math.ceil(r / p), max(be * math.ceil(r / p), (r * w + (p - 1) * al) // p)))


def cstar_few(r, p, a, b):
    """Lemma 2.4(c), 1 <= r < p: min(alpha + beta, max(beta, alpha ceil(r / (p - r))))."""
    al, be = min(a, b), max(a, b)
    return min(al + be, max(be, al * math.ceil(r / (p - r))))


def main_sched():
    n = exact_hi = exact_lo = 0
    for a in range(0, 8):
        for b in range(0, 8):
            if a + b == 0:
                continue
            for p in range(1, 6):
                for r in range(0, 3 * p + 1):
                    C = cstar(r, p, a, b)
                    need(C == cstar(r, p, b, a), "C* is not symmetric")
                    lo, hi = cstar_bounds(r, p, a, b)
                    need(lo <= C <= hi, "Lemma 2.4(d)", a, b, p, r, lo, C, hi)
                    n += 1
                    exact_hi += C == hi
                    exact_lo += C == lo
                    if r % p == 0:
                        need(C == (r // p) * (a + b), "Lemma 2.4(b)", a, b, p, r)
                    if 1 <= r < p:
                        need(C == cstar_few(r, p, a, b), "Lemma 2.4(c)", a, b, p, r, C)
                    if a == b:
                        need(C == a * math.ceil(2 * r / p), "symmetric city", a, p, r)
                    if r >= 1:
                        _, wit = cstar(r, p, a, b, witness=True)
                        need(sum(x for x, _ in wit) == r and sum(y for _, y in wit) == r
                             and max(a * x + b * y for x, y in wit) == C, "witness", a, b, p, r)
    need(cstar(3, 2, 4, 6) == 16 and cstar_bounds(3, 2, 4, 6) == (15, 17), "the example of Lemma 2.4")
    print(f"sched: C* against Lemma 2.4 on {n} cases (a, b <= 7, p <= 5, r <= 3p): closed forms (b), (c) and the "
          f"bounds (d) hold; C* is the lower bound of (d) on {exact_lo} and the upper bound on {exact_hi}; "
          f"C*(3, 2; 4, 6) = 16 lies strictly between them (15 and 17)")


# ---------------------------------------------------------------------------------------------------------------------
# One city (Lemma 2.3, Proposition 2.5)
# ---------------------------------------------------------------------------------------------------------------------

def one_city_schedule(a, b, drops, picks):
    """The sorted matching of Lemma 2.3 for a role configuration at one city (d = a, dbar = b): drops[k], picks[k] the
    numbers of drop-offs and pick-ups of plane k. Returns mate: (v, l) -> (u, j), drop-off slots by increasing
    a j, pick-up slots by increasing deadline (decreasing number of later pick-ups, weighted by b)."""
    dslots = sorted(((a * j, u, j) for u, D in enumerate(drops) for j in range(D)))
    pslots = sorted(((-b * (P - 1 - l), v, l) for v, P in enumerate(picks) for l in range(P)))
    need(len(dslots) == len(pslots), "balance")
    return {(v, l): (u, j) for (_, u, j), (_, v, l) in zip(dslots, pslots)}


def one_city_plan(a, b, cfg):
    """The template (Lemma 5.5 of the note) of the configuration cfg = [(drops, forward crossings, picks)] at one city,
    scheduled by the sorted matching, as routes and journeys for flowplan.simulate."""
    drops = [x[0] for x in cfg]
    picks = [x[2] for x in cfg]
    mate = one_city_schedule(a, b, drops, picks)
    routes, journeys, release, first_leg = [], [], {}, {}
    for k, (D, m, P) in enumerate(cfg):
        legs, tau = [], 0
        for j in range(D):
            first_leg[(k, j)] = len(legs)
            legs += [(0, 1, tau, tau + a), (1, 0, tau + a, tau + 2 * a)]
            release[(k, j)] = tau + a
            tau += 2 * a
        for i in range(m):
            journeys.append([(k, len(legs)), (k, len(legs) + 1)])
            legs += [(0, 1, tau, tau + a), (1, 2, tau + a, tau + a + b)]
            tau += a + b
            if i < m - 1:
                legs += [(2, 1, tau, tau + b), (1, 0, tau + b, tau + b + a)]
                tau += a + b
        routes.append(legs)
    # pick-ups, once every release time is known
    for k, (D, m, P) in enumerate(cfg):
        legs = routes[k]
        tau = legs[-1][3] if legs else 0
        for l in range(P):
            u, j = mate[(k, l)]
            leave = max(tau + b, release[(u, j)])
            journeys.append([(u, first_leg[(u, j)]), (k, len(legs) + 1)])
            legs += [(2, 1, tau, tau + b), (1, 2, leave, leave + b)]
            tau = leave + b
    return routes, journeys


def onecity_one(seed):
    rng = random.Random(seed)
    a, b = rng.randint(1, 6), rng.randint(1, 6)
    out = dict(configs=0, plans=0)
    # (i) random role configurations at one city: the template value is the largest role load (Lemma 2.3)
    for _ in range(40):
        p = rng.randint(1, 6)
        N = rng.randint(0, 8)
        drops, picks = [0] * p, [0] * p
        for _ in range(N):
            drops[rng.randrange(p)] += 1
            picks[rng.randrange(p)] += 1
        cfg = [(drops[k], rng.randint(1, 3), picks[k]) for k in range(p)]
        load = max((2 * m - 1) * (a + b) + 2 * a * D + 2 * b * P for D, m, P in cfg)
        t = sum(m for _, m, _ in cfg) + N
        routes, journeys = one_city_plan(a, b, cfg)
        cost, mk = FP.simulate([a], [b], [1], [[0]], t, p, routes, journeys)
        need(mk == load and cost == 2 * t - p, "Lemma 2.3: template value", a, b, cfg, mk, load)
        out["configs"] += 1
    # (ii) the least makespan of the one-city instance against w + 2 C* (Proposition 2.5)
    for p in range(1, 5):
        for t in range(p, 3 * p + 1):
            r = t - p
            C, wit = cstar(r, p, a, b, witness=True)
            M = a + b + 2 * C
            need(FP._solve_cpsat([a], [b], [0], [[0]], t, p, M - 1, 300, workers=1) is None, "Prop 2.5: a faster plan", a, b, t, p)
            got = FP._solve_cpsat([a], [b], [0], [[0]], t, p, M, 300, workers=1)
            need(got is not None and FP.simulate([a], [b], [0], [[0]], t, p, got[1], got[2])[1] <= M, "Prop 2.5: no plan", a, b, t, p)
            cfg = [(x - min(x, y), min(x, y) + 1, y - min(x, y)) for x, y in wit]
            routes, journeys = one_city_plan(a, b, cfg)
            need(FP.simulate([a], [b], [0], [[0]], t, p, routes, journeys) == (0, M), "Prop 2.5: template", a, b, t, p)
            out["plans"] += 1
    return out


def main_onecity(count, seed, procs):
    res = pool_map(onecity_one, [seed * 100003 + i for i in range(count)], procs)
    print(f"onecity: {sum(x['configs'] for x in res)} role configurations at one city scheduled at their largest role "
          f"load (Lemma 2.3, simulated); {sum(x['plans'] for x in res)} (city, t, p) with p <= 4, t <= 3p: least makespan "
          f"of the flow model = w + 2 C*, and the template of an optimal configuration simulated (Proposition 2.5)")


# ---------------------------------------------------------------------------------------------------------------------
# Oracles
# ---------------------------------------------------------------------------------------------------------------------

def solve(d, db, c, D, t, p, M, limit=600):
    """(cost, routes, journeys) of a least-cost plan of makespan at most M, simulated; None if there is none."""
    r = FP._solve_cpsat(d, db, c, D, t, p, M, limit, workers=1)
    if r is not None:
        cost, mk = FP.simulate(d, db, c, D, t, p, r[1], r[2])
        need(cost == r[0] and mk <= M, "the flow model's plan does not simulate")
    return r


def least_makespan(d, db, D, t, p, lo, limit=600):
    M = lo
    zero = [0] * len(d)
    while solve(d, db, zero, D, t, p, M, limit) is None:
        M += 1
    return M


def no_flights(n):
    return [[0] * n for _ in range(n)]


def pool_map(fn, jobs, procs):
    if procs <= 1:
        return [fn(j) for j in jobs]
    from multiprocessing import Pool
    with Pool(procs) as pool:
        return pool.map(fn, jobs, chunksize=1)


# ---------------------------------------------------------------------------------------------------------------------
# The return graph (section 7)
# ---------------------------------------------------------------------------------------------------------------------

def return_arcs(d, db, D):
    """omega(a -> b) = dist(C_I, a) + dur(a, b) + dist(b, C_G) for the flights a -> b with a != C_I and b != C_G,
    locations 'G', 0..n-1, 'I'. Under (AΔ): Phi_0 + 2 dbar_y, d_y + d_c(y, x) + dbar_x, 2 d_y + Phi_0."""
    n = len(d)
    W = distances(d, db, D)
    G = n + 1
    arcs = {}
    for y in range(n):
        arcs[("G", y)] = W[0][G] + db[y] + W[y + 1][G]
        arcs[(y, "I")] = W[0][y + 1] + d[y] + W[0][G]
        for x in range(n):
            if x != y and D[y][x] > 0:
                arcs[(y, x)] = W[0][y + 1] + D[y][x] + W[x + 1][G]
    return arcs


def bottleneck(d, db, D, q=None):
    """(B_q, a route): the least, over the return routes with at most q flights (any number if q is None), of the
    largest omega; the route is the list of its cities, without repetition. A dynamic programme over the walks with
    a given number of flights; a walk that repeats a city is shortened, which does not raise its largest omega."""
    n = len(d)
    arcs = return_arcs(d, db, D)
    best, route = INF, None
    cur = {"G": (0, [])}
    for _ in range(q if q is not None else n + 1):
        nxt = {}
        for (a, b), w in arcs.items():
            if a in cur:
                v = max(cur[a][0], w)
                if b == "I":
                    if v < best:
                        best, route = v, cur[a][1]
                elif v < nxt.get(b, (INF, None))[0]:
                    nxt[b] = (v, cur[a][1] + [b])
        cur = nxt
    simple = []
    for y in route or []:
        if y in simple:
            simple = simple[:simple.index(y)]
        simple.append(y)
    if route is not None:
        ys = ["G"] + simple + ["I"]
        need(max(arcs[(ys[i], ys[i + 1])] for i in range(len(ys) - 1)) <= best, "bottleneck: the shortened route")
    return best, (simple if route is not None else None)


def chain_plan(d, db, D, route, p, z1, zq, x):
    """The chain plan of Proposition 7.3 on the return route `route` (cities), with crossings at z1, zq and x."""
    q = len(route) + 1
    G = len(d) + 1
    need(2 <= q <= p, "chain plan: 2 <= q <= p")
    routes, journeys = [], []
    y = [None] + [v + 1 for v in route]  # y[1..q-1], locations
    w = lambda v: d[v] + db[v]  # noqa: E731
    # plane 1
    t0 = w(z1)
    routes.append([(0, z1 + 1, 0, d[z1]), (z1 + 1, G, d[z1], t0), (G, y[1], t0, t0 + db[route[0]]),
                   (y[1], G, t0 + db[route[0]], t0 + 2 * db[route[0]])])
    journeys.append([(0, 0), (0, 1)])
    # planes 2..q-1
    for i in range(2, q):
        a, b = route[i - 2], route[i - 1]
        t1 = d[a] + D[a][b]
        routes.append([(0, a + 1, 0, d[a]), (a + 1, b + 1, d[a], t1), (b + 1, G, t1, t1 + db[b])])
    # plane q
    a = route[-1]
    routes.append([(0, a + 1, 0, d[a]), (a + 1, 0, d[a], 2 * d[a]), (0, zq + 1, 2 * d[a], 2 * d[a] + d[zq]),
                   (zq + 1, G, 2 * d[a] + d[zq], 2 * d[a] + w(zq))])
    journeys.append([(q - 1, 2), (q - 1, 3)])
    # the passenger left at y_i by plane i + 1 and taken by plane i (planes numbered from 1)
    for i in range(1, q):
        journeys.append([(i, 0), (i - 1, 3 if i == 1 else 2)])
    for k in range(q, p):
        routes.append([(0, x + 1, 0, d[x]), (x + 1, G, d[x], w(x))])
        journeys.append([(k, 0), (k, 1)])
    return routes, journeys


def set_lists(items):
    """Every way to split a list into unordered blocks, each block an ordered list."""
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for part in set_lists(rest):
        yield [[first]] + part
        for bi, blk in enumerate(part):
            for pos in range(len(blk) + 1):
                yield part[:bi] + [blk[:pos] + [first] + blk[pos:]] + part[bi + 1:]


def run_config(d, db, D, c, route, blocks, wa, wb):
    """A run configuration (Definition 7.5): the return route G, route..., I, whose flight i goes from ys[i] to
    ys[i + 1]; blocks = for each plane that flies flights of the route, their list in the order it flies them. wa is
    the crossing weight of a connection from C_I to C_G, wb likewise (the two that a configuration can have: before
    the flight out of C_G and after the flight into C_I; if one connection joins the two, both are wa). Returns
    (least makespan of a timetable, or None if there is none; cost of the landings but the connections' and the
    plain planes'; number of connections C_I -> C_G before the flight out of C_G; number after the flight into C_I).
    The timetable is a system of difference constraints, solved as a longest path."""
    q = len(route) + 1
    ys = ["G"] + list(route) + ["I"]

    def length(i):
        a, b = ys[i], ys[i + 1]
        return db[b] if a == "G" else (d[a] if b == "I" else D[a][b])

    ell = [length(i) for i in range(q)]
    S, T = q, q + 1
    edges = [(i + 1, i, -ell[i]) for i in range(q - 1)]  # dep_{i+1} <= dep_i + ell_i
    base = na = nb = 0
    for blk in blocks:
        here, prev = "I", None
        for i in blk:
            a, b = ys[i], ys[i + 1]
            if a == "G":
                if here == "I":
                    w = wa
                    na += 1
                else:
                    w = db[here]
            elif here == a:
                w = 0
            elif here == "I":
                w = d[a]
                base += c[a]
            else:
                if D[here][a] <= 0:
                    return None, 0, 0, 0
                w = D[here][a]
                base += c[a]
            edges.append((S, i, w) if prev is None else (prev, i, ell[prev] + w))
            if b != "I":
                base += c[b]
            here, prev = b, i
        if here == "I":
            w = wb
            nb += 1
        else:
            w = db[here]
        edges.append((prev, T, ell[prev] + w))
    dist = [-INF] * (q + 2)
    dist[S] = 0
    for _ in range(q + 3):
        changed = False
        for (u, v, w) in edges:
            if dist[u] > -INF and dist[u] + w > dist[v]:
                dist[v] = dist[u] + w
                changed = True
        if not changed:
            return dist[T], base, na, nb
    return None, 0, 0, 0


def pareto(points):
    out = []
    for cost, mk in sorted(set(points), key=lambda x: (x[1], x[0])):
        if not out or cost < out[-1][0]:
            out.append((cost, mk))
    return out


def run_front(d, db, D, c, p, stop=None):
    """The Pareto front (cost, makespan) of the run configurations on simple return routes, for t = p + 1. With
    `stop` (a makespan), returns as soon as a configuration reaches it at costs 0."""
    n = len(d)
    w = [d[i] + db[i] for i in range(n)]
    zs = []
    for i in sorted(range(n), key=lambda i: (w[i], c[i])):  # the cities that are Pareto-minimal for (w, c)
        if not zs or c[i] < c[zs[-1]]:
            zs.append(i)
    points = []
    for k in range(1, n + 1):
        for route in itertools.permutations(range(n), k):
            if any(D[route[i]][route[i + 1]] <= 0 for i in range(k - 1)):
                continue
            for blocks in set_lists(list(range(k + 1))):
                if len(blocks) > p:
                    continue
                m0, base, na, nb = run_config(d, db, D, c, route, blocks, 0, 0)
                if m0 is None:
                    continue
                for za in (zs if na else [None]):
                    for zb in (zs if nb else [None]):
                        m = run_config(d, db, D, c, route, blocks, w[za] if na else 0, w[zb] if nb else 0)[0]
                        if m is None:
                            continue
                        cost = base + (c[za] if na else 0) + (c[zb] if nb else 0)
                        rest = p - len(blocks)
                        if rest == 0:
                            points.append((cost, m))
                        else:
                            points += [(cost + rest * c[v], max(m, w[v])) for v in zs]
                        if stop is not None and points[-1][1] <= stop:
                            return pareto(points)
    return pareto(points)


def flow_front(d, db, D, c, t, p, lo):
    """The front of all plans: F(M) from the least makespan (searched from lo) to the level where it is s c_min."""
    floor_cost = (2 * t - p) * min(c)
    pts, M = [], lo
    while True:
        r = solve(d, db, c, D, t, p, M)
        if r is not None:
            if not pts or r[0] < pts[-1][0]:
                pts.append((r[0], M))
            if r[0] == floor_cost:
                return pts
        M += 1


# ---------------------------------------------------------------------------------------------------------------------
# Section 2: the fastest makespan
# ---------------------------------------------------------------------------------------------------------------------

def lower_bounds(d, db, D, t, p):
    """(work bound W+, segment bound, return bound B or 0) of Theorem 2.6 and Theorem 7.2."""
    ph, r = phi0(d, db), t - p
    work = ph + 2 * math.ceil(r * ph / p)
    seg = ph + 2 * cstar(r, p, min(d), min(db))
    ret = bottleneck(d, db, D)[0] if r >= 1 else 0
    return work, seg, ret


def one_city_upper(d, db, t, p):
    return min(d[x] + db[x] + 2 * cstar(t - p, p, d[x], db[x]) for x in range(len(d)))


def fastest_one(args):
    fam, seed, nmin, nmax, K = args
    rng = random.Random(seed)
    d, db, D = draw(fam, rng, nmin, nmax, K)
    n = len(d)
    ph = phi0(d, db)
    dominant = any(d[x] == min(d) and db[x] == min(db) for x in range(n))
    rows = []
    skipped = 0
    for p in range(1, 5):
        for t in range(p, 3 * p + 1):
            work, seg, ret = lower_bounds(d, db, D, t, p)
            lo = max(work, seg, ret)
            up = one_city_upper(d, db, t, p)
            old = math.ceil((2 * t - p) * ph / p)  # Proposition 3.7(b) of the note; the search starts there
            try:
                M = least_makespan(d, db, D, t, p, old, limit=120)
                MNS = least_makespan(d, db, no_flights(n), t, p, M, limit=120)
            except RuntimeError:  # a solve not finished in 120 seconds: the case is left out, and counted
                skipped += 1
                continue
            need(lo <= M <= MNS <= up, "Theorem 2.6", d, db, D, t, p, lo, M, MNS, up)
            need(MNS <= (2 * math.ceil(t / p) - 1) * ph, "plain visits")
            if t % p == 0:
                need(lo == M == up == (2 * t // p - 1) * ph, "Theorem 2.6(a): p divides t", d, db, D, t, p)
            if dominant:
                need(seg == M == up, "Theorem 2.6(b): a city closest to both hubs", d, db, D, t, p)
            if p == 1:
                need(M == (2 * t - 1) * ph, "one plane")
            rows.append(dict(t=t, p=p, work=work, seg=seg, ret=ret, M=M, MNS=MNS, up=up, old=old))
    return dict(rows=rows, dominant=dominant, crossed=len(crossed_pairs(d, db)), skipped=skipped)


def main_fastest(fam, count, seed, procs, nmin=2, nmax=4, K=6):
    res = pool_map(fastest_one, [(fam, seed * 100003 + i, nmin, nmax, K) for i in range(count)], procs)
    div = dict(n=0)
    oth = dict(n=0, closed=0, at_lo=0, at_ns=0, work=0, seg=0, ret=0, sharper=0)
    ratio = {}
    for x in res:
        for row in x["rows"]:
            lo = max(row["work"], row["seg"], row["ret"])
            if row["t"] % row["p"] == 0:
                div["n"] += 1
                continue
            oth["n"] += 1
            oth["closed"] += lo == row["MNS"]
            oth["at_lo"] += lo == row["M"]
            oth["at_ns"] += row["M"] == row["MNS"]
            oth["work"] += row["work"] == lo
            oth["seg"] += row["seg"] == lo
            oth["ret"] += row["ret"] == lo
            oth["sharper"] += row["work"] > row["old"]
            k = row["t"] // row["p"]
            b = ratio.setdefault(k, dict(n=0, brk=1.0, plain=1.0, truth_lo=1.0, ns_truth=1.0))
            b["n"] += 1
            b["brk"] = max(b["brk"], row["MNS"] / lo)
            b["plain"] = max(b["plain"], row["up"] / row["work"])
            b["truth_lo"] = max(b["truth_lo"], row["M"] / lo)
            b["ns_truth"] = max(b["ns_truth"], row["MNS"] / row["M"])
    print(f"fastest {fam}: {len(res)} instances ({sum(x['dominant'] for x in res)} with a city closest to both hubs, "
          f"{sum(x['crossed'] == 0 for x in res)} aligned); Theorem 2.6 holds at every (instance, t, p), p <= 4, t <= 3p"
          + (f"; {sum(x['skipped'] for x in res)} cases left out (a solve not finished in 120 seconds)"
             if any(x['skipped'] for x in res) else ""))
    print(f"  p divides t: {div['n']} cases, lower bound = least makespan = one-city value = (2t/p - 1) Phi_0 at each")
    print(f"  p does not divide t: {oth['n']} cases; the bracket [lower, without central flights] closes at "
          f"{oth['closed']}; least makespan = lower bound at {oth['at_lo']}, = least without central flights at "
          f"{oth['at_ns']}; the lower bound is the work bound at {oth['work']}, the segment bound at {oth['seg']}, the "
          f"return bound at {oth['ret']}; per-plane rounding gains one over ceil(s Phi_0 / p) at {oth['sharper']}")
    for k, b in sorted(ratio.items()):
        print(f"  {k} < t/p < {k + 1}: {b['n']} cases; largest (without central flights)/(lower bound) {b['brk']:.3f}; "
              f"(least)/(lower bound) {b['truth_lo']:.3f}; (without central flights)/(least) {b['ns_truth']:.3f}; "
              f"(one-city value)/(work bound) {b['plain']:.3f} <= {(2 * k + 1) / (2 * k - 1):.3f}")


# ---------------------------------------------------------------------------------------------------------------------
# Section 3: t = p, and p divides t
# ---------------------------------------------------------------------------------------------------------------------

def gamma(c, weights, M):
    vals = [c[x] for x in range(len(c)) if weights[x] <= M]
    return min(vals) if vals else None


def exact_one(args):
    fam, seed, nmin, nmax, K = args
    rng = random.Random(seed)
    d, db, D = draw(fam, rng, nmin, nmax, K)
    n = len(d)
    c = [rng.randint(0, 9) for _ in range(n)]
    w = [d[x] + db[x] for x in range(n)]
    ph = phi0(d, db)
    out = dict(levels=0, div=0)
    levels = sorted({ph - 1} | {v - 1 for v in w} | set(w))
    for p in range(1, 5):  # Theorem 3.1: t = p, at Phi_0 - 1 and at every crossing weight and one below
        for M in levels:
            r = solve(d, db, c, D, p, p, M)
            g = gamma(c, w, M)
            need((r is None) == (g is None) and (r is None or r[0] == p * g), "Theorem 3.1", d, db, D, c, p, M)
            out["levels"] += 1
    c0 = min(c[x] for x in range(n) if w[x] == ph)
    for (q, p) in ((2, 2), (3, 2), (2, 3)):  # Theorem 3.2: t = q p (one plane is Corollary 5.18 of the note)
        t = q * p
        M = (2 * q - 1) * ph
        need(solve(d, db, c, D, t, p, M - 1) is None, "Theorem 3.2: a faster plan", d, db, D, t, p)
        r = solve(d, db, c, D, t, p, M)
        need(r is not None and r[0] == (2 * t - p) * c0, "Theorem 3.2: the cost", d, db, D, c, t, p, r and r[0])
        out["div"] += 1
    return out


def main_exact(fam, count, seed, procs, nmin=2, nmax=4, K=6):
    res = pool_map(exact_one, [(fam, seed * 100003 + i, nmin, nmax, K) for i in range(count)], procs)
    print(f"exact {fam}: {len(res)} instances with costs 0..9; t = p <= 4: F(M) = t gamma_w(M) at each of "
          f"{sum(x['levels'] for x in res)} levels (every crossing weight and one below; Theorem 3.1); (t, p) = (4, 2), "
          f"(6, 2), (6, 3): the fastest point is "
          f"((2t - p) c_0, (2q - 1) Phi_0) at each of {sum(x['div'] for x in res)} cases (Theorem 3.2)")


# ---------------------------------------------------------------------------------------------------------------------
# Section 4: the cheap end and the envelopes
# ---------------------------------------------------------------------------------------------------------------------

def envelope_one(args):
    fam, seed, nmin, nmax, K, cmin = args
    rng = random.Random(seed)
    d, db, D = draw(fam, rng, nmin, nmax, K)
    n = len(d)
    c = [rng.randint(cmin, 9) for _ in range(n)]
    w = [d[x] + db[x] for x in range(n)]
    e2 = [2 * min(d[x], db[x]) for x in range(n)]
    pairs = crossed_pairs(d, db)
    out = dict(levels=0, pay=0, exact_zone=0, cheapest=0, cases=0, stretch=0)
    for (t, p) in ((2, 1), (3, 2), (4, 2), (4, 3), (5, 3), (5, 2)):
        s, r = 2 * t - p, t - p
        cx = (s - 1) * min(c) + min(c[x] + c[y] for x, y in pairs) if pairs else None
        one = [w[x] + 2 * cstar(r, p, d[x], db[x]) for x in range(n)]
        work, seg, ret = lower_bounds(d, db, D, t, p)
        M = max(work, seg) - 1
        kappa = 2 * math.ceil(t / p) - 1
        cheap = cheap_ns = None
        F = {}
        while cheap is None or cheap_ns is None:
            M += 1
            a = solve(d, db, c, D, t, p, M)
            b = solve(d, db, c, no_flights(n), t, p, M)
            fa, fb = (a[0] if a else None), (b[0] if b else None)
            F[M] = fa
            out["levels"] += 1
            if fb is not None:  # F <= F_NS
                need(fa is not None and fa <= fb, "F > F_NS", d, db, D, c, t, p, M)
            if fa is not None:
                need(M >= ret, "Theorem 7.2")
                # Theorem 4.1
                need((fb is not None and fa == fb) or (cx is not None and fa >= cx and (fb is None or fb >= cx)),
                     "Theorem 4.1", d, db, D, c, t, p, M, fa, fb, cx)
                if fb is None or fa < fb:
                    out["pay"] += 1
                elif cx is not None and fb <= cx:
                    out["exact_zone"] += 1
                # Proposition 4.3
                gw, ge = gamma(c, w, M), gamma(c, e2, M)
                need(gw is not None and fa >= t * gw + r * ge, "Proposition 4.3: lower envelope", d, db, D, c, t, p, M)
                g1 = gamma(c, one, M)
                need(g1 is None or fa <= s * g1, "Proposition 4.3: upper envelope", d, db, D, c, t, p, M)
                if fa == s * min(c) and cheap is None:
                    cheap = M
            if fb is not None and fb == s * min(c) and cheap_ns is None:
                cheap_ns = M
        # Corollary 4.2: the cheapest point, unless two crossed cities both cost c_min = 0
        if min(c) > 0 or not any(c[x] == 0 and c[y] == 0 for x, y in pairs):
            need(cheap == cheap_ns, "Corollary 4.2", d, db, D, c, t, p, cheap, cheap_ns)
            out["cheapest"] += 1
        # Proposition 4.3: the stretch
        for M0, fa in F.items():
            if fa is not None:
                g1 = gamma(c, one, kappa * M0)
                need(g1 is not None and t * s * g1 <= s * fa, "Proposition 4.3: stretch", d, db, D, c, t, p, M0)
                out["stretch"] += 1
        out["cases"] += 1
    return out


def main_envelope(fam, count, seed, procs, nmin=2, nmax=4, K=5, cmin=0):
    res = pool_map(envelope_one, [(fam, seed * 100003 + i, nmin, nmax, K, cmin) for i in range(count)], procs)
    tot = lambda k: sum(x[k] for x in res)  # noqa: E731
    print(f"envelope {fam} (costs {cmin}..9): {len(res)} instances, {tot('cases')} (instance, t, p), {tot('levels')} "
          f"levels from the least makespan to the cheapest point: F <= F_NS and Theorem 4.1 at every level (central "
          f"flights pay, F < F_NS, at {tot('pay')} levels, each with F >= C_x; F = F_NS <= C_x at {tot('exact_zone')}); "
          f"the cheapest point is that of the plans without central flights at {tot('cheapest')} cases (Corollary 4.2); "
          f"Proposition 4.3 at every level, the stretch at {tot('stretch')}")


def more_one(args):
    fam, seed, nmin, nmax, K = args
    rng = random.Random(seed)
    d, db, D = draw(fam, rng, nmin, nmax, K)
    n = len(d)
    w = [d[x] + db[x] for x in range(n)]
    ph = phi0(d, db)
    out = dict(chains=0, cheap=0, hlevels=0, hcases=0, tfails=not hub_triangles(d, db, D))
    if fam == "hside":
        # under (H) alone: Theorem 3.1 at every crossing weight and one below, and the bracket of Theorem 2.6
        c = [rng.randint(0, 9) for _ in range(n)]
        for p in (1, 2, 3):
            for M in sorted({ph - 1} | {v - 1 for v in w} | set(w)):
                r = solve(d, db, c, D, p, p, M)
                g = gamma(c, w, M)
                need((r is None) == (g is None) and (r is None or r[0] == p * g), "Theorem 3.1 under (H)", d, db, D, c, p, M)
                out["hlevels"] += 1
        for (t, p) in ((3, 2), (4, 2), (4, 3), (5, 3), (5, 2), (6, 3)):
            r = t - p
            lo = ph + 2 * max(math.ceil(r * ph / p), cstar(r, p, min(d), min(db)))
            M = least_makespan(d, db, D, t, p, math.ceil((2 * t - p) * ph / p), limit=120)
            MNS = least_makespan(d, db, no_flights(n), t, p, M, limit=120)
            need(lo <= M <= MNS <= one_city_upper(d, db, t, p), "the bracket under (H)", d, db, D, t, p, lo, M, MNS)
            need(t % p or lo == M == MNS, "p divides t under (H)", d, db, D, t, p)
            out["hcases"] += 1
        return out
    # Proposition 7.3: chain plans on random routes, with random crossing cities and costs
    c = [rng.randint(0, 9) for _ in range(n)]
    for _ in range(12):
        m = rng.randint(2, n + 1)
        route = rng.sample(range(n), m - 1)
        p = rng.randint(m, m + 2)
        z, z2, x = rng.randrange(n), rng.randrange(n), rng.randrange(n)
        routes, journeys = chain_plan(d, db, D, route, p, z, z2, x)
        mk = max([w[z] + 2 * db[route[0]], 2 * d[route[-1]] + w[z2]] + ([w[x]] if p > m else []) +
                 [d[route[i]] + D[route[i]][route[i + 1]] + db[route[i + 1]] for i in range(m - 2)])
        cost = c[z] + c[z2] + 2 * sum(c[v] for v in route) + (p - m) * c[x]
        need(FP.simulate(d, db, c, D, p + 1, p, routes, journeys) == (cost, mk), "Proposition 7.3", d, db, D, route, p, z, z2, x)
        out["chains"] += 1
    # Corollary 4.2 with one cheapest city: M_cheap = w_z + 2 C*(r, p; d_z, dbar_z)
    c = [rng.randint(2, 9) for _ in range(n)]
    z = rng.randrange(n)
    c[z] = 1
    for (t, p) in ((3, 2), (4, 2), (4, 3), (5, 3)):
        s = 2 * t - p
        M = w[z] + 2 * cstar(t - p, p, d[z], db[z])
        a, b = solve(d, db, c, D, t, p, M - 1), solve(d, db, c, D, t, p, M)
        need((a is None or a[0] > s) and b is not None and b[0] == s, "Corollary 4.2: one cheapest city", d, db, D, c, t, p)
        out["cheap"] += 1
    return out


def main_more(fam, count, seed, procs, nmin=2, nmax=4, K=5):
    res = pool_map(more_one, [(fam, seed * 100003 + i, nmin, nmax, K) for i in range(count)], procs)
    tot = lambda k: sum(x[k] for x in res)  # noqa: E731
    if fam == "hside":
        print(f"more hside: {len(res)} instances whose table satisfies (H), {tot('tfails')} of them violating (T): "
              f"F(M) = t gamma_w(M) for t = p <= 3 at each of {tot('hlevels')} levels (Theorem 3.1); the bracket of "
              f"Theorem 2.6, with equality when p divides t, at each of {tot('hcases')} (instance, t, p)")
    else:
        print(f"more {fam}: {len(res)} instances; {tot('chains')} chain plans on random routes with random crossing "
              f"cities and costs, simulated: the cost and the makespan of Proposition 7.3; with one cheapest city, "
              f"M_cheap = w_z + 2 C* at each of {tot('cheap')} (instance, t, p) (Corollary 4.2)")


DIVISIBLE_CELLS = [(4, 2), (6, 3), (6, 2), (8, 4)]


def divisible_one(args):
    fam, seed, nmin, nmax, K = args
    rng = random.Random(seed)
    d, db, D = draw(fam, rng, nmin, nmax, K)
    n = len(d)
    c = [rng.randint(0, 9) for _ in range(n)]
    out = []
    for (t, p) in DIVISIBLE_CELLS:
        lo = max(lower_bounds(d, db, D, t, p)[:2])
        a = flow_front(d, db, D, c, t, p, lo)
        b = flow_front(d, db, no_flights(n), c, t, p, lo)
        out.append(((t, p), len(a), a == b))
        if a != b:
            print("  the fronts differ:", d, db, D, c, (t, p), a, b, flush=True)
    return out


def main_divisible(fam, count, seed, procs, nmin=2, nmax=4, K=5):
    res = pool_map(divisible_one, [(fam, seed * 100003 + i, nmin, nmax, K) for i in range(count)], procs)
    rows = [r for x in res for r in x]
    print(f"divisible {fam}: {len(res)} instances with costs 0..9, (t, p) = (4, 2), (6, 3), (6, 2), (8, 4): the front "
          f"of all plans is the front without central flights at {sum(eq for _, _, eq in rows)} of {len(rows)} cases "
          f"({sum(k for _, k, _ in rows)} front points)")


def lp_cost(d, db, c, D, q, M):
    """Least landing cost of a fractional plan at level M with one unit of planes and q units of passengers (GLOP);
    None if there is none."""
    from ortools.linear_solver import pywraplp
    n = len(d)
    G = n + 1
    arcs = FP.build_arcs(n, FP.durations(d, db, D), M)
    s = pywraplp.Solver.CreateSolver("GLOP")
    inf = s.infinity()
    Y = [s.NumVar(0.0, inf, "") for _ in arcs]
    C = [s.NumVar(0.0, 0.0 if (fl and (b == 0 or a == G)) else inf, "") for (a, ta, b, tb, fl) in arcs]
    out, inn = {}, {}
    for k, (a, ta, b, tb, fl) in enumerate(arcs):
        out.setdefault((a, ta), []).append(k)
        inn.setdefault((b, tb), []).append(k)
    for var, units in ((Y, 1.0), (C, float(q))):
        for node in set(out) | set(inn):
            rhs = units if node == (0, 0) else (-units if node == (G, M) else 0.0)
            ct = s.Constraint(rhs, rhs)
            for k in out.get(node, []):
                ct.SetCoefficient(var[k], 1.0)
            for k in inn.get(node, []):
                ct.SetCoefficient(var[k], -1.0)
    for k, arc in enumerate(arcs):
        if arc[4]:
            ct = s.Constraint(-inf, 0.0)
            ct.SetCoefficient(C[k], 1.0)
            ct.SetCoefficient(Y[k], -1.0)
    obj = s.Objective()
    for k, (a, ta, b, tb, fl) in enumerate(arcs):
        if fl and 1 <= b <= n:
            obj.SetCoefficient(Y[k], float(c[b - 1]))
    obj.SetMinimization()
    st = s.Solve()
    if st == pywraplp.Solver.INFEASIBLE:
        return None
    need(st == pywraplp.Solver.OPTIMAL, "GLOP did not finish")
    return obj.Value()


def main_divisiblelp(fam, count, seed, nmin=2, nmax=5, K=6):
    from fractions import Fraction
    levels = gap_levels = gap_insts = confirmed = 0
    for i in range(count):
        rng = random.Random(seed * 100003 + i)
        d, db, D = draw(fam, rng, nmin, nmax, K)
        n = len(d)
        c = [rng.choice([0, 1, 1, 2, 3, 5, 9]) for _ in range(n)]
        ph = phi0(d, db)
        first = None
        for q in (2, 3):
            M = (2 * q - 1) * ph
            while True:
                a = lp_cost(d, db, c, D, q, M)
                b = lp_cost(d, db, c, no_flights(n), q, M)
                need(a is not None and b is not None and a <= b + 1e-7, "the relaxation", d, db, D, c, q, M)
                levels += 1
                if b - a > 1e-6:
                    gap_levels += 1
                    first = first or (q, M, a, b)
                if b <= (2 * q - 1) * min(c) + 1e-7:
                    break
                M += 1
        if first:
            gap_insts += 1
            q, M, a, b = first
            k = Fraction(a).limit_denominator(12).denominator  # a plan with k planes and q k passengers of cost k a
            k = max(k, 2)
            fa, fb = solve(d, db, c, D, q * k, k, M), solve(d, db, c, no_flights(n), q * k, k, M)
            ok = fa is not None and fb is not None and fa[0] < fb[0]
            confirmed += ok
            print(f"  gap: d = {d}, dbar = {db}, D = {D}, c = {c}, q = {q}, M = {M}: {a:.4f} against {b:.4f} per plane; "
                  f"with (t, p) = ({q * k}, {k}): F = {fa and fa[0]}, F_NS = {fb and fb[0]}", flush=True)
    print(f"divisiblelp {fam}: {count} instances, {levels} levels with q = 2, 3 passengers per plane; the relaxation is "
          f"cheaper with central flights at {gap_levels} levels of {gap_insts} instances; CP-SAT confirms an integer "
          f"(t, p) with p | t where central flights pay on {confirmed} of them")


# ---------------------------------------------------------------------------------------------------------------------
# Section 7: t = p + 1
# ---------------------------------------------------------------------------------------------------------------------

def rung_one(args):
    fam, seed, nmin, nmax, K, pmax = args
    rng = random.Random(seed)
    d, db, D = draw(fam, rng, nmin, nmax, K)
    n = len(d)
    ph = phi0(d, db)
    x0 = min(range(n), key=lambda v: d[v] + db[v])
    B, route = bottleneck(d, db, D)
    rows = []
    for p in range(1, pmax + 1):
        t = p + 1
        work, seg, ret = lower_bounds(d, db, D, t, p)
        need(ret == B, "B")
        M = least_makespan(d, db, D, t, p, max(work, seg))
        if p == 1:
            Bp, rp = 3 * ph, None
        else:
            Bp, rp = bottleneck(d, db, D, p)
            Bp = min(Bp, 3 * ph)
        need(B <= M <= Bp, "Theorem 7.2 / Proposition 7.3", d, db, D, p, B, M, Bp)
        if p >= 2 and rp is not None and Bp < 3 * ph:
            routes, journeys = chain_plan(d, db, D, rp, p, x0, x0, x0)
            need(FP.simulate(d, db, [1] * n, D, t, p, routes, journeys) == (p + len(rp) + 1, Bp),
                 "Proposition 7.3: the chain plan", d, db, D, p, rp)
        if p >= len(route) + 1:
            need(M == B, "Corollary 7.4", d, db, D, p)
        R = run_front(d, db, D, [0] * n, p, stop=M)[0][1]
        rows.append(dict(p=p, M=M, B=B, Bp=Bp, R=R, work=work, NS=ph + 2 * min(max(a, b) for a, b in zip(d, db)) if p > 1 else 3 * ph))
    return dict(d=d, db=db, D=D, rows=rows, flights=len(route) + 1)


def main_rung(fam, count, seed, procs, nmin=2, nmax=4, K=5, pmax=5):
    res = pool_map(rung_one, [(fam, seed * 100003 + i, nmin, nmax, K, pmax) for i in range(count)], procs)
    st = {}
    bad = []
    for x in res:
        for row in x["rows"]:
            s = st.setdefault(row["p"], dict(n=0, B=0, Bp=0, between=0, run=0, work=0, ns=0))
            s["n"] += 1
            s["B"] += row["M"] == row["B"]
            s["Bp"] += row["M"] == row["Bp"]
            s["between"] += row["B"] < row["M"] < row["Bp"]
            s["run"] += row["M"] == row["R"]
            s["work"] += row["M"] == row["work"]
            s["ns"] += row["M"] == row["NS"]
            if row["M"] != row["R"]:
                bad.append((x["d"], x["db"], x["D"], row))
    print(f"rung {fam}: {len(res)} instances, t = p + 1; B <= least makespan <= B_p at every case, the chain plan "
          f"simulated, equality with B when a best route has at most p flights (best routes have "
          f"{min(x['flights'] for x in res)} to {max(x['flights'] for x in res)} flights)")
    for p, s in sorted(st.items()):
        print(f"  p = {p}: {s['n']} cases; least makespan = B at {s['B']}, = B_p at {s['Bp']}, strictly between at "
              f"{s['between']}; = work bound at {s['work']}; = least without central flights at {s['ns']}; "
              f"= least run configuration at {s['run']}")
    for b in bad[:10]:
        print("  MISMATCH with the run configurations:", b)
    need(not bad, "Theorem 7.7 fails on a least makespan")


def rungfronts_one(args):
    fam, seed, nmin, nmax, K, pmax = args
    rng = random.Random(seed)
    d, db, D = draw(fam, rng, nmin, nmax, K)
    n = len(d)
    c = [rng.randint(0, 9) for _ in range(n)]
    rows = []
    for p in range(1, pmax + 1):
        t = p + 1
        lo = max(lower_bounds(d, db, D, t, p)[:2])
        ff = flow_front(d, db, D, c, t, p, lo)
        rf = run_front(d, db, D, c, p)
        ns = flow_front(d, db, no_flights(n), c, t, p, lo)
        rows.append(dict(p=p, flow=ff, run=rf, ns=ns))
    return dict(d=d, db=db, D=D, c=c, rows=rows)


def main_rungfronts(fam, count, seed, procs, nmin=2, nmax=4, K=5, pmax=4):
    res = pool_map(rungfronts_one, [(fam, seed * 100003 + i, nmin, nmax, K, pmax) for i in range(count)], procs)
    tot = eq = pts = diff = 0
    for x in res:
        for row in x["rows"]:
            tot += 1
            pts += len(row["flow"])
            diff += row["flow"] != row["ns"]
            if row["flow"] == row["run"]:
                eq += 1
            else:
                print("  MISMATCH", x["d"], x["db"], x["D"], x["c"], row)
    print(f"rungfronts {fam}: {len(res)} instances with costs 0..9, p <= {pmax}, t = p + 1: {eq} of {tot} fronts of all "
          f"plans are the front of the run configurations ({pts} front points); {diff} of them differ from the front "
          f"without central flights")
    need(eq == tot, "Theorem 7.7 fails on a front")


def rungbig_one(args):
    fam, seed, nmin, nmax, K = args
    rng = random.Random(seed)
    d, db, D = draw(fam, rng, nmin, nmax, K)
    n = len(d)
    B, route = bottleneck(d, db, D)
    q = len(route) + 1
    out = dict(cases=0, frac=0)
    for p in sorted({n + 1, 10, 20, 40}):
        t = p + 1
        need(solve(d, db, [0] * n, D, t, p, B - 1) is None, "Corollary 7.4: a plan faster than B", d, db, D, p)
        need(solve(d, db, [0] * n, D, t, p, B) is not None, "Corollary 7.4: no plan at B", d, db, D, p)
        out["cases"] += 1
    inst = dict(d=d, db=db, D=D, c=[0] * n, t=1, p=1)
    if B - 1 >= phi0(d, db):
        below = GC.frac_planes(inst, B - 1, ["all"])[0]
        need(abs(below - 1) < 1e-7, "the relaxation has fewer planes than passengers below B", d, db, D, below)
    at = GC.frac_planes(inst, B, ["all"])[0]
    need(at <= q / (q + 1) + 1e-7, "the relaxation at B", d, db, D, at, q)
    out["frac"] += 1
    return out


def main_rungbig(fam, count, seed, procs, nmin=2, nmax=4, K=5):
    res = pool_map(rungbig_one, [(fam, seed * 100003 + i, nmin, nmax, K) for i in range(count)], procs)
    print(f"rungbig {fam}: {len(res)} instances; with p = n + 1, 10, 20 and 40 planes and p + 1 passengers the least "
          f"makespan is B at each of {sum(x['cases'] for x in res)} cases (no plan at B - 1, one at B); the fractional "
          f"relaxation needs one plane per passenger at B - 1 and at most q / (q + 1) at B (q flights on a best "
          f"route) on each of {sum(x['frac'] for x in res)} instances")


# ---------------------------------------------------------------------------------------------------------------------
# Examples named in the paper
# ---------------------------------------------------------------------------------------------------------------------

def main_examples():
    # Example 5.10 of the note: d = (1, 3), dbar = (3, 1), d_c = 2, c = (6, 1), t = 3, p = 2
    d, db, D, c = [1, 3], [3, 1], [[0, 2], [2, 0]], [6, 1]
    need(lower_bounds(d, db, D, 3, 2) == (8, 6, 8), "Example 5.10: bounds")
    need(bottleneck(d, db, D) == (8, [1, 0]), "Example 5.10: return route")
    need(flow_front(d, db, D, c, 3, 2, 6) == [(15, 8), (4, 10)], "Example 5.10: front")
    need(flow_front(d, db, no_flights(2), c, 3, 2, 6) == [(4, 10)], "Example 5.10: front without central flights")
    need(run_front(d, db, D, c, 2) == [(15, 8), (4, 10)], "Example 5.10: run configurations")
    print("examples: Example 5.10 of the note (t = 3, p = 2): work bound 8, segment bound 6, return bound 8 on the "
          "route C_G, 2, 1, C_I; front (15, 8), (4, 10); without central flights (4, 10); C_x = 3 + 7 = 10; the run "
          "configurations give the front")
    # Example 2.8: the line with two cities at 1 and Phi_0 - 1, t = p + 1
    for ph, p in ((6, 3), (9, 4), (4, 2)):
        d, db, D = [1, ph - 1], [ph - 1, 1], [[0, ph - 2], [ph - 2, 0]]
        work, seg, ret = lower_bounds(d, db, D, p + 1, p)
        need((work, seg, ret) == (ph + 2 * math.ceil(ph / p), ph + 2, 3 * ph - 4), "Example 2.8: bounds", ph, p)
        need(least_makespan(d, db, D, p + 1, p, max(work, seg)) == 3 * ph - 4, "Example 2.8: least makespan", ph, p)
        need(least_makespan(d, db, no_flights(2), p + 1, p, 3 * ph - 4) == one_city_upper(d, db, p + 1, p) == 3 * ph - 2,
             "Example 2.8: without central flights", ph, p)
    print("examples: Example 2.8 (the line with cities at 1 and Phi_0 - 1, t = p + 1) for (Phi_0, p) = (6, 3), (9, 4), "
          "(4, 2): L = Phi_0 + 2 max(ceil(Phi_0 / p), 1), least makespan 3 Phi_0 - 4 = B, without central flights "
          "3 Phi_0 - 2 = U")
    # Example 4.4: p divides t and central flights pay
    d, db, c = [5, 3, 4, 1, 5], [1, 5, 2, 3, 3], [9, 0, 9, 9, 3]
    D = [[0, 4, 1, 4, 2], [4, 0, 3, 2, 2], [1, 3, 0, 3, 1], [4, 2, 3, 0, 4], [2, 2, 1, 4, 0]]
    need(GC.RC.atri_sym(d, db, D) and hub_triangles(d, db, D), "Example 4.4: (AΔ)")
    fa = flow_front(d, db, D, c, 4, 2, 12)
    fb = flow_front(d, db, no_flights(5), c, 4, 2, 12)
    need(fa == [(54, 12), (45, 14), (36, 16), (27, 18), (18, 20), (15, 22), (0, 24)] and
         fb == [(54, 12), (45, 14), (36, 16), (27, 18), (18, 20), (0, 24)], "Example 4.4: fronts", fa, fb)
    G6 = 6
    routes = [[(0, 2, 0, 3), (2, 0, 3, 6), (0, 2, 6, 9), (2, 0, 9, 12), (0, 4, 12, 13), (4, G6, 13, 16), (G6, 5, 16, 19),
               (5, G6, 19, 22)],
              [(0, 5, 0, 5), (5, 2, 5, 7), (2, G6, 7, 12), (G6, 2, 12, 17), (2, G6, 17, 22)]]
    journeys = [[(0, 4), (0, 5)], [(0, 2), (1, 4)], [(0, 0), (1, 2)], [(1, 0), (0, 7)]]
    need(FP.simulate(d, db, c, D, 4, 2, routes, journeys) == (15, 22), "Example 4.4: the plan")
    print("examples: Example 4.4 (five cities, (AΔ), t = 4, p = 2): the front of all plans has the point (15, 22), "
          "which the front without central flights, (54, 12), (45, 14), (36, 16), (27, 18), (18, 20), (0, 24), does "
          "not have; its plan, with the empty flight 5 -> 2, simulated")
    # Example 6.1 of the paper: the instance of Proposition 15.3 of general-crossed.md with costs (9, 4, 1)
    d, db, D, c = [1, 3, 5], [5, 6, 3], [[0, 2, 5], [2, 0, 3], [5, 3, 0]], [9, 4, 1]
    need(flow_front(d, db, D, c, 2, 2, 5) == [(18, 6), (2, 8)], "Example 6.1: t = p = 2")
    need(flow_front(d, db, D, c, 4, 2, 17) == flow_front(d, db, no_flights(3), c, 4, 2, 17) ==
         [(54, 18), (38, 20), (22, 22), (6, 24)], "Example 6.1: t = 4, p = 2")
    need(bottleneck(d, db, D) == (14, [2, 1]) and lower_bounds(d, db, D, 3, 2) == (12, 12, 14), "Example 6.1: bounds")
    f32 = flow_front(d, db, D, c, 3, 2, 12)
    need(f32 == run_front(d, db, D, c, 2), "Example 6.1: run configurations")
    need(flow_front(d, db, no_flights(3), c, 3, 2, 12) == [(12, 16), (4, 18)], "Example 6.1: without central flights")
    f31 = flow_front(d, db, D, c, 3, 1, 30)
    need(f31 == flow_front(d, db, no_flights(3), c, 3, 1, 30) == [(45, 30), (37, 32), (29, 34), (21, 36), (13, 38), (5, 40)],
         "Example 6.1: one plane")
    print(f"examples: Example 6.1 (d = (1, 3, 5), dbar = (5, 6, 3), d_c = 2, 5, 3, c = (9, 4, 1)): t = p = 2 front "
          f"(18, 6), (2, 8); t = 4, p = 2 front (54, 18), (38, 20), (22, 22), (6, 24), also without central flights; "
          f"t = 3, p = 2: return bound 14 on C_G, 3, 2, C_I, front {f32} (the run configurations give it), without "
          f"central flights (12, 16), (4, 18); t = 3, p = 1: six points from (45, 30) to (5, 40)")
    # the line of Proposition 1.2 of general-crossed.md, k = 2: L = 8, cities 2, 3, 5, 6, p = 4, t = 5
    L, pos, t, p = GC.family(2)[:4]
    inst = GC.line(L, pos, t, p)
    d, db, D = list(inst["d"]), list(inst["db"]), [list(r) for r in inst["D"]]
    B, route = bottleneck(d, db, D)
    need(B == least_makespan(d, db, D, t, p, L) == L + 4, "Proposition 1.2, k = 2")
    print(f"examples: the line of Proposition 1.2 of general-crossed.md, k = 2 (L = {L}, cities at {pos}, p = {p}, "
          f"t = {t}): least makespan {B} = B, on the return route through the cities at {[pos[v] for v in route]}")


SOLVER_CELLS = [(2, 2), (3, 3), (4, 2), (6, 3), (3, 2), (4, 3), (5, 3), (5, 2), (2, 1), (3, 1)]


def main_solver(zeno, fams, count, seed):
    import os
    import re
    import subprocess
    import tempfile

    def points(out):
        return sorted(((int(a), int(b)) for a, b in (ln.split() for ln in out.strip().splitlines())), key=lambda x: x[1])

    stats = {}
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "inst.dat")
        for fam in fams:
            for i in range(count):
                rng = random.Random(seed * 100003 + i)
                d, db, D = draw(fam, rng, 2, 4, 5)
                n = len(d)
                c = [rng.randint(1, 9) for _ in range(n)]
                with open(path, "w") as f:
                    f.write("\n".join(" ".join(map(str, row)) for row in [d, db, c]) + "\ncentral\n")
                    f.write("\n".join(" ".join(map(str, row)) for row in D) + "\n")
                for (t, p) in SOLVER_CELLS:
                    base = [zeno, "front", "-n", str(n), "-t", str(t), "-p", str(p), "-d", path, "--threads", "1"]
                    r = subprocess.run(base + ["--refine-seconds", "10"], capture_output=True, text=True, timeout=900)
                    pts = points(r.stdout)
                    m = re.search(r"fastest makespan (certified|not certified).*?; (\d+) of (\d+) gaps certified; "
                                  r"the front is (exact|a bracket)", r.stderr)
                    need(m, "zeno's report was not understood", r.stderr)
                    if p == 1:
                        r2 = subprocess.run(base + ["--no-handover"], capture_output=True, text=True, timeout=900)
                        need("exact" in r2.stderr, "zeno --no-handover", r2.stderr)
                        true = ns = points(r2.stdout)
                    else:
                        lo = max(lower_bounds(d, db, D, t, p)[:2])
                        true = flow_front(d, db, D, c, t, p, lo)
                        ns = flow_front(d, db, no_flights(n), c, t, p, lo)
                    st = stats.setdefault((t, p), dict(n=0, exact=0, fastest=0, gaps=0, closed=0, true=0, ns=0))
                    st["n"] += 1
                    st["exact"] += m.group(4) == "exact"
                    st["fastest"] += m.group(1) == "certified"
                    st["closed"] += int(m.group(2))
                    st["gaps"] += int(m.group(3))
                    st["true"] += pts == true
                    st["ns"] += pts == ns
                    need(m.group(4) != "exact" or pts == true, "zeno calls exact a front that is not", d, db, D, c, t, p)
                    need(m.group(1) != "certified" or pts[0][1] == true[0][1], "zeno certifies a wrong fastest makespan")
    print(f"solver: {count} instances of each of {', '.join(fams)} (costs 1..9); zeno never calls exact a front that is "
          f"not the front of the flow model")
    for cell in SOLVER_CELLS:
        st = stats[cell]
        print(f"  (t, p) = {cell}: {st['n']} instances; 'exact' {st['exact']}; fastest makespan certified "
              f"{st['fastest']}; gaps certified {st['closed']} of {st['gaps']}; achieved points = true front "
              f"{st['true']}; = front without central flights {st['ns']}")


def main():
    a = sys.argv[1:]
    if not a:
        print(__doc__)
        return
    mode = a[0]
    if mode == "sched":
        main_sched()
    elif mode == "examples":
        main_examples()
    elif mode == "onecity":
        main_onecity(int(a[1]), int(a[2]), int(a[3]) if len(a) > 3 else 2)
    elif mode == "solver":
        main_solver(a[1], a[2].split(","), int(a[3]), int(a[4]))
    elif mode == "divisiblelp":
        main_divisiblelp(a[1], int(a[2]), int(a[3]))
    else:
        fam, count, seed = a[1], int(a[2]), int(a[3])
        procs = int(a[4]) if len(a) > 4 else 2
        if mode == "envelope" and len(a) > 5:
            main_envelope(fam, count, seed, procs, cmin=int(a[5]))
        else:
            {"fastest": main_fastest, "exact": main_exact, "envelope": main_envelope, "rung": main_rung,
             "rungfronts": main_rungfronts, "rungbig": main_rungbig, "divisible": main_divisible,
             "more": main_more}[mode](fam, count, seed, procs)


if __name__ == "__main__":
    main()
