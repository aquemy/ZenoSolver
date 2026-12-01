"""Numerical checks of doc/theory/line-instances.md (line instances: the coverage bound, line templates,
harmful waiting).

A line instance: C_I at 0, C_G at L, city i at an integer position a_i with 0 < a_i < L, positions
pairwise distinct; d_i = a_i, dbar_i = L - a_i, d_c(i, j) = |a_i - a_j|; costs c_i >= 0; 1 <= p <= t.
Points Q = {0, L} and the positions; gaps = the intervals between consecutive points; a piece is a pair
(u, v) of points with u < v, of kind P (u = 0 < v < L), S (0 < u < v = L), I (0 < u < v < L) or F (0, L).

  lemmas     Lemma 1.1 (duration and crossings of a walk, diagonal flights included), Lemma 1.3 (the cost of
             a walk is at least the cost g of its pieces), Lemma 1.4 (the canonical walk of a multiset of pieces
             is valid, flies exactly these pieces and costs g) on random walks; Lemma 2.1 (trimming) on random
             families of pieces whose coverage is at least t - p, every step re-checked, plane by plane
  templates  Theorem B on random line configurations (also merged, and visit configurations without relay):
             the canonical schedule and, separately, random valid orders with a random matching; the
             earliest-start template simulated by flowplan.simulate (cost of the walks, makespan equal to the
             heaviest chain, L + 2 max B when no link is late; a cyclic precedence graph seen by both);
             chunk configurations (Corollary 3.3) never have a late link; a configuration of one plane has none
             in canonical order (Corollary 12.6)
  fronts     (needs ortools) random line instances, every level from the work bound to the cheapest
             point: F (flowplan's CP-SAT model), R_te, CR (walks with coverage), E (the piece program, and
             again by the dynamic programme of section 6); Theorem A (E = CR = R_te <= F) at every level,
             Lemma 1.2 on every plan of F; F against E, and against F_E (plans whose backward crossings
             cover every gap exactly t - p times, Conjecture D); the certificate of Theorem B(c)
  harmful    (needs ortools) Proposition C and Example 4.3: every line configuration within the level,
             enumerated; the forced configuration, every order and the turn count of Lemma 3.1; F by
             CP-SAT at the levels around
  highs      (needs highspy; its own process) F of Proposition C and Example 4.3 by HiGHS
  search     (needs ortools) the least makespan against the balancing bound L + 2K* on every instance of
             a range (costs 0), as in section 5
  ablate     each hypothesis removed: durations off the line metric (a plan below E), a negative cost (a
             plan below E; the trimming raises the cost); Example 7.1 (an order other than the canonical one
             avoids a late link) and Example 7.2 (a configuration without a plan within L + 2 max B)
  exact      (needs ortools) section 12: feasible plans with excess cover (flowplan's model: the flight time
             maximised; least-cost plans with the most flight time; plans of cost at most F(M) + 13 with the
             most flight time); their chains (Lemma 12.2(a)), made greedy (Lemma 12.2(b)); Lemma 12.3 on every
             front (the least number of chains waiting across a front, by a dynamic programme); the plane flow
             that flies exactly the greedy chains (Theorem 12.4), turned into a plan simulated by
             flowplan.simulate, with exact cover and makespan <= M; the ablation (the chains of last crossings
             can fail Lemma 12.3 and the flow; Example 12.5); on the least-cost plans with excess, a plan of the
             same cost flying exactly their greedy chains (Conjecture 12.7; a failure stops the run); on the
             others, how often flying them costs more (Example 12.8, also checked)
  landings   (needs ortools) section 13: plans with excess cover (flight time maximised; few landings, weighted
             at random per city, with excess forced on a random gap); an exact plan of makespan <= M landing at
             every city at most as often (Conjecture 13.1; a failure stops the run), how often the timed form fails
             (Example 13.2, asserted), and how often the greedy chains cannot be flown so (Example 12.8, asserted);
             the exact plan of Corollary 13.4, built by Theorem 12.4's construction in the instance reduced to the
             cities where the plan lands, simulated; on instances with L <= 6 and p <= 3, an adversarial search at
             the level (a plan that no exact plan found so far dominates city by city, then an exact plan that
             dominates it, until none is left: then every plan of makespan <= M is dominated)

usage: python3 line_checks.py lemmas <trials> <seed>
       python3 line_checks.py templates <trials> <seed>
       python3 line_checks.py fronts <instances> <seed> [pmax nmax Lmax tmax processes]
       python3 line_checks.py harmful
       python3 line_checks.py highs
       python3 line_checks.py search <p> <n> <Lmax> <tmax> [processes]
       python3 line_checks.py ablate <trials> <seed>
       python3 line_checks.py exact <instances> <seed> [pmax processes]
       python3 line_checks.py landings <instances> <seed> [pmax processes]
"""
import itertools
import math
import os
import random
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import flowplan as FP  # noqa: E402  (_structure, _landing_cost, decompose, simulate, _solve_cpsat, min_cost)


class Fail(AssertionError):
    pass


def need(cond, *msg):
    if not cond:
        raise Fail(" ".join(str(m) for m in msg))


# --- instances, points, pieces ---------------------------------------------------------------------


class Line:
    def __init__(self, L, a, c):
        need(all(0 < x < L for x in a) and len(set(a)) == len(a), "positions", L, a)
        need(all(ci >= 0 for ci in c) or ABLATE_NEG, "costs", c)
        self.L, self.a, self.c = L, list(a), list(c)
        self.n = len(a)
        self.Q = sorted(set([0, L] + list(a)))
        self.gaps = list(zip(self.Q, self.Q[1:]))
        self.cost = {x: c[i] for i, x in enumerate(a)}
        self.cost[0] = self.cost[L] = 0
        self.cmin = min(c)
        self.w = a[min(range(self.n), key=lambda i: c[i])]   # a cheapest city: the idle landing
        self.loc = {x: i + 1 for i, x in enumerate(a)}
        self.loc[0], self.loc[L] = 0, self.n + 1
        self.pieces = [(u, v) for u in self.Q for v in self.Q if u < v]

    def flow_instance(self):
        d = list(self.a)
        db = [self.L - x for x in self.a]
        D = [[abs(x - y) if i != j else 0 for j, y in enumerate(self.a)] for i, x in enumerate(self.a)]
        return d, db, D

    def kind(self, q):
        u, v = q
        return "F" if (u, v) == (0, self.L) else ("P" if u == 0 else ("S" if v == self.L else "I"))

    def g(self, pcs):
        """Definition 0.3: the cost of a plane flying the multiset of pieces pcs."""
        f = sum(1 for q in pcs if q == (0, self.L))
        i = sum(1 for q in pcs if self.kind(q) == "I")
        return sum(self.cost[u] + self.cost[v] for u, v in pcs) + self.cmin * (f + max(0, f + 1 - i))

    def coverage(self, cfg):
        return [sum(1 for pcs in cfg for (u, v) in pcs if u <= lo and hi <= v) for lo, hi in self.gaps]


def load(pcs):
    return sum(v - u for u, v in pcs)


ABLATE_NEG = False


# --- walks (Lemmas 1.1 and 1.3) ----------------------------------------------------------------------


def walk_pieces(seq):
    """The backward sweeps of a walk (positions, consecutive ones distinct): its pieces, in order."""
    pcs = []
    i = 0
    r = len(seq) - 1
    while i < r:
        if seq[i + 1] < seq[i]:
            j = i
            while j < r and seq[j + 1] < seq[j]:
                j += 1
            pcs.append((seq[j], seq[i]))
            i = j
        else:
            i += 1
    return pcs


def hubhub(L, seq):
    """Number of maximal monotone runs of the walk from one hub to the other."""
    turns = [0] + [i for i in range(1, len(seq) - 1) if (seq[i] - seq[i - 1]) * (seq[i + 1] - seq[i]) < 0] + [len(seq) - 1]
    return sum(1 for s, e in zip(turns, turns[1:]) if {seq[s], seq[e]} == {0, L})


def walk_cost(I, seq):
    return sum(I.cost[x] for x in seq[1:-1])


def valid_order(order):
    bottoms = [0] + [u for u, v in order]
    tops = [v for u, v in order]
    return all(b < tp for b, tp in zip(bottoms, tops))


def canonical_order(I, pcs):
    """P pieces (top ascending), then I and F pieces (I by bottom ascending; F pieces separated by I pieces
    as far as possible, beginning with an I piece), then S pieces (bottom ascending): Lemma 1.4."""
    L = I.L
    Ps = sorted([q for q in pcs if I.kind(q) == "P"], key=lambda q: q[1])
    Ss = sorted([q for q in pcs if I.kind(q) == "S"], key=lambda q: q[0])
    Is = sorted([q for q in pcs if I.kind(q) == "I"])
    Fs = [q for q in pcs if q == (0, L)]
    mid = []
    it = iter(Is)
    for f in Fs:
        nxt = next(it, None)
        if nxt is not None:
            mid.append(nxt)
        mid.append(f)
    mid += list(it)
    return Ps + mid + Ss


def walk_of(I, order):
    """Landing positions of the walk that flies the pieces in this order; a sweep between the two hubs
    lands once, at a cheapest city."""
    seq = [0]

    def go(y):
        if {seq[-1], y} == {0, I.L}:
            seq.append(I.w)
        seq.append(y)
    for (u, v) in order:
        go(v)
        go(u)
    go(I.L)
    return seq


def duration(seq):
    return sum(abs(y - x) for x, y in zip(seq, seq[1:]))


def crossings(I, seq):
    """(forward, backward) crossings of every gap."""
    fw = [0] * len(I.gaps)
    bw = [0] * len(I.gaps)
    for x, y in zip(seq, seq[1:]):
        for j, (lo, hi) in enumerate(I.gaps):
            if min(x, y) <= lo and hi <= max(x, y):
                (fw if y > x else bw)[j] += 1
    return fw, bw


# --- random instances and configurations ------------------------------------------------------------


def rand_line(rng, nmax=5, Lmax=14, cmax=12):
    n = rng.randint(1, nmax)
    L = rng.randint(n + 1, max(n + 1, Lmax))
    a = sorted(rng.sample(range(1, L), n))
    return Line(L, a, [rng.randint(0, cmax) for _ in range(n)])


def rand_walk(rng, I, steps):
    """A random route from C_I to C_G on the line (no flight between the hubs)."""
    seq = [0]
    for _ in range(steps):
        cand = [x for x in I.Q if x != seq[-1] and {x, seq[-1]} != {0, I.L}]
        seq.append(rng.choice(cand))
    if seq[-1] != I.L:
        if seq[-1] == 0:
            seq.append(rng.choice(I.a))
        seq.append(I.L)
    return seq


def rand_config(rng, I, p, layers, cut=0.5):
    """t - p = layers layers, each cut at a random set of cities; pieces given to random planes."""
    cfg = [[] for _ in range(p)]
    for _ in range(layers):
        cuts = sorted(x for x in I.a if rng.random() < cut)
        pts = [0] + cuts + [I.L]
        for q in zip(pts, pts[1:]):
            cfg[rng.randrange(p)].append(q)
    return [sorted(x) for x in cfg]


def merge(I, pcs):
    """Merge two pieces of one plane where one ends and the other begins (the cost does not grow)."""
    pcs = list(pcs)
    while True:
        hit = None
        for i, (u, v) in enumerate(pcs):
            for j, (u2, v2) in enumerate(pcs):
                if i != j and v == u2 and 0 < v < I.L:
                    hit = (i, j)
                    break
            if hit:
                break
        if not hit:
            return sorted(pcs)
        i, j = hit
        new = (pcs[i][0], pcs[j][1])
        pcs = [q for k, q in enumerate(pcs) if k not in hit] + [new]


# --- the trimming of Lemma 2.1 ------------------------------------------------------------------------


def trim(I, cfg, H, log=None):
    """Lemma 2.1: from pieces with coverage >= H on every gap, exact coverage H; loads and total cost do
    not grow. Every step re-checked."""
    cfg = [list(x) for x in cfg]
    steps = Counter()
    while True:
        cov = I.coverage(cfg)
        need(all(x >= H for x in cov), "coverage below H", cov)
        if all(x == H for x in cov):
            return cfg, steps
        before = sum(I.g(x) for x in cfg)
        gs = [I.g(x) for x in cfg]
        loads = [load(x) for x in cfg]
        total = sum(cov[j] * (hi - lo) for j, (lo, hi) in enumerate(I.gaps))
        j0 = next(j for j, x in enumerate(cov) if x > H)
        j1 = j0
        while j1 + 1 < len(cov) and cov[j1 + 1] > H:
            j1 += 1
        alpha, beta = I.gaps[j0][0], I.gaps[j1][1]
        inside = [(k, i) for k, pcs in enumerate(cfg) for i, (u, v) in enumerate(pcs) if alpha <= u and v <= beta]
        if inside:
            k, i = inside[0]
            del cfg[k][i]
            steps["delete"] += 1
        else:
            need(0 < alpha and beta < I.L, "case 2 needs an interior run", alpha, beta)
            P1 = [(k, i) for k, pcs in enumerate(cfg) for i, (u, v) in enumerate(pcs) if u == alpha]
            P2 = [(k, i) for k, pcs in enumerate(cfg) for i, (u, v) in enumerate(pcs) if v == beta]
            need(P1 and P2, "no piece starts at alpha or ends at beta")
            (k1, i1), (k2, i2) = P1[0], P2[0]
            u1, v1 = cfg[k1][i1]
            u2, v2 = cfg[k2][i2]
            need(v1 > beta and u2 < alpha, "pieces do not span the run")
            kinds = (I.kind(cfg[k1][i1]), I.kind(cfg[k2][i2]))
            if I.cost[alpha] <= I.cost[beta]:
                cfg[k2][i2] = (u2, alpha)
            else:
                cfg[k1][i1] = (beta, v1)
            need((I.kind(cfg[k1][i1]), I.kind(cfg[k2][i2])) == kinds, "kinds changed")
            steps["move"] += 1
        after = sum(I.g(x) for x in cfg)
        need(after <= before, "cost grew", before, after)
        need(all(I.g(x) <= g0 for x, g0 in zip(cfg, gs)), "the cost of a plane grew")
        need(all(load(x) <= l0 for x, l0 in zip(cfg, loads)), "a load grew")
        cov2 = I.coverage(cfg)
        need(sum(cov2[j] * (hi - lo) for j, (lo, hi) in enumerate(I.gaps)) < total, "no progress")


# --- schedules and templates (Theorem B) ---------------------------------------------------------------


def levels(order):
    """(drops, picks): (position, level, piece index) of the top and bottom of every piece."""
    h = 0
    drops, picks = [], []
    for idx, (u, v) in enumerate(order):
        drops.append((v, h, idx))
        h += v - u
        picks.append((u, h, idx))
    return drops, picks


def level_matching(I, orders, rng=None):
    """At every central point, a bijection from the pieces with top x to the pieces with bottom x, as a dict
    (plane, piece index) -> (plane, piece index): the k-th smallest drop level with the k-th smallest pick level
    (the best matching for the level test), or a random bijection if rng is given."""
    D, P = {}, {}
    for k, o in enumerate(orders):
        dr, pk = levels(o)
        for x, h, idx in dr:
            if 0 < x < I.L:
                D.setdefault(x, []).append((h, k, idx))
        for x, h, idx in pk:
            if 0 < x < I.L:
                P.setdefault(x, []).append((h, k, idx))
    match = {}
    for x in set(D) | set(P):
        a, b = sorted(D.get(x, [])), sorted(P.get(x, []))
        need(len(a) == len(b), "tops and bottoms differ at", x)
        if rng is not None:
            rng.shuffle(b)
        for (h1, k1, i1), (h2, k2, i2) in zip(a, b):
            match[(k1, i1)] = (k2, i2)
    return match


def late_links(I, orders, match=None):
    """The number of late links (drop level > pick level) of the matching (the level-sorted one by default)."""
    match = level_matching(I, orders) if match is None else match
    lev = {}
    for k, o in enumerate(orders):
        dr, pk = levels(o)
        for x, h, idx in dr:
            lev[("d", k, idx)] = h
        for x, h, idx in pk:
            lev[("p", k, idx)] = h
    return sum(1 for (k1, i1), (k2, i2) in match.items() if lev[("d", k1, i1)] > lev[("p", k2, i2)])


def template(I, t, p, orders, match=None):
    """The earliest-start template of the schedule (orders, and the matching `match` from the pieces with a
    central top to the pieces with that bottom; by default the level-sorted one): every forward sweep carries
    one passenger. Returns (routes, journeys, makespan) in flowplan's format, or None if the precedence graph has
    a cycle."""
    L = I.L
    walks = [walk_of(I, o) for o in orders]
    # events: for each plane, its landing sequence; forward sweeps are maximal runs between turns
    sweeps = []      # (plane, first leg, last leg, from, to)
    for k, seq in enumerate(walks):
        turns = [0] + [i for i in range(1, len(seq) - 1) if (seq[i] - seq[i - 1]) * (seq[i + 1] - seq[i]) < 0] + [len(seq) - 1]
        for s, e in zip(turns, turns[1:]):
            if seq[e] > seq[s]:
                sweeps.append((k, s, e - 1, seq[s], seq[e]))
    # the forward sweep that ends at the top of piece idx of plane k is plane k's sweep number idx
    # (sweep 0 from C_I to the first top); the sweep that starts at its bottom is number idx + 1
    by_plane = {}
    for s in sweeps:
        by_plane.setdefault(s[0], []).append(s)
    for k in range(p):
        need(len(by_plane.get(k, [])) == len(orders[k]) + 1, "sweeps of plane", k)
    match = level_matching(I, orders) if match is None else match
    # the sweep ending at the top of (k1, i1) -> the sweep starting at the bottom of (k2, i2)
    nxt = {(k1, i1): (k2, i2 + 1) for (k1, i1), (k2, i2) in match.items()}
    # earliest-start times by event simulation (a plane waits at a bottom until its passenger is there)
    nleg = [len(seq) - 1 for seq in walks]
    dep = [[None] * nleg[k] for k in range(p)]
    arrive_top = {}   # (plane, piece idx) -> time the passenger is dropped
    need_pas = {}     # (plane, sweep idx) -> (plane, piece idx) whose drop it waits for
    for (k1, i1), (k2, j2) in nxt.items():
        need_pas[(k2, j2)] = (k1, i1)
    # map each leg to its sweep index
    sweep_of_leg = [dict() for _ in range(p)]
    first_leg = {}
    for k in range(p):
        for j, s in enumerate(by_plane[k]):
            for leg in range(s[1], s[2] + 1):
                sweep_of_leg[k][leg] = j
            first_leg[(k, j)] = s[1]
    pos_leg = [0] * p
    clock = [0] * p
    changed = True
    while changed:
        changed = False
        for k in range(p):
            seq = walks[k]
            while pos_leg[k] < nleg[k]:
                leg = pos_leg[k]
                j = sweep_of_leg[k].get(leg)
                start = clock[k]
                if j is not None and first_leg[(k, j)] == leg and (k, j) in need_pas:
                    src = need_pas[(k, j)]
                    if src not in arrive_top:
                        break
                    start = max(start, arrive_top[src])
                dep[k][leg] = start
                clock[k] = start + abs(seq[leg + 1] - seq[leg])
                pos_leg[k] += 1
                changed = True
                # a top reached at the end of a forward sweep: the drop of piece j
                if j is not None and by_plane[k][j][2] == leg and j < len(orders[k]):
                    arrive_top[(k, j)] = clock[k]
    if any(pos_leg[k] < nleg[k] for k in range(p)):
        return None
    routes = [[(I.loc[seq[i]], I.loc[seq[i + 1]], dep[k][i], dep[k][i] + abs(seq[i + 1] - seq[i])) for i in range(len(seq) - 1)] for k, seq in enumerate(walks)]
    journeys = []
    for (k, j) in [(k, 0) for k in range(p)] + [(k, idx + 1) for k, o in enumerate(orders) for idx, (u, v) in enumerate(o) if u == 0]:
        legs = []
        cur = (k, j)
        while True:
            kk, jj = cur
            s = by_plane[kk][jj]
            legs += [(kk, leg) for leg in range(s[1], s[2] + 1)]
            if s[4] == L:
                break
            cur = nxt[(kk, jj)]
        journeys.append(legs)
    need(len(journeys) == t, "passengers", len(journeys), t)
    return routes, journeys, max(r[-1][3] for r in routes)


def heaviest_chain(I, orders, match=None):
    """Theorem B(a) on a line: L + 2 * (the largest sum of level windows along a chain of hand-overs), for the
    matching `match` (by default the level-sorted one); None if the precedence graph has a cycle. A chain starts on a
    plane at level 0, stays on it up to a drop, jumps to the matched pick on another plane, and so on, and
    ends at the end of a plane; its windows are the level intervals spent on each plane."""
    p = len(orders)
    ev = []          # per plane: list of (kind, level, piece idx)
    D, P = {}, {}
    for k, o in enumerate(orders):
        e = [("start", 0, None)]
        h = 0
        for idx, (u, v) in enumerate(o):
            if 0 < v < I.L:
                e.append(("drop", h, idx))
                D.setdefault(v, []).append((h, k, idx))
            h += v - u
            if 0 < u < I.L:
                e.append(("pick", h, idx))
                P.setdefault(u, []).append((h, k, idx))
        e.append(("end", h, None))
        ev.append(e)
    match = level_matching(I, orders) if match is None else match
    src = {v: k for k, v in match.items()}
    A = {}
    bound = sum(load(o) for o in orders) + 1
    for _ in range(sum(len(e) for e in ev) + 2):
        changed = False
        for k, e in enumerate(ev):
            prev = None
            for kind, h, idx in e:
                val = h if prev is None else A[(k, prev[0], prev[2])] + (h - prev[1])
                val = max(val, h)
                if kind == "pick" and (k, idx) in src:
                    k1, i1 = src[(k, idx)]
                    if (k1, "drop", i1) in A:
                        val = max(val, A[(k1, "drop", i1)])
                    else:
                        val = None
                if val is None:
                    break
                if A.get((k, kind, idx)) != val:
                    A[(k, kind, idx)] = val
                    changed = True
                prev = (kind, h, idx)
        if not changed:
            break
        if any(v > bound * 2 for v in A.values()):
            return None
    if changed or any((k, "end", None) not in A for k in range(p)):
        return None
    return I.L + 2 * max(A[(k, "end", None)] for k in range(p))


def chunk_config(I, t, p, rng):
    """Corollary 3.3: cut the virtual walk (t - p laps from L down to 0) into p consecutive chunks at
    points; returns (configuration, the cut matching) or None if the random cut points are not points of Q."""
    H = t - p
    total = H * I.L
    cuts = sorted(rng.sample(range(1, total), p - 1)) if total > p - 1 else None
    if cuts is None:
        return None
    if any((I.L - (s % I.L)) % I.L not in I.Q and s % I.L != 0 for s in cuts):
        return None
    bounds = [0] + cuts + [total]
    cfg = []
    for s, e in zip(bounds, bounds[1:]):
        pcs = []
        x = s
        while x < e:
            lap_end = (x // I.L + 1) * I.L
            y = min(e, lap_end)
            top = I.L - (x - (x // I.L) * I.L)
            bottom = I.L - (y - (x // I.L) * I.L)
            pcs.append((bottom, top))
            x = y
        cfg.append(sorted(pcs))
    # the matching of Corollary 3.3: at a central cut, the last piece of a chunk (canonical order) to the first
    # piece of the next one
    cut = {}
    for k in range(p - 1):
        a, b = canonical_order(I, cfg[k]), canonical_order(I, cfg[k + 1])
        if a and b and 0 < a[-1][0] < I.L:
            need(b[0][1] == a[-1][0], "chunk cut")
            cut[(k + 1, 0)] = (k, len(a) - 1)
    return cfg, cut


# --- exact models (ortools) ---------------------------------------------------------------------------

TL = float(os.environ.get("LINE_TL", 600))


def _cp_solve(m, limit=None, accept_feasible=False, deterministic=None):
    from ortools.sat.python import cp_model
    s = cp_model.CpSolver()
    s.parameters.num_workers = 1
    s.parameters.max_time_in_seconds = limit or TL
    if deterministic is not None:
        s.parameters.max_deterministic_time = deterministic
    st = s.Solve(m)
    if st == cp_model.INFEASIBLE:
        return None
    if st == cp_model.FEASIBLE and accept_feasible:
        return s
    if st != cp_model.OPTIMAL:
        raise Unfinished("CP-SAT did not finish within %g s" % (limit or TL))
    return s


class Unfinished(RuntimeError):
    pass


def model_F(I, t, p, M, exact=False):
    """F(M): flowplan's integer flow model (plane and passenger flows in the time-expanded network,
    passengers <= planes on every flight arc), built here so that `exact` can add Conjecture D's
    constraint: the planes cross every gap backwards exactly t - p times. Returns None or
    (cost, routes, journeys), the plan simulated by flowplan.simulate."""
    from ortools.sat.python import cp_model
    d, db, D = I.flow_instance()
    n, arcs, out_arcs, in_arcs, nodes = FP._structure(d, db, D, t, p, M)
    G = n + 1
    m = cp_model.CpModel()
    y = [m.NewIntVar(0, p, "") for _ in arcs]
    z = [m.NewIntVar(0, 0 if fl and (b == 0 or x == G) else t, "") for (x, ta, b, tb, fl) in arcs]
    for var, units in ((y, p), (z, t)):
        for node in nodes:
            rhs = units if node == (0, 0) else (-units if node == (G, M) else 0)
            m.Add(sum(var[k] for k in out_arcs.get(node, [])) - sum(var[k] for k in in_arcs.get(node, [])) == rhs)
    for k, arc in enumerate(arcs):
        if arc[4]:
            m.Add(z[k] <= y[k])
    pos = lambda x: 0 if x == 0 else (I.L if x == G else I.a[x - 1])
    if exact:
        for lo, hi in I.gaps:
            m.Add(sum(y[k] for k, (u, tu, v, tv, fl) in enumerate(arcs) if fl and pos(u) >= hi and pos(v) <= lo) == t - p)
    m.Minimize(sum(FP._landing_cost(I.c, n, arc) * y[k] for k, arc in enumerate(arcs)))
    s = _cp_solve(m)
    if s is None:
        return None
    yv = [s.Value(v) for v in y]
    zv = [s.Value(v) for v in z]
    cost = round(s.ObjectiveValue())
    routes, journeys = FP.decompose(n, arcs, yv, zv, p, t, M)
    cc, mm = FP.simulate(d, db, I.c, D, t, p, routes, journeys)
    need(cc == cost and mm <= M, "simulation", cc, cost, mm, M)
    return cost, routes, journeys


def model_walks(I, t, p, M, static_pax):
    """CR(M) (static_pax False): p walks within M whose backward crossings cover every gap >= t - p times;
    R_te(M) (static_pax True): p walks within M and a static passenger flow of t units, passengers <=
    planes on every flight (the flow paper's Definition 0.1). Returns None or the least cost."""
    from ortools.sat.python import cp_model
    d, db, D = I.flow_instance()
    n, arcs, out_arcs, in_arcs, nodes = FP._structure(d, db, D, t, p, M)
    G = n + 1
    m = cp_model.CpModel()
    y = [m.NewIntVar(0, p, "") for _ in arcs]
    for node in nodes:
        rhs = p if node == (0, 0) else (-p if node == (G, M) else 0)
        m.Add(sum(y[k] for k in out_arcs.get(node, [])) - sum(y[k] for k in in_arcs.get(node, [])) == rhs)
    pos = lambda x: 0 if x == 0 else (I.L if x == G else I.a[x - 1])
    if static_pax:
        flights = sorted({(u, v) for (u, tu, v, tv, fl) in arcs if fl and v != 0 and u != G})
        z = {f: m.NewIntVar(0, t, "") for f in flights}
        for x in range(n + 2):
            m.Add(sum(z[f] for f in flights if f[0] == x) - sum(z[f] for f in flights if f[1] == x) == (t if x == 0 else (-t if x == G else 0)))
        for f in flights:
            m.Add(z[f] <= sum(y[k] for k, (u, tu, v, tv, fl) in enumerate(arcs) if fl and (u, v) == f))
    else:
        for lo, hi in I.gaps:
            m.Add(sum(y[k] for k, (u, tu, v, tv, fl) in enumerate(arcs) if fl and pos(u) >= hi and pos(v) <= lo) >= t - p)
    m.Minimize(sum(FP._landing_cost(I.c, n, arc) * y[k] for k, arc in enumerate(arcs)))
    s = _cp_solve(m)
    return None if s is None else round(s.ObjectiveValue())


def piece_program(I, t, p, K):
    """E at level K (loads <= K): the integer program of section 6 over the multisets of pieces. Returns
    None or (cost, configuration)."""
    from ortools.sat.python import cp_model
    H = t - p
    m = cp_model.CpModel()
    nv = {(k, q): m.NewIntVar(0, H, "") for k in range(p) for q in I.pieces}
    for lo, hi in I.gaps:
        m.Add(sum(nv[k, q] for k in range(p) for q in I.pieces if q[0] <= lo and hi <= q[1]) == H)
    loads, costs = [], []
    for k in range(p):
        ld = sum((q[1] - q[0]) * nv[k, q] for q in I.pieces)
        m.Add(ld <= K)
        loads.append(ld)
        f = nv[k, (0, I.L)]
        i = sum(nv[k, q] for q in I.pieces if I.kind(q) == "I")
        zk = m.NewIntVar(0, H + 1, "")
        m.Add(zk >= f + 1 - i)
        costs.append(sum((I.cost[q[0]] + I.cost[q[1]]) * nv[k, q] for q in I.pieces) + I.cmin * (f + zk))
    for k in range(p - 1):
        m.Add(loads[k] >= loads[k + 1])
    m.Minimize(sum(costs))
    s = _cp_solve(m)
    if s is None:
        return None
    cfg = [sorted(q for q in I.pieces for _ in range(s.Value(nv[k, q]))) for k in range(p)]
    cost = sum(I.g(x) for x in cfg)
    need(cost == round(s.ObjectiveValue()), "piece program cost")
    need(I.coverage(cfg) == [t - p] * len(I.gaps), "piece program coverage")
    return cost, cfg


def plane_table(I, H, K):
    """Section 6: for every coverage vector (entries <= H) of one plane with load <= K, the least cost g of a
    multiset of pieces with that coverage (enumeration of the multisets)."""
    best = {}
    P = I.pieces
    gl = [hi - lo for lo, hi in I.gaps]

    def cov_of(q):
        return tuple(1 if q[0] <= lo and hi <= q[1] else 0 for lo, hi in I.gaps)
    cv = [cov_of(q) for q in P]

    def rec(i, cov, ld, pcs):
        if i == len(P):
            key = tuple(cov)
            g = I.g(pcs)
            if g < best.get(key, math.inf):
                best[key] = g
            return
        rec(i + 1, cov, ld, pcs)
        q = P[i]
        cnt = 0
        cov2 = list(cov)
        while True:
            cnt += 1
            ld2 = ld + cnt * (q[1] - q[0])
            if ld2 > K:
                break
            cov2 = [x + y for x, y in zip(cov2, cv[i])]
            if any(x > H for x in cov2):
                break
            rec(i + 1, cov2, ld2, pcs + [q] * cnt)
    rec(0, [0] * len(I.gaps), 0, [])
    return best


def E_dp(I, t, p, K):
    """Section 6: E at level K by a dynamic programme over the planes on coverage vectors."""
    H = t - p
    tab = plane_table(I, H, K)
    dp = {tuple([0] * len(I.gaps)): 0}
    for _ in range(p):
        nd = {}
        for s, cs in dp.items():
            for v, cv in tab.items():
                s2 = tuple(x + y for x, y in zip(s, v))
                if any(x > H for x in s2):
                    continue
                if cs + cv < nd.get(s2, math.inf):
                    nd[s2] = cs + cv
        dp = nd
    return dp.get(tuple([H] * len(I.gaps)))


# --- mode lemmas ---------------------------------------------------------------------------------------


def run_lemmas(trials, seed):
    rng = random.Random(seed)
    cnt = Counter()
    for _ in range(trials):
        I = rand_line(rng)
        # Lemma 1.1 and Lemma 1.3 on a random walk
        seq = rand_walk(rng, I, rng.randint(1, 12))
        fw, bw = crossings(I, seq)
        need(all(f - b == 1 for f, b in zip(fw, bw)), "Lemma 1.1 crossings", seq)
        B = sum(b * (hi - lo) for b, (lo, hi) in zip(bw, I.gaps))
        need(duration(seq) == I.L + 2 * B, "Lemma 1.1 duration", seq)
        pcs = walk_pieces(seq)
        need([sum(1 for u, v in pcs if u <= lo and hi <= v) for lo, hi in I.gaps] == bw, "pieces cover the backward crossings")
        need(load(pcs) == B, "pieces load")
        f = sum(1 for q in pcs if q == (0, I.L))
        i = sum(1 for q in pcs if I.kind(q) == "I")
        need(hubhub(I.L, seq) >= f + max(0, f + 1 - i), "hub-to-hub sweeps", seq)
        need(walk_cost(I, seq) >= I.g(pcs), "Lemma 1.3 lower bound", seq, pcs)
        order = canonical_order(I, pcs)
        need(valid_order(order), "canonical order not valid", order)
        w = walk_of(I, order)
        need(sorted(walk_pieces(w)) == sorted(pcs), "canonical walk flies other pieces")
        need(walk_cost(I, w) == I.g(pcs) and duration(w) == duration(seq), "canonical walk cost or duration")
        need(hubhub(I.L, w) == f + max(0, f + 1 - i), "canonical hub-to-hub count")
        cnt["walks"] += 1
        cnt["pieces"] += len(pcs)
        cnt["I pieces"] += i
        cnt["F pieces"] += f
        cnt["walks costing more than g"] += walk_cost(I, seq) > I.g(pcs)
        # diagonal flights: repeat some central positions, with durations >= 0
        seq2, extra = [seq[0]], 0
        for x in seq[1:]:
            seq2.append(x)
            while 0 < x < I.L and rng.random() < 0.2:
                seq2.append(x)
                extra += rng.randint(0, 3)
        if len(seq2) > len(seq):
            cnt["walks with diagonal flights"] += 1
            need(duration(seq2) + extra >= I.L + 2 * B, "Lemma 1.1 with diagonal flights")
            red = [x for i, x in enumerate(seq2) if i == 0 or x != seq2[i - 1]]
            need(red == seq and walk_cost(I, seq2) >= walk_cost(I, red), "deleting diagonal flights")
        # Lemma 2.1 on a random family with coverage >= H
        p = rng.randint(1, 5)
        H = rng.randint(0, 4)
        cfg = rand_config(rng, I, p, H, rng.choice([0.2, 0.5, 0.8]))
        for _ in range(rng.randint(0, 6)):     # extra pieces: over-coverage
            u, v = sorted(rng.sample(I.Q, 2))
            cfg[rng.randrange(p)].append((u, v))
        before = sum(I.g(x) for x in cfg)
        out, steps = trim(I, cfg, H)
        need(I.coverage(out) == [H] * len(I.gaps), "Lemma 2.1 exact")
        need(sum(I.g(x) for x in out) <= before, "Lemma 2.1 cost")
        cnt["trimmed families"] += 1
        cnt["deletions"] += steps["delete"]
        cnt["moves to the cheaper end"] += steps["move"]
        cnt["families made strictly cheaper"] += sum(I.g(x) for x in out) < before
    print(f"lemmas: {dict(cnt)}; every claim holds")


# --- mode templates -------------------------------------------------------------------------------------


def random_order(rng, pcs):
    """A random order of the pieces (Definition 0.5), by a randomised depth-first search: at every step a random
    remaining piece whose top is above the current bottom. One exists (the pieces sorted by bottom form an
    order), so the search always succeeds."""
    pcs = list(pcs)

    def rec(bottom, rest):
        if not rest:
            return []
        idx = [i for i, q in enumerate(rest) if q[1] > bottom]
        rng.shuffle(idx)
        tried = set()
        for i in idx:
            if rest[i] in tried:
                continue
            tried.add(rest[i])
            tail = rec(rest[i][0], rest[:i] + rest[i + 1:])
            if tail is not None:
                return [rest[i]] + tail
        return None
    o = rec(0, pcs)
    need(o is not None and valid_order(o), "random order")
    return o


def check_schedule(I, t, p, cfg, cnt, tag, rng=None):
    """Theorem B on the canonical schedule (level-sorted matching), or, with rng, on random valid orders and
    a random matching."""
    if rng is None:
        orders = [canonical_order(I, x) for x in cfg]
        match = None
    else:
        orders = [random_order(rng, x) for x in cfg]
        match = level_matching(I, orders, rng)
    if any(0 < v < I.L for x in cfg for (u, v) in x):
        cnt[tag + " with a central link"] += 1
    need(all(valid_order(o) for o in orders), "order")
    B = [load(x) for x in cfg]
    late = late_links(I, orders, match)
    res = template(I, t, p, orders, match)
    hc = heaviest_chain(I, orders, match)
    d, db, D = I.flow_instance()
    if res is None:
        need(hc is None, "cycle not seen by the chain value")
        need(late > 0, "a cycle without late link")
        cnt[tag + " cyclic"] += 1
        return
    routes, journeys, ms = res
    cc, mm = FP.simulate(d, db, I.c, D, t, p, routes, journeys)
    need(cc == sum(walk_cost(I, walk_of(I, o)) for o in orders), "template cost", cc)
    if rng is None:
        need(cc == sum(I.g(x) for x in cfg), "canonical template cost", cc)
    need(mm == ms == hc, "template makespan against the heaviest chain", mm, ms, hc)
    if rng is None and len(cfg) == 1:
        need(late == 0, "Corollary 12.6: a one-plane configuration with a late link in canonical order", cfg)
        cnt[tag + " with one plane (no late link, Corollary 12.6)"] += 1
    if late == 0:
        need(mm == I.L + 2 * max(B), "no late link but makespan", mm)
        cnt[tag + " without late link (makespan L + 2 max B)"] += 1
    else:
        need(mm >= I.L + 2 * max(B), "makespan below the loads")
        cnt[tag + " with a late link"] += 1
        cnt[tag + " with a late link and makespan > L + 2 max B"] += mm > I.L + 2 * max(B)
    cnt[tag + " templates simulated"] += 1


def run_templates(trials, seed):
    rng = random.Random(seed)
    cnt = Counter()
    for _ in range(trials):
        I = rand_line(rng, nmax=5, Lmax=14)
        p = rng.randint(1, 6)
        H = rng.randint(1, 5)
        t = p + H
        cfg = rand_config(rng, I, p, H, rng.choice([0.2, 0.5, 0.8]))
        check_schedule(I, t, p, cfg, cnt, "random")
        check_schedule(I, t, p, [merge(I, x) for x in cfg], cnt, "merged")
        # visit configurations: every layer cut at one city at most (no piece of kind I)
        vis = [[] for _ in range(p)]
        for _ in range(H):
            if rng.random() < 0.15:
                vis[rng.randrange(p)].append((0, I.L))
            else:
                x = rng.choice(I.a)
                vis[rng.randrange(p)].append((0, x))
                vis[rng.randrange(p)].append((x, I.L))
        check_schedule(I, t, p, [sorted(x) for x in vis], cnt, "visit")
        check_schedule(I, t, p, cfg, cnt, "random orders and matching", rng)
        check_schedule(I, t, p, [merge(I, x) for x in cfg], cnt, "merged, random orders and matching", rng)
        check_schedule(I, t, p, [sorted(x) for x in vis], cnt, "visit, random orders and matching", rng)
        if p >= 2:
            ch = chunk_config(I, t, p, rng)
            if ch is not None:
                ch, cut = ch
                need(I.coverage(ch) == [H] * len(I.gaps), "chunk coverage")
                orders = [canonical_order(I, x) for x in ch]
                need(late_links(I, orders, cut) == 0, "chunk configuration with a late link at a cut", ch)
                res = template(I, t, p, orders, cut)
                need(res is not None and res[2] == I.L + 2 * max(load(x) for x in ch), "chunk template", ch)
                d, db, D = I.flow_instance()
                cc, mm = FP.simulate(d, db, I.c, D, t, p, res[0], res[1])
                need(cc == sum(I.g(x) for x in ch) and mm == res[2], "chunk plan")
                cnt["chunk configurations, cut matching without late link, plan simulated"] += 1
                cnt["chunk configurations with a central cut"] += bool(cut)
                check_schedule(I, t, p, ch, cnt, "chunk")
    print(f"templates: {dict(sorted(cnt.items()))}; every claim holds")


# --- mode fronts (ortools) -----------------------------------------------------------------------------


def plan_coverage(I, routes):
    """Lemma 1.2 on a plan: backward crossings of every gap, summed over the planes."""
    pos = {0: 0, I.n + 1: I.L}
    pos.update({i + 1: x for i, x in enumerate(I.a)})
    cov = [0] * len(I.gaps)
    for legs in routes:
        for (u, v, _, _) in legs:
            for j, (lo, hi) in enumerate(I.gaps):
                if pos[v] <= lo and hi <= pos[u]:
                    cov[j] += 1
    return cov


def front_instance(task):
    try:
        return _front_instance(task)
    except Unfinished as ex:
        k, L, a, c, t, p, use_dp = task
        return dict(k=k, L=L, a=a, c=c, t=t, p=p, rows=[], unfinished=str(ex))


def _front_instance(task):
    k, L, a, c, t, p, use_dp = task
    I = Line(L, a, c)
    target = (2 * t - p) * min(c)
    M = math.ceil((2 * t - p) * L / p)      # the work bound (Proposition 3.7 of the note)
    rows = []
    while True:
        K = (M - L) // 2
        f = model_F(I, t, p, M)
        r = model_walks(I, t, p, M, True)
        cr = model_walks(I, t, p, M, False)
        pp = piece_program(I, t, p, K)
        e = pp and pp[0]
        need(e == r == cr, "Theorem A: E, R_te, CR differ", L, a, c, t, p, M, e, r, cr)
        if use_dp:
            need(E_dp(I, t, p, K) == (math.inf if e is None else e) or (e is None and E_dp(I, t, p, K) is None), "dynamic programme", e)
        need(f is None or (e is not None and e <= f[0]), "Theorem A: E above F", L, a, c, t, p, M)
        if f is not None:
            need(all(x >= t - p for x in plan_coverage(I, f[1])), "Lemma 1.2 on a plan of F")
        fe = model_F(I, t, p, M, exact=True)
        cert = level = None
        if pp is not None:
            orders = [canonical_order(I, x) for x in pp[1]]
            level = late_links(I, orders) == 0
            res = template(I, t, p, orders)
            cert = False
            if res is not None and res[2] <= M:
                routes, journeys, ms = res
                d, db, D = I.flow_instance()
                cc, mm = FP.simulate(d, db, I.c, D, t, p, routes, journeys)
                need(cc == e and mm == ms <= M, "certificate plan")
                need(f is not None and f[0] == e, "certificate but F above E")
                cert = True
            need(cert or not level, "level test passed but no certificate")
        rows.append((M, f and f[0], e, fe and fe[0], cert, level))
        if f is not None and f[0] == target:
            break
        M += 1
    return dict(k=k, L=L, a=a, c=c, t=t, p=p, rows=rows)


def run_fronts(count, seed, pmax=5, nmax=5, Lmax=12, tmax=10, procs=1):
    rng = random.Random(seed)
    tasks = []
    for k in range(count):
        p = rng.randint(1, pmax)
        n = rng.randint(1, nmax)
        L = rng.randint(n + 1, max(n + 1, Lmax))
        a = sorted(rng.sample(range(1, L), n))
        c = [rng.randint(0, 12) for _ in range(n)]
        t = rng.randint(p, max(p, min(tmax, 2 * p + 2)))
        use_dp = n <= 3 and t - p <= 3 and L <= 10
        tasks.append((k, L, a, c, t, p, use_dp))
    if procs > 1:
        import multiprocessing as mp
        with mp.Pool(procs) as pool:
            res = list(pool.imap_unordered(front_instance, tasks))
    else:
        res = [front_instance(x) for x in tasks]
    unf = [r for r in res if r.get("unfinished")]
    res = [r for r in res if not r.get("unfinished")]
    if unf:
        print(f"fronts: {len(unf)} instances left out, a solve did not finish:", [(r["L"], r["a"], r["c"], r["t"], r["p"]) for r in unf])
    done = {r["k"] for r in res}
    lv = sum(len(r["rows"]) for r in res)
    fin = [row for r in res for row in r["rows"] if row[1] is not None]
    pts = sum(1 for r in res for i, row in enumerate(r["rows"]) if row[1] is not None and (i == 0 or row[1] != r["rows"][i - 1][1]))
    fe = sum(1 for r in res for row in r["rows"] if row[1] != row[2])
    print(f"fronts: {len(res)} instances, {lv} levels ({len(fin)} with a plan), {pts} front points; "
          f"E = CR = R_te <= F at every level; F = E at {lv - fe} levels, F > E at {fe}; "
          f"F = F_E at {sum(1 for r in res for row in r['rows'] if row[1] == row[3])} levels "
          f"({sum(1 for r in res for row in r['rows'] if row[1] == row[3] and row[1] is not None)} of them finite); "
          f"certificate (template of the canonical schedule of the configuration found within M) at "
          f"{sum(1 for r in res for row in r['rows'] if row[4])} of {sum(1 for r in res for row in r['rows'] if row[2] is not None)} levels with E finite "
          f"(level test without waiting: {sum(1 for r in res for row in r['rows'] if row[5])}); "
          f"dynamic programme checked on {sum(1 for x in tasks if x[6] and x[0] in done)} instances")
    for r in res:
        bad = [row for row in r["rows"] if row[1] != row[2]]
        if bad:
            print("  F > E:", r["L"], r["a"], r["c"], "t =", r["t"], "p =", r["p"], "levels (M, F, E, F_E):", [row[:4] for row in bad])


# --- mode harmful (ortools) and highs ----------------------------------------------------------------

PROP_C = dict(L=12, a=[2, 3, 5], t=5, p=3, M=28)
EX_43 = dict(L=10, a=[3, 6, 7, 8], t=7, p=5, M=18)


def all_configs(I, t, p, K):
    """Every line configuration with loads <= K (up to the order of the planes)."""
    H = t - p
    per = []
    P = I.pieces

    def rec(i, cov, ld, pcs):
        if i == len(P):
            per.append((tuple(cov), tuple(pcs)))
            return
        rec(i + 1, cov, ld, pcs)
        q = P[i]
        c2 = list(cov)
        cnt = 0
        while True:
            cnt += 1
            if ld + cnt * (q[1] - q[0]) > K:
                break
            c2 = [x + (1 if q[0] <= lo and hi <= q[1] else 0) for x, (lo, hi) in zip(c2, I.gaps)]
            if any(x > H for x in c2):
                break
            rec(i + 1, c2, ld + cnt * (q[1] - q[0]), pcs + [q] * cnt)
    rec(0, [0] * len(I.gaps), 0, [])
    out = []
    target = tuple([H] * len(I.gaps))

    def comb(start, k, cov, chosen):
        if k == 0:
            if cov == target:
                out.append([list(x[1]) for x in chosen])
            return
        for j in range(start, len(per)):
            c2 = tuple(x + y for x, y in zip(cov, per[j][0]))
            if any(x > H for x in c2):
                continue
            comb(j, k - 1, c2, chosen + [per[j]])
    comb(0, p, tuple([0] * len(I.gaps)), [])
    return out


def turn_count_impossible(I, orders, slack):
    """Lemma 3.1: in a plan whose backward crossings cover every gap exactly t - p times, normalized as in
    Lemma 3.1(b), the j-th departure from a minimum turn at a city is no earlier than the j-th arrival at a
    maximum turn there (Proposition C and Example 4.3 apply it to the normalized plan). With planes
    flying their walks with total waiting at most `slack` (per plane), arrivals at maxima are no earlier
    than without waiting and departures from minima no later than the no-wait time plus the slack.
    Returns a city where even this fails (so no such plan exists), or None."""
    arr, dep = {}, {}
    for k, o in enumerate(orders):
        seq = walk_of(I, o)
        clock = 0
        for i in range(1, len(seq) - 1):
            clock += abs(seq[i] - seq[i - 1])
            x = seq[i]
            if 0 < x < I.L and seq[i - 1] < x > seq[i + 1]:
                arr.setdefault(x, []).append(clock)
            if 0 < x < I.L and seq[i - 1] > x < seq[i + 1]:
                dep.setdefault(x, []).append(clock + slack[k])
    for x in arr:
        for u, v in zip(sorted(arr[x]), sorted(dep[x])):
            if v < u:
                return x
    return None


def check_harmful(spec, rng):
    L, a, t, p, M = spec["L"], spec["a"], spec["t"], spec["p"], spec["M"]
    I = Line(L, a, [1] * len(a))
    K = (M - L) // 2
    need(p * K == (t - p) * L, "the example has no spare load")
    cfgs = all_configs(I, t, p, K)
    print(f"  L = {L}, positions {a}, t = {t}, p = {p}: every line configuration with loads <= {K}: {len(cfgs)}")
    for cf in cfgs:
        need(all(load(x) == K for x in cf), "a plane with spare load")
        print("    ", cf)
    for slack_total in (0, 1):
        for cf in cfgs:
            pieces_orders = [[list(o) for o in itertools.permutations(x) if valid_order(o)] for x in cf]
            for combo in itertools.product(*pieces_orders):
                city = turn_count_impossible(I, combo, [slack_total] * p)
                need(city is not None, "an order passes the turn count", combo)
        print(f"  makespan {M + slack_total}: every valid order of every configuration fails the turn count of Lemma 3.1")
    for _ in range(3):
        c = [rng.randint(0, 12) for _ in a]
        J = Line(L, a, c)
        vals = [model_F(J, t, p, m) for m in (M, M + 1)]
        need(vals == [None, None], "CP-SAT finds a plan at", M)
        e = piece_program(J, t, p, K)
        r = model_walks(J, t, p, M, True)
        need(e is not None and e[0] == r, "E = R_te at the level")
        m2 = M + 2
        while model_F(J, t, p, m2) is None:
            m2 += 1
        print(f"  costs {c}: E({M}) = R_te({M}) = {e[0]}; F({M}) = F({M + 1}) = infinity (CP-SAT); least makespan {m2}, F({m2}) = {model_F(J, t, p, m2)[0]}")


def run_harmful():
    rng = random.Random(1)
    print("Proposition C")
    check_harmful(PROP_C, rng)
    print("Example 4.3")
    check_harmful(EX_43, rng)


def run_highs():
    for spec in (PROP_C, EX_43):
        L, a, t, p, M = spec["L"], spec["a"], spec["t"], spec["p"], spec["M"]
        I = Line(L, a, list(range(1, len(a) + 1)))
        d, db, D = I.flow_instance()
        vals = []
        for m in (M, M + 1, M + 2):
            r = FP.min_cost(d, db, I.c, D, t, p, m)
            if r is not None:
                cc, mm = FP.simulate(d, db, I.c, D, t, p, r[1], r[2])
                need(cc == r[0] and mm <= m, "HiGHS plan")
            vals.append(None if r is None else r[0])
        need(vals[0] is None and vals[1] is None, "HiGHS finds a plan")
        print(f"highs: L = {L}, positions {a}, t = {t}, p = {p}, costs {I.c}: F({M}), F({M + 1}), F({M + 2}) = {vals}")


# --- mode search (ortools) -------------------------------------------------------------------------------


def least_load(I, t, p):
    from ortools.sat.python import cp_model
    H = t - p
    m = cp_model.CpModel()
    nv = {(k, q): m.NewIntVar(0, H, "") for k in range(p) for q in I.pieces}
    for lo, hi in I.gaps:
        m.Add(sum(nv[k, q] for k in range(p) for q in I.pieces if q[0] <= lo and hi <= q[1]) == H)
    K = m.NewIntVar(0, H * I.L, "")
    for k in range(p):
        m.Add(sum((q[1] - q[0]) * nv[k, q] for q in I.pieces) <= K)
    m.Minimize(K)
    s = _cp_solve(m)
    return int(s.Value(K))


def search_one(task):
    L, a, t, p = task
    I = Line(L, a, [0] * len(a))
    K = least_load(I, t, p)
    return (L, a, t, p, K, model_F(I, t, p, L + 2 * K) is not None)


def run_search(p, n, Lmax, tmax, procs=1):
    tasks = [(L, list(a), t, p) for L in range(n + 1, Lmax + 1) for a in itertools.combinations(range(1, L), n) for t in range(p + 1, tmax + 1)]
    if procs > 1:
        import multiprocessing as mp
        with mp.Pool(procs) as pool:
            res = list(pool.imap_unordered(search_one, tasks, chunksize=4))
    else:
        res = [search_one(x) for x in tasks]
    bad = sorted(r for r in res if not r[5])
    print(f"search: p = {p}, n = {n}, L <= {Lmax}, p < t <= {tmax}: {len(res)} instances, least makespan above L + 2K* on {len(bad)}")
    for r in bad:
        print("   L = %d, positions %s, t = %d, p = %d, K* = %d" % r[:5])


# --- mode ablate ---------------------------------------------------------------------------------------

EX_72 = dict(L=20, a=[4, 5, 6, 7, 10, 14, 15], cfg=[[(0, 4), (5, 6)], [(6, 7), (10, 14)], [(4, 5), (7, 10), (14, 15)], [(15, 20)]])


def run_ablate(trials, seed):
    global ABLATE_NEG
    rng = random.Random(seed)
    # (1) durations off the line metric: dbar of the city lowered by 1
    I = Line(4, [2], [3])
    d, db, D = I.flow_instance()
    db2 = [1]
    r = FP._solve_cpsat(d, db2, I.c, D, 1, 1, 3, TL, workers=1) if _has_ortools() else None
    print(f"ablate (line metric): L = 4, city at 2 with dbar = 1 instead of 2, t = p = 1: a plan of makespan 3 "
          f"({'cost %d by CP-SAT' % r[0] if r else 'not solved'}), while E(3) is infinite (loads would be negative)")
    # (2) a negative cost: more landings are cheaper; the bound and the trimming fail
    ABLATE_NEG = True
    J = Line(4, [2], [-1])
    seq = [0, 2, 0, 2, 4]
    print(f"ablate (costs >= 0): L = 4, city at 2 with cost -1, t = p = 1: the walk {seq} is a feasible plan of cost "
          f"{walk_cost(J, seq)} and makespan {duration(seq)}, below E({duration(seq)}) = g(no piece) = {J.g([])}")
    grew = 0
    for _ in range(trials):
        K_ = rand_line(rng, nmax=4, Lmax=10, cmax=6)
        K_ = Line(K_.L, K_.a, [x - 4 for x in K_.c])
        p = rng.randint(1, 4)
        H = rng.randint(1, 3)
        cfg = rand_config(rng, K_, p, H)
        for _ in range(rng.randint(1, 4)):
            u, v = sorted(rng.sample(K_.Q, 2))
            cfg[rng.randrange(p)].append((u, v))
        try:
            trim(K_, cfg, H)
        except Fail:
            grew += 1
    J = Line(4, [2], [-1])
    print(f"ablate (costs >= 0): Lemma 2.1 itself fails: one plane, H = 0, pieces [(0, 2), (0, 2)] with cost -1 at 2: "
          f"g = {J.g([(0, 2), (0, 2)])}, while the only exact cover (no piece) has g = {J.g([])}")
    ABLATE_NEG = False
    print(f"ablate (costs >= 0): with costs down to -4, a step of the trimming raises the cost on {grew} of {trials} random families")
    # (3) orders: the canonical order can have a late link that another order avoids
    found = 0
    shown = False
    for _ in range(trials):
        I = rand_line(rng, nmax=5, Lmax=12)
        p = rng.randint(2, 5)
        H = rng.randint(1, 4)
        cfg = [merge(I, x) for x in rand_config(rng, I, p, H)]
        if max(len(x) for x in cfg) > 5:
            continue
        orders = [canonical_order(I, x) for x in cfg]
        if late_links(I, orders) == 0:
            continue
        cheap = [[list(o) for o in set(itertools.permutations(x)) if valid_order(o) and walk_cost(I, walk_of(I, o)) == I.g(x)] for x in cfg]
        for combo in itertools.product(*cheap):
            if late_links(I, combo) == 0:
                found += 1
                if not shown or (sum(len(x) for x in cfg) < shown):
                    ex = (I.L, I.a, cfg, combo)
                    shown = sum(len(x) for x in cfg)
                break
    if found:
        print(f"ablate (orders): L = {ex[0]}, positions {ex[1]}: the configuration {ex[2]} has a late link in the canonical "
              f"order and none in the orders {ex[3]}, of the same cost")
    print(f"ablate (orders): on {found} random merged configurations the canonical order has a late link that another order of the same cost avoids")
    # (4) a merged configuration without a timetable at L + 2 max B (every valid order fails the turn count)
    I = Line(EX_72["L"], EX_72["a"], [1] * len(EX_72["a"]))
    cfg = EX_72["cfg"]
    need(I.coverage(cfg) == [1] * len(I.gaps) and all(load(x) == 5 for x in cfg), "Example 7.2 data")
    for combo in itertools.product(*[[list(o) for o in itertools.permutations(x) if valid_order(o)] for x in cfg]):
        need(turn_count_impossible(I, combo, [0] * 4) is not None, "Example 7.2 has an order")
    ch = [[(0, 5)], [(5, 10)], [(10, 15)], [(15, 20)]]
    need(late_links(I, [canonical_order(I, x) for x in ch]) == 0, "chunks")
    print(f"ablate (Example 7.2): the merged configuration {cfg} (loads 5) has no plan of makespan 30 "
          f"(every valid order fails the turn count); the chunk configuration {ch}, also of loads 5, has no late link")


# --- mode exact (section 12) ---------------------------------------------------------------------------


def _flow_model(I, t, p, M, objective, rng=None, fixed=None, bound=None, exact=False, caps=None, force_gap=None,
                weights=None, timed=True, limit=None, deterministic=None, avoid=None):
    """flowplan's flow model (as model_F) with another objective: "flight" maximises the planes' flight time
    (with random tie-breaks: plans with much excess cover), "cost" minimises the cost and then maximises the
    flight time (cost-optimal plans with as much excess as possible), "near" maximises the flight time among the
    plans of cost at most `bound` (random tie-breaks), "min" minimises the cost. `fixed`, a Counter of (gap,
    start time), prescribes the planes' forward crossings of every gap at every time (section 12, Conjecture
    12.7). Section 13: `exact` asks for exact cover; `caps` bounds the landings at the central cities, keyed by
    (position, arrival time) if `timed`, else by position; `force_gap` asks for excess cover on that gap; objective
    "few" minimises the landings weighted by `weights` (one per city), then the flight time, and keeps the best plan
    found within `deterministic` units of CP-SAT's deterministic time (reproducible); `avoid`, a list of Counters of
    landings per city, asks for a plan that lands, for each of them, at some city less often than it (so no plan
    landing as it does lands at every city at most as often as this one); objective "any" asks for any plan.
    Returns None (no such plan) or (cost, routes, journeys), the plan simulated by flowplan.simulate."""
    from ortools.sat.python import cp_model
    d, db, D = I.flow_instance()
    n, arcs, out_arcs, in_arcs, nodes = FP._structure(d, db, D, t, p, M)
    G = n + 1
    m = cp_model.CpModel()
    y = [m.NewIntVar(0, p, "") for _ in arcs]
    z = [m.NewIntVar(0, 0 if fl and (b == 0 or x == G) else t, "") for (x, ta, b, tb, fl) in arcs]
    for var, units in ((y, p), (z, t)):
        for node in nodes:
            rhs = units if node == (0, 0) else (-units if node == (G, M) else 0)
            m.Add(sum(var[k] for k in out_arcs.get(node, [])) - sum(var[k] for k in in_arcs.get(node, [])) == rhs)
    for k, arc in enumerate(arcs):
        if arc[4]:
            m.Add(z[k] <= y[k])
    pos = lambda x: 0 if x == 0 else (I.L if x == G else I.a[x - 1])
    if fixed is not None:
        cross = {}
        for k, (u, tu, v, tv, fl) in enumerate(arcs):
            if fl and pos(v) > pos(u):
                for g, (lo, hi) in enumerate(I.gaps):
                    if pos(u) <= lo and hi <= pos(v):
                        cross.setdefault((g, tu + lo - pos(u)), []).append(k)
        for key in set(cross) | set(fixed):
            m.Add(sum(y[k] for k in cross.get(key, [])) == fixed.get(key, 0))
    cov = [sum(y[k] for k, (u, tu, v, tv, fl) in enumerate(arcs) if fl and pos(u) >= hi and pos(v) <= lo)
           for lo, hi in I.gaps]
    if exact:
        for x in cov:
            m.Add(x == t - p)
    if force_gap is not None:
        m.Add(cov[force_gap] >= t - p + 1)
    if caps is not None:
        keyed = {}
        for k, (u, ta, v, tb, fl) in enumerate(arcs):
            if fl and 1 <= v <= n:
                key = (pos(v), tb) if timed else pos(v)
                keyed.setdefault(key, []).append(k)
        for key, ks in keyed.items():
            m.Add(sum(y[k] for k in ks) <= caps.get(key, 0))
    if avoid:
        at = {}
        for k, (u, ta, v, tb, fl) in enumerate(arcs):
            if fl and 1 <= v <= n:
                at.setdefault(pos(v), []).append(k)
        for e in avoid:
            more = []
            for x in I.a:
                b = m.NewBoolVar("")
                m.Add(sum(y[k] for k in at.get(x, [])) <= e.get(x, 0) - 1).OnlyEnforceIf(b)
                more.append(b)
            m.AddBoolOr(more)
    cost = sum(FP._landing_cost(I.c, n, arc) * y[k] for k, arc in enumerate(arcs))
    flight = sum((tb - ta) * y[k] for k, (u, ta, v, tb, fl) in enumerate(arcs) if fl)
    if objective == "flight":
        m.Maximize(10 * flight + sum(rng.randint(0, 3) * y[k] for k, arc in enumerate(arcs) if arc[4]))
    elif objective == "near":
        m.Add(cost <= bound)
        m.Maximize(10 * flight + sum(rng.randint(0, 3) * y[k] for k, arc in enumerate(arcs) if arc[4]))
    elif objective == "cost":
        m.Minimize((2 * p * M + 1) * cost - flight)
    elif objective == "few":
        m.Minimize((2 * p * M + 1) * sum(weights[v - 1] * y[k] for k, (u, ta, v, tb, fl) in enumerate(arcs)
                                         if fl and 1 <= v <= n) + flight)
    elif objective != "any":
        m.Minimize(cost)
    s = _cp_solve(m, limit, accept_feasible=objective == "few", deterministic=deterministic)
    if s is None:
        return None
    yv = [s.Value(v) for v in y]
    zv = [s.Value(v) for v in z]
    cc = sum(FP._landing_cost(I.c, n, arc) * yv[k] for k, arc in enumerate(arcs))
    routes, journeys = FP.decompose(n, arcs, yv, zv, p, t, M)
    c2, mm = FP.simulate(d, db, I.c, D, t, p, routes, journeys)
    need(c2 == cc and mm <= M, "simulation", c2, cc, mm, M)
    return cc, routes, journeys


def gap_system(I, routes, journeys):
    """Section 12: the planes' crossings of single gaps (Counters of (gap, start time), forward and backward: the
    plane flow of Lemma 12.2(a)) and its chains: for every passenger, the start time of its last forward crossing
    of every gap."""
    pos = {0: 0, I.n + 1: I.L}
    pos.update({i + 1: x for i, x in enumerate(I.a)})
    fwd, bwd = Counter(), Counter()
    for legs in routes:
        for (u, v, ta, tb) in legs:
            for g, (lo, hi) in enumerate(I.gaps):
                if pos[u] <= lo and hi <= pos[v]:
                    fwd[(g, ta + lo - pos[u])] += 1
                elif pos[v] <= lo and hi <= pos[u]:
                    bwd[(g, ta + pos[u] - hi)] += 1
    chains = []
    for jn in journeys:
        last = {}
        for (q, j) in jn:
            u, v, ta, tb = routes[q][j]
            if pos[v] > pos[u]:
                for g, (lo, hi) in enumerate(I.gaps):
                    if pos[u] <= lo and hi <= pos[v]:
                        last[g] = ta + lo - pos[u]
        need(len(last) == len(I.gaps), "a passenger misses a gap")
        chains.append([last[g] for g in range(len(I.gaps))])
    return fwd, bwd, chains


def check_chains(I, M, fwd, chains):
    """Lemma 12.2(a): every chain crosses the gaps in order, within [0, M]; no forward crossing carries more chains
    than planes fly it."""
    gl = [hi - lo for lo, hi in I.gaps]
    for ch in chains:
        need(ch[0] >= 0 and ch[-1] + gl[-1] <= M, "chain outside [0, M]", ch)
        need(all(ch[g + 1] >= ch[g] + gl[g] for g in range(len(gl) - 1)), "chain not in order", ch)
    cnt = Counter((g, ch[g]) for ch in chains for g in range(len(gl)))
    need(all(cnt[k] <= fwd.get(k, 0) for k in cnt), "a crossing carries more chains than planes")


def waiting(I, chains, k, tau):
    """Q: the chains on the waiting arc at the point Q[k] from tau to tau + 1 (arrived by tau, leaving later)."""
    gl = [hi - lo for lo, hi in I.gaps]
    m = len(gl)
    n = 0
    for ch in chains:
        arr = 0 if k == 0 else ch[k - 1] + gl[k - 1]
        dep = ch[k] if k < m else math.inf
        n += arr <= tau < dep
    return n


def greedy_violations(I, fwd, chains):
    """Property (G) of Lemma 12.2(b): forward crossings with a free seat leaving a point while a chain waits there."""
    m = len(I.gaps)
    cnt = Counter((g, ch[g]) for ch in chains for g in range(m))
    return sum(1 for (g, s0), k in fwd.items() if cnt[(g, s0)] < k and waiting(I, chains, g, s0) > 0)


def greedify(I, fwd, chains):
    """Lemma 12.2(b): while a forward crossing with a free seat leaves a point while a chain waits there, move the
    chain onto it (the sum of the chains' start times drops). Changes the chains in place; returns the moves."""
    m = len(I.gaps)
    gl = [hi - lo for lo, hi in I.gaps]
    moves = 0
    while True:
        cnt = Counter((g, ch[g]) for ch in chains for g in range(m))
        hit = None
        for (g, s0), k in sorted(fwd.items(), key=lambda kv: (kv[0][1], kv[0][0])):
            if cnt[(g, s0)] >= k:
                continue
            for ch in chains:
                arr = 0 if g == 0 else ch[g - 1] + gl[g - 1]
                if arr <= s0 < ch[g]:
                    hit = (ch, g, s0)
                    break
            if hit:
                break
        if hit is None:
            return moves
        ch, g, s0 = hit
        before = sum(ch)
        ch[g] = s0
        need(sum(ch) < before, "greedy move without progress")
        moves += 1


def cut_value(I, chains, T, M):
    """W_C of Lemma 12.3: the chains on the waiting arcs that leave the region under the front T (the arc at Q[k]
    from T[k] to T[k] + 1, when 0 <= T[k] < M)."""
    return sum(waiting(I, chains, k, T[k]) for k in range(len(I.Q)) if 0 <= T[k] < M)


def min_cut_value(I, chains, M):
    """The least W_C(T) over the fronts T with T(0) >= 0 and T(L) < M (Lemma 12.3), by a dynamic programme over
    the points: T(Q[k]) >= T(Q[k - 1]) - (gap length), values in {-1, ..., M}. Returns (value, a front)."""
    gl = [hi - lo for lo, hi in I.gaps]
    m = len(gl)
    vals = list(range(-1, M + 1))
    def w(k, tau):
        return waiting(I, chains, k, tau) if 0 <= tau < M else 0
    best = {tau: (w(0, tau), [tau]) for tau in vals if tau >= 0}
    for k in range(1, m + 1):
        nxt = {}
        for tau in vals:
            if k == m and tau >= M:
                continue
            cands = [v for prev, v in best.items() if prev <= tau + gl[k - 1]]
            if not cands:
                continue
            b = min(cands, key=lambda v: v[0])
            nxt[tau] = (b[0] + w(k, tau), b[1] + [tau])
        best = nxt
    return min(best.values(), key=lambda v: v[0])


def fly_chains(I, t, p, M, chains):
    """Theorem 12.4: a plane flow on the gap network flying exactly the chains' forward crossings, backward
    crossings and waiting free (CP-SAT), decomposed into p routes of legs between adjacent points, every chain
    given to the legs of its crossings. Returns (routes, journeys) in flowplan's format, or None if no such flow."""
    from ortools.sat.python import cp_model
    m = len(I.gaps)
    gl = [hi - lo for lo, hi in I.gaps]
    E = Counter((g, ch[g]) for ch in chains for g in range(m))
    md = cp_model.CpModel()
    out, inn = {}, {}
    wait, back = {}, {}
    def link(a, b, v):
        out.setdefault(a, []).append(v)
        inn.setdefault(b, []).append(v)
    for k in range(m + 1):
        for tau in range(M):
            wait[(k, tau)] = md.NewIntVar(0, p, "")
            link((k, tau), (k, tau + 1), wait[(k, tau)])
    for g in range(m):
        for tau in range(M + 1 - gl[g]):
            link((g, tau), (g + 1, tau + gl[g]), E.get((g, tau), 0))
            back[(g, tau)] = md.NewIntVar(0, p, "")
            link((g + 1, tau), (g, tau + gl[g]), back[(g, tau)])
    for k in range(m + 1):
        for tau in range(M + 1):
            rhs = p if (k, tau) == (0, 0) else (-p if (k, tau) == (m, M) else 0)
            md.Add(sum(out.get((k, tau), [])) - sum(inn.get((k, tau), [])) == rhs)
    s = _cp_solve(md)
    if s is None:
        return None
    rw = {key: s.Value(v) for key, v in wait.items()}
    rb = {key: s.Value(v) for key, v in back.items()}
    rf = Counter(E)
    loc = [I.loc[x] for x in I.Q]
    routes = []
    for _ in range(p):
        k, tau, legs = 0, 0, []
        while (k, tau) != (m, M):
            if k < m and rf[(k, tau)] > 0:
                rf[(k, tau)] -= 1
                legs.append((loc[k], loc[k + 1], tau, tau + gl[k]))
                tau += gl[k]
                k += 1
            elif k > 0 and rb.get((k - 1, tau), 0) > 0:
                rb[(k - 1, tau)] -= 1
                legs.append((loc[k], loc[k - 1], tau, tau + gl[k - 1]))
                tau += gl[k - 1]
                k -= 1
            else:
                need(rw.get((k, tau), 0) > 0, "decomposition stuck")
                rw[(k, tau)] -= 1
                tau += 1
        routes.append(legs)
    seats = {}
    for q, legs in enumerate(routes):
        for j, (u, v, ta, tb) in enumerate(legs):
            if I.Q[loc.index(v)] > I.Q[loc.index(u)]:
                seats.setdefault((loc.index(u), ta), []).append((q, j))
    journeys = [[seats[(g, ch[g])].pop() for g in range(m)] for ch in chains]
    return routes, journeys


EX_125 = dict(L=3, a=[1, 2], t=2, p=1, M=11,
              routes=[[(0, 1, 0, 1), (1, 2, 1, 2), (2, 0, 2, 4), (0, 1, 4, 5), (1, 2, 5, 6), (2, 3, 6, 7),
                       (3, 1, 7, 9), (1, 2, 9, 10), (2, 3, 10, 11)]],
              journeys=[[(0, 0), (0, 1), (0, 5)], [(0, 3), (0, 7), (0, 8)]])
EX_132 = dict(L=5, a=[1, 2], t=2, p=1, M=17,
              routes=[[(0, 2, 0, 2), (2, 0, 2, 4), (0, 1, 4, 5), (1, 2, 5, 6), (2, 3, 6, 9), (3, 1, 9, 13), (1, 3, 13, 17)]],
              journeys=[[(0, 0), (0, 4)], [(0, 2), (0, 6)]])
EX_128 = dict(L=3, a=[1, 2], c=[1, 0], t=2, p=1, M=11,
              routes=[[(0, 1, 0, 1), (1, 0, 1, 2), (0, 2, 2, 4), (2, 0, 4, 6), (0, 2, 6, 8), (2, 3, 8, 9),
                       (3, 2, 9, 10), (2, 3, 10, 11)]],
              journeys=[[(0, 2), (0, 7)], [(0, 4), (0, 5)]])


def exact_instance(task):
    try:
        return _exact_instance(task)
    except Unfinished as ex:
        return dict(unfinished=str(ex))


def _exact_instance(task):
    seed, pmax = task
    rng = random.Random(seed)
    cnt = Counter()
    n = rng.randint(1, 4)
    L = rng.randint(n + 1, 9)
    a = sorted(rng.sample(range(1, L), n))
    c = [rng.choice([0, 1, 2, 3, 5, 8, 13]) for _ in range(n)]
    p = rng.randint(1, pmax)
    t = rng.randint(p, p + 3)
    I = Line(L, a, c)
    K = least_load(I, t, p)
    M = L + 2 * K + rng.randint(0, 6)
    d, db, D = I.flow_instance()
    best = None
    for objective in ("flight", "cost", "near"):
        if objective == "near":
            if best is None:
                continue
            res = _flow_model(I, t, p, M, "near", rng, bound=best + rng.randint(1, 13))
        else:
            res = _flow_model(I, t, p, M, objective, rng)
        if res is None:
            cnt["levels without a plan"] += 1
            break
        cost, routes, journeys = res
        if objective == "cost":
            best = cost
        tag = {"flight": "plans (flight time maximised)", "cost": "least-cost plans (most flight time)",
               "near": "plans of cost at most F(M) + 13 (most flight time)"}[objective]
        cnt[tag] += 1
        fwd, bwd, chains = gap_system(I, routes, journeys)
        excess = sum(fwd.values()) > t * len(I.gaps)
        cnt[tag + " with excess cover"] += excess
        check_chains(I, M, fwd, chains)
        last = [list(ch) for ch in chains]
        moves = greedify(I, fwd, chains)
        check_chains(I, M, fwd, chains)
        need(greedy_violations(I, fwd, chains) == 0, "greedy chains violate (G)")
        cnt["greedy moves"] += moves
        w, T = min_cut_value(I, chains, M)
        need(w >= t - p, "Lemma 12.3: fewer than t - p chains wait across the front", T)
        cnt["plans whose greedy chains pass Lemma 12.3 on every front (exact minimum)"] += 1
        if min_cut_value(I, last, M)[0] < t - p:
            cnt["plans whose chains of last crossings fail Lemma 12.3 on some front (ablation)"] += 1
        flown = fly_chains(I, t, p, M, chains)
        need(flown is not None, "Theorem 12.4: no plane flow flies the greedy chains", L, a, t, p, M)
        r2, j2 = flown
        c2, m2 = FP.simulate(d, db, I.c, D, t, p, r2, j2)
        need(m2 <= M and plan_coverage(I, r2) == [t - p] * len(I.gaps), "Theorem 12.4: plan", m2, plan_coverage(I, r2))
        cnt["exact plans built and simulated (Theorem 12.4)"] += 1
        if excess and fly_chains(I, t, p, M, last) is None:
            cnt["chains of last crossings that no plane flow flies (ablation)"] += 1
        if objective != "flight" and excess:
            E = Counter((g, ch[g]) for ch in chains for g in range(len(I.gaps)))
            fx = _flow_model(I, t, p, M, "min", fixed=E)
            need(fx is not None, "a fixed-crossing plan exists by Theorem 12.4")
            if cost == best:
                need(fx[0] <= cost, "COUNTEREXAMPLE to Conjecture 12.7", L, a, c, t, p, M, fx[0], cost)
                cnt["least-cost plans with excess whose greedy chains are flown at their cost (Conjecture 12.7)"] += 1
            else:
                cnt["plans of cost above F(M) (at most F(M) + 13) with excess"] += 1
                if fx[0] > cost:
                    cnt["plans of cost above F(M) with excess whose greedy chains cost more to fly (as Example 12.8)"] += 1
                    print(f"  greedy chains dearer than their plan: L = {L}, positions {a}, costs {c}, t = {t}, p = {p}, "
                          f"M = {M}: plan {cost}, flying its greedy chains {fx[0]}, F(M) = {best}", flush=True)
    return dict(cnt=cnt)


def run_exact(count, seed, pmax=5, procs=1):
    # Example 12.5: chains that are not greedy, no plane flow flies them
    S = EX_125
    J = Line(S["L"], S["a"], [1, 1])
    d, db, D = J.flow_instance()
    c0, m0 = FP.simulate(d, db, J.c, D, S["t"], S["p"], S["routes"], S["journeys"])
    fwd, bwd, chains = gap_system(J, S["routes"], S["journeys"])
    check_chains(J, S["M"], fwd, chains)
    need(chains == [[0, 1, 6], [4, 9, 10]], "Example 12.5: chains", chains)
    need(cut_value(J, chains, [4, 3, 6, 5], S["M"]) == 0, "Example 12.5: the front (4, 3, 6, 5)")
    need(min_cut_value(J, chains, S["M"])[0] < S["t"] - S["p"], "Example 12.5: cut")
    need(fly_chains(J, S["t"], S["p"], S["M"], chains) is None, "Example 12.5: the last crossings are flown")
    bad = [T for T in itertools.product(*[range(-1, S["M"] + 1)] * 4)
           if T[0] >= 0 and T[-1] < S["M"] and all(T[k + 1] >= T[k] - 1 for k in range(3))
           and cut_value(J, chains, list(T), S["M"]) < S["t"] - S["p"]]
    moves = greedify(J, fwd, chains)
    need(chains == [[0, 1, 6], [4, 5, 10]], "Example 12.5: greedy chains", chains)
    flown = fly_chains(J, S["t"], S["p"], S["M"], chains)
    need(flown is not None and plan_coverage(J, flown[0]) == [1, 1, 1], "Example 12.5: greedy chains not flown")
    print(f"exact: Example 12.5 (plan of cost {c0}, makespan {m0}): the chains of last crossings {[[0, 1, 6], [4, 9, 10]]} "
          f"fail Lemma 12.3 on {len(bad)} fronts, among them T = (4, 3, 6, 5), and no plane flow flies them; after "
          f"{moves} greedy move the chains {chains} are flown with exact cover")
    # Example 12.8: greedy chains of a plan that is not of least cost, dearer to fly than the plan
    S = EX_128
    J = Line(S["L"], S["a"], S["c"])
    d, db, D = J.flow_instance()
    c0, m0 = FP.simulate(d, db, J.c, D, S["t"], S["p"], S["routes"], S["journeys"])
    fwd, bwd, chains = gap_system(J, S["routes"], S["journeys"])
    greedify(J, fwd, chains)
    need(sorted(chains) == [[0, 3, 10], [2, 7, 8]], "Example 12.8: greedy chains", chains)
    E = Counter((g, ch[g]) for ch in chains for g in range(3))
    fx = _flow_model(J, S["t"], S["p"], S["M"], "min", fixed=E)
    f0 = model_F(J, S["t"], S["p"], S["M"])
    need(c0 == 1 and fx[0] == 2 and f0[0] == 0, "Example 12.8", c0, fx[0], f0[0])
    print(f"exact: Example 12.8: the plan costs {c0} (makespan {m0}), flying its greedy chains {sorted(chains)} costs at "
          f"least {fx[0]}, and F({S['M']}) = {f0[0]}")
    tasks = [(seed * 100003 + k, pmax) for k in range(count)]
    if procs > 1:
        import multiprocessing as mp
        with mp.Pool(procs) as pool:
            res = list(pool.imap_unordered(exact_instance, tasks))
    else:
        res = [exact_instance(x) for x in tasks]
    unf = sum(1 for r in res if "unfinished" in r)
    tot = Counter()
    for r in res:
        if "cnt" in r:
            tot.update(r["cnt"])
    print(f"exact: {count} instances ({unf} left out, a solve did not finish): {dict(sorted(tot.items()))}; "
          f"every check holds")


# --- mode landings (section 13) ---------------------------------------------------------------------------


def landing_events(I, routes, timed=True):
    """The landings of a plan at the central cities: Counter of (position, arrival time), or of position."""
    pos = {0: 0, I.n + 1: I.L}
    pos.update({i + 1: x for i, x in enumerate(I.a)})
    lt = Counter()
    for legs in routes:
        for (u, v, ta, tb) in legs:
            if 0 < pos[v] < I.L:
                lt[(pos[v], tb) if timed else pos[v]] += 1
    return lt


def support_plan(I, t, p, M, routes, journeys):
    """Corollary 13.4: the plan seen in the line instance reduced to the cities where it lands, made exact there by
    the construction of Theorem 12.4 (greedy chains, plane flow); returned in I's location indices with its
    journeys, or None."""
    pos = {0: 0, I.n + 1: I.L}
    pos.update({i + 1: x for i, x in enumerate(I.a)})
    W = sorted({pos[v] for legs in routes for (u, v, ta, tb) in legs if 0 < pos[v] < I.L})
    J = Line(I.L, W, [I.cost[x] for x in W])
    rj = [[(J.loc[pos[u]], J.loc[pos[v]], ta, tb) for (u, v, ta, tb) in legs] for legs in routes]
    fwd, bwd, chains = gap_system(J, rj, journeys)
    greedify(J, fwd, chains)
    flown = fly_chains(J, t, p, M, chains)
    if flown is None:
        return None
    r2, j2 = flown
    jpos = {J.loc[x]: x for x in J.Q}
    return [[(I.loc[jpos[u]], I.loc[jpos[v]], ta, tb) for (u, v, ta, tb) in legs] for legs in r2], j2, W


def landings_instance(task):
    try:
        return _landings_instance(task)
    except Unfinished as ex:
        return dict(unfinished=str(ex))


def _landings_instance(task):
    seed, pmax = task
    rng = random.Random(seed)
    cnt = Counter()
    n = rng.randint(1, 4)
    L = rng.randint(n + 1, 8)
    a = sorted(rng.sample(range(1, L), n))
    p = rng.randint(1, pmax)
    t = rng.randint(p + 1, p + 3)
    I = Line(L, a, [1] * n)
    K = least_load(I, t, p)
    M = L + 2 * K + rng.randint(0, 6)
    d, db, D = I.flow_instance()
    for kind in ("flight", "few"):
        try:
            if kind == "flight":
                res = _flow_model(I, t, p, M, "flight", rng)
            else:
                w = [rng.choice([1, 2, 5, 20]) for _ in range(n)]
                res = _flow_model(I, t, p, M, "few", rng, force_gap=rng.randrange(len(I.gaps)), weights=w,
                                  limit=600, deterministic=20.0)
        except Unfinished:
            cnt["plans not found within the time limit"] += 1
            continue
        if res is None:
            continue
        cost, routes, journeys = res
        fwd, bwd, chains = gap_system(I, routes, journeys)
        if sum(fwd.values()) == t * len(I.gaps):
            continue
        tag = {"flight": "plans with excess (flight time maximised)", "few": "plans with excess (few weighted landings)"}[kind]
        cnt[tag] += 1
        sp = support_plan(I, t, p, M, routes, journeys)
        need(sp is not None, "Corollary 13.4: no plane flow in the reduced instance")
        r3, j3, W = sp
        c3, m3 = FP.simulate(d, db, I.c, D, t, p, r3, j3)
        need(m3 <= M and plan_coverage(I, r3) == [t - p] * len(I.gaps), "Corollary 13.4: plan")
        need(set(landing_events(I, r3, timed=False)) <= set(W), "Corollary 13.4: landings outside the cities")
        cnt[tag + ": exact plan within its cities built (Corollary 13.4, simulated)"] += 1
        lc = landing_events(I, routes, timed=False)
        ex = _flow_model(I, t, p, M, "min", exact=True, caps=lc, timed=False)
        need(ex is not None, "COUNTEREXAMPLE to Conjecture 13.1", L, a, t, p, M, routes)
        c2, r2, j2 = ex
        need(plan_coverage(I, r2) == [t - p] * len(I.gaps), "exact cover")
        need(landing_events(I, r2, timed=False) <= lc, "landings per city")
        cnt[tag + ": an exact plan landing at every city at most as often (Conjecture 13.1, simulated)"] += 1
        lt = landing_events(I, routes)
        if _flow_model(I, t, p, M, "min", exact=True, caps=lt) is None:
            cnt[tag + ": no exact plan within its landing times (timed form false, as Example 13.2)"] += 1
        greedify(I, fwd, chains)
        E = Counter((g, ch[g]) for ch in chains for g in range(len(I.gaps)))
        if _flow_model(I, t, p, M, "min", fixed=E, caps=lc, timed=False) is None:
            cnt[tag + ": no plan flies its greedy chains landing at every city at most as often"] += 1
    # adversarial search at this level: a plan that no exact plan found so far dominates city by city, then an exact
    # plan dominating it; when no such plan is left, every plan of makespan <= M is dominated (Conjecture 13.1 there)
    if L <= 6 and p <= 3:
        found = []
        try:
            for _ in range(100):
                res = _flow_model(I, t, p, M, "any", avoid=found, deterministic=60.0)
                if res is None:
                    cnt["levels searched to the end: every plan dominated city by city by an exact plan found "
                        "(Conjecture 13.1 at this level)"] += 1
                    cnt["exact plans found by the searches to the end"] += len(found)
                    break
                lc = landing_events(I, res[1], timed=False)
                ex = _flow_model(I, t, p, M, "min", exact=True, caps=lc, timed=False, deterministic=60.0)
                need(ex is not None, "COUNTEREXAMPLE to Conjecture 13.1 (search)", L, a, t, p, M, res[1])
                e = landing_events(I, ex[1], timed=False)
                need(plan_coverage(I, ex[1]) == [t - p] * len(I.gaps) and e <= lc, "search: exact plan")
                found.append(e)
            else:
                cnt["levels searched, not to the end (100 rounds)"] += 1
        except Unfinished:
            cnt["levels searched, not to the end (a solve did not finish)"] += 1
    return dict(cnt=cnt)


def run_landings(count, seed, pmax=4, procs=1):
    # Example 12.8: an exact plan within the landing events; the greedy chains cannot be flown landing at city 1 once
    S = EX_128
    J = Line(S["L"], S["a"], S["c"])
    d, db, D = J.flow_instance()
    c0, m0 = FP.simulate(d, db, J.c, D, S["t"], S["p"], S["routes"], S["journeys"])
    lt = landing_events(J, S["routes"])
    need(lt == Counter({(1, 1): 1, (2, 4): 1, (2, 8): 1, (2, 10): 1}), "Example 12.8: landings", lt)
    plan0 = [[(0, 2, 2, 4), (2, 0, 4, 6), (0, 2, 6, 8), (2, 3, 8, 9), (3, 2, 9, 10), (2, 3, 10, 11)]]
    jn0 = [[(0, 0), (0, 5)], [(0, 2), (0, 3)]]
    c1, m1 = FP.simulate(d, db, J.c, D, S["t"], S["p"], plan0, jn0)
    need(c1 == 0 and m1 <= S["M"] and plan_coverage(J, plan0) == [1, 1, 1] and landing_events(J, plan0) <= lt,
         "Example 12.8: the plan of cost 0 within the landing events")
    fwd, bwd, chains = gap_system(J, S["routes"], S["journeys"])
    greedify(J, fwd, chains)
    E = Counter((g, ch[g]) for ch in chains for g in range(3))
    need(_flow_model(J, S["t"], S["p"], S["M"], "min", fixed=E, caps=landing_events(J, S["routes"], timed=False),
                     timed=False) is None, "Example 12.8: greedy chains within the landings per city")
    print(f"landings: Example 12.8: the plan lands at {dict(lt)}; the plan of cost 0 with exact cover lands at "
          f"{dict(landing_events(J, plan0))}; no plan flies the greedy chains {sorted(chains)} landing at city 1 at "
          f"most once")
    # Example 13.2: no exact plan within the landing times, one within the landings per city
    S = EX_132
    J = Line(S["L"], S["a"], [1, 1])
    d, db, D = J.flow_instance()
    c0, m0 = FP.simulate(d, db, J.c, D, S["t"], S["p"], S["routes"], S["journeys"])
    lt = landing_events(J, S["routes"])
    need(lt == Counter({(2, 2): 1, (1, 5): 1, (2, 6): 1, (1, 13): 1}) and plan_coverage(J, S["routes"]) == [1, 2, 1],
         "Example 13.2: data")
    support = Counter({k: S["p"] * 9 for k in lt})
    need(_flow_model(J, S["t"], S["p"], S["M"], "min", exact=True, caps=support) is None,
         "Example 13.2: an exact plan within the landing times")
    ex = _flow_model(J, S["t"], S["p"], S["M"], "min", exact=True, caps=landing_events(J, S["routes"], timed=False),
                     timed=False)
    need(ex is not None, "Example 13.2: no exact plan within the landings per city")
    plan1 = [[(0, 2, 0, 2), (2, 0, 3, 5), (0, 1, 5, 6), (1, 3, 6, 10), (3, 2, 10, 13), (2, 3, 13, 16)]]
    jn1 = [[(0, 0), (0, 5)], [(0, 2), (0, 3)]]
    c1, m1 = FP.simulate(d, db, J.c, D, S["t"], S["p"], plan1, jn1)
    need(m1 <= S["M"] and plan_coverage(J, plan1) == [1, 1, 1] and landing_events(J, plan1, timed=False) <=
         landing_events(J, S["routes"], timed=False), "Example 13.2: the plan of the text")
    print(f"landings: Example 13.2: the plan lands at {dict(lt)}; no exact plan of makespan <= {S['M']} lands only at "
          f"these (city, time) events, whatever the multiplicities; the exact plan of the text lands at "
          f"{dict(landing_events(J, plan1))}")
    tasks = [(seed * 100003 + k, pmax) for k in range(count)]
    if procs > 1:
        import multiprocessing as mp
        with mp.Pool(procs) as pool:
            res = list(pool.imap_unordered(landings_instance, tasks))
    else:
        res = [landings_instance(x) for x in tasks]
    unf = sum(1 for r in res if "unfinished" in r)
    tot = Counter()
    for r in res:
        if "cnt" in r:
            tot.update(r["cnt"])
    print(f"landings: {count} instances ({unf} left out, a solve did not finish): {dict(sorted(tot.items()))}; "
          f"every check holds")


def _has_ortools():
    try:
        import ortools  # noqa: F401
        return True
    except ImportError:
        return False


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else ""
    if mode == "lemmas":
        run_lemmas(int(sys.argv[2]), int(sys.argv[3]))
    elif mode == "templates":
        run_templates(int(sys.argv[2]), int(sys.argv[3]))
    elif mode == "fronts":
        extra = [int(x) for x in sys.argv[4:9]]
        run_fronts(int(sys.argv[2]), int(sys.argv[3]), *extra)
    elif mode == "harmful":
        run_harmful()
    elif mode == "highs":
        run_highs()
    elif mode == "search":
        run_search(*[int(x) for x in sys.argv[2:7]])
    elif mode == "ablate":
        run_ablate(int(sys.argv[2]), int(sys.argv[3]))
    elif mode == "exact":
        run_exact(*[int(x) for x in sys.argv[2:6]])
    elif mode == "landings":
        run_landings(*[int(x) for x in sys.argv[2:6]])
    else:
        print(__doc__)
