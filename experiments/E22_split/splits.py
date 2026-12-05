"""Trees of case splits on the landings of the cities (the certificate kind `split`): the search.

For a gap (a level M and a cost to prove), `find_tree` runs a branch and bound on the numbers of
landings in the cities. Each node is the linear program of Proposition 3.8 on the least central table
that (T) allows (planes in the time-expanded network, passengers on the flights without time), with
the numbers of landings of the node's box as rows; a city may also be landed in from itself, at no
time (the self-loop of the checkers' network), and passengers may be left behind at a price above
every bound. A node whose optimum reaches the cost is a leaf: the duals of its rows are scaled by a
denominator and rounded, into prices on the flights and charges on the cities, and the leaf is kept
only if `leaf_bound`, the exact integer evaluation of both checkers, reaches the cost. Otherwise the
node is split on the city whose number of landings is the most fractional.

Nothing here is trusted: a tree goes to `zeno --splits`, which verifies it again (evaluateSplit),
and the certificate goes to both checkers. HiGHS only; one thread per program.
"""
from __future__ import annotations

import math

EPS = 1e-6
DENOMINATORS = (1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 60, 120, 360, 1000, 10000, 1000000)
INF = float("inf")


def tri_lower(d, db):
    n = len(d)
    return [[max(abs(d[i] - d[j]), abs(db[i] - db[j])) for j in range(n)] for i in range(n)]


def flights_of(d, db, table):
    """The flights of the checkers' network: every ordered pair of locations but the pairs of hubs,
    the self-loop of a city included (duration 0). 0 = C_I, 1..n the cities, n + 1 = C_G."""
    n = len(d)
    G = n + 1
    out = []
    for a in range(G + 1):
        for b in range(G + 1):
            if a in (0, G) and b in (0, G):
                continue
            if a == 0:
                dur = d[b - 1]
            elif b == 0:
                dur = d[a - 1]
            elif a == G:
                dur = db[b - 1]
            elif b == G:
                dur = db[a - 1]
            else:
                dur = table[a - 1][b - 1] if a != b else 0
            out.append((a, b, dur))
    return out


def leaf_bound(d, db, c, table, t, p, M, box, q, charges, prices):
    """The bound of a leaf, as evaluateSplit and ZenoFront.leafBound compute it, in exact integers:
    None if a check fails, math.inf if no walk reaches C_G by M. `box` gives (lo, hi or None) per
    city (0-based), `charges` an integer per city, `prices` a dict (a, b) -> integer >= 0."""
    n = len(d)
    L, G = n + 2, n + 1
    if q < 1 or any(v < 0 for v in prices.values()):
        return None
    if any(charges[x] > 0 and box[x][1] is None for x in range(n)):
        return None
    fl = [(a, b, min(dur, M + 1)) for a, b, dur in flights_of(d, db, table)]
    w = [q * (c[b - 1] if 1 <= b <= n else 0) - prices.get((a, b), 0) + (charges[b - 1] if 1 <= b <= n else 0) for a, b, _ in fl]
    pos = [(a, b, dur, w[k]) for k, (a, b, dur) in enumerate(fl) if dur > 0]
    zero = [(a, b, w[k]) for k, (a, b, dur) in enumerate(fl) if dur == 0]
    V = [[INF] * L for _ in range(M + 1)]
    for tau in range(M + 1):
        row = V[tau]
        if tau == 0:
            row[0] = 0
        else:
            row[:] = V[tau - 1]
        for a, b, dur, wt in pos:
            if dur <= tau:
                v = V[tau - dur][a] + wt
                if v < row[b]:
                    row[b] = v
        for _ in range(L):
            changed = False
            for a, b, wt in zero:
                v = row[a] + wt
                if v < row[b]:
                    row[b] = v
                    changed = True
            if not changed:
                break
        for a, b, wt in zero:  # the inequalities of the flights of duration 0 (a negative cycle fails)
            if row[a] + wt < row[b]:
                return None
    rho = [INF] * L
    rho[0] = 0
    for _ in range(L):
        for a, b, _ in fl:
            v = rho[a] + prices.get((a, b), 0)
            if v < rho[b]:
                rho[b] = v
    for a, b, _ in fl:
        if rho[a] + prices.get((a, b), 0) < rho[b]:
            return None
    if V[M][G] == INF:
        return INF
    corr = sum(charges[x] * ((box[x][1] or 0) if charges[x] >= 0 else box[x][0]) for x in range(n))
    value = p * V[M][G] + t * rho[G] - corr
    return max(0, -((-value) // q))


def tree_bound(d, db, c, table, t, p, M, tree, box=None):
    """The bound of a tree (ZenoFront.treeBound); None if a leaf fails."""
    n = len(d)
    box = box or [(0, None)] * n
    if tree[0] == "leaf":
        _, q, charges, prices = tree
        return leaf_bound(d, db, c, table, t, p, M, box, q, charges, prices)
    _, x, k, low, high = tree
    lo, hi = box[x]
    b1 = tree_bound(d, db, c, table, t, p, M, low, [(lo, k if hi is None else min(hi, k)) if y == x else box[y] for y in range(n)])
    b2 = tree_bound(d, db, c, table, t, p, M, high, [(max(lo, k + 1), hi) if y == x else box[y] for y in range(n)])
    return None if b1 is None or b2 is None else min(b1, b2)


def tree_tokens(tree) -> str:
    """The tree as a `split` gap writes it (doc/certificate-format.md), cities 1..n."""
    if tree[0] == "leaf":
        _, q, charges, prices = tree
        ch = [(x + 1, v) for x, v in enumerate(charges) if v != 0]
        pr = sorted((a, b, v) for (a, b), v in prices.items() if v != 0)
        return " ".join(["leaf", str(q), str(len(ch))] + [f"{x} {v}" for x, v in ch] + [str(len(pr))] + [f"{a} {b} {v}" for a, b, v in pr])
    _, x, k, low, high = tree
    return f"branch {x + 1} {k} {tree_tokens(low)} {tree_tokens(high)}"


def tree_stats(tree) -> dict:
    if tree[0] == "leaf":
        return {"leaves": 1, "depth": 0, "cities": set(), "max_q": tree[1]}
    a, b = tree_stats(tree[3]), tree_stats(tree[4])
    return {"leaves": a["leaves"] + b["leaves"], "depth": 1 + max(a["depth"], b["depth"]), "cities": a["cities"] | b["cities"] | {tree[1]},
            "max_q": max(a["max_q"], b["max_q"])}


class SplitLP:
    """The program of a gap, with one row per city for its number of landings."""

    def __init__(self, d, db, c, table, t, p, M, target, seconds=300.0):
        import highspy
        import numpy as np

        self.np, self.hs = np, highspy
        self.d, self.db, self.c, self.table, self.t, self.p, self.M, self.target = d, db, c, table, t, p, M, target
        n = len(d)
        L, G, T1 = n + 2, n + 1, M + 1
        self.n = n
        # Flights between different locations; the self-loops are the padding columns below.
        self.flights = [(a, b, dur) for a, b, dur in flights_of(d, db, table) if a != b]
        counts = [max(0, M - dur + 1) for (_, _, dur) in self.flights]
        off = [L * M + sum(counts[:k]) for k in range(len(counts))]
        nP = L * M + sum(counts)
        nF = len(self.flights)
        fcol = nP + nF
        padcol = fcol + 1
        nC = padcol + n
        prow = L * T1
        crow = prow + L
        lrow = crow + nF
        nR = lrow + n
        rows, cols, vals = [], [], []

        def add(r, col, v):
            rows.append(np.asarray(r, dtype=np.int64))
            cols.append(np.asarray(col, dtype=np.int64))
            vals.append(np.full(len(rows[-1]), float(v)))

        for x in range(L):  # waiting
            tau = np.arange(M)
            add(x * T1 + tau, x * M + tau, 1.0)
            add(x * T1 + tau + 1, x * M + tau, -1.0)
        objective = np.zeros(nC)
        for k, (a, b, dur) in enumerate(self.flights):
            tau = np.arange(counts[k])
            add(a * T1 + tau, off[k] + tau, 1.0)
            add(b * T1 + tau + dur, off[k] + tau, -1.0)
            if 1 <= b <= n:
                objective[off[k] + tau] = c[b - 1]
                add(np.full(counts[k], lrow + b - 1), off[k] + tau, 1.0)
            add([prow + a], [nP + k], 1.0)
            add([prow + b], [nP + k], -1.0)
            add([crow + k], [nP + k], 1.0)
            add(np.full(counts[k], crow + k), off[k] + tau, -1.0)
        add([prow, prow + G], [fcol, fcol], 1.0)
        vals[-1] = np.array([-1.0, 1.0])
        for x in range(n):  # the self-loop of a city: one more landing, at its cost and no time
            add([lrow + x], [padcol + x], 1.0)
            objective[padcol + x] = c[x]
        # Passengers left behind cost `big` each: the program is always feasible.
        self.big = float(10 * (target + 1))
        objective[fcol] = -self.big
        lower, upper = np.zeros(nR), np.zeros(nR)
        lower[0] = upper[0] = p
        lower[G * T1 + M] = upper[G * T1 + M] = -p
        lower[crow:lrow] = -highspy.kHighsInf
        upper[lrow:] = highspy.kHighsInf
        lb, ub = np.zeros(nC), np.full(nC, highspy.kHighsInf)
        ub[fcol] = t
        rows, cols, vals = np.concatenate(rows), np.concatenate(cols), np.concatenate(vals)
        order = np.lexsort((rows, cols))
        lp = highspy.HighsLp()
        lp.num_col_, lp.num_row_ = nC, nR
        lp.col_cost_, lp.col_lower_, lp.col_upper_ = objective, lb, ub
        lp.row_lower_, lp.row_upper_ = lower, upper
        lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
        lp.a_matrix_.start_ = np.searchsorted(cols[order], np.arange(nC + 1)).astype(np.int32)
        lp.a_matrix_.index_ = rows[order].astype(np.int32)
        lp.a_matrix_.value_ = vals[order]
        h = highspy.Highs()
        h.setOptionValue("output_flag", False)
        h.setOptionValue("threads", 1)
        h.setOptionValue("time_limit", float(seconds))
        h.passModel(lp)
        self.h, self.crow, self.lrow, self.nF, self.seconds = h, crow, lrow, nF, float(seconds)
        self.lps = 0

    def solve(self, box):
        """(value, landings per city, duals) of the node, or None if the program did not finish."""
        inf = self.hs.kHighsInf
        for x in range(self.n):
            lo, hi = box[x]
            self.h.changeRowBounds(self.lrow + x, float(lo), inf if hi is None else float(hi))
        self.h.setOptionValue("time_limit", self.h.getRunTime() + self.seconds)  # the clock of HiGHS runs over the programs
        self.h.run()
        self.lps += 1
        if self.h.getModelStatus() != self.hs.HighsModelStatus.kOptimal:
            return None
        sol = self.h.getSolution()
        value = self.h.getInfo().objective_function_value + self.big * self.t
        act = self.np.array(sol.row_value)[self.lrow:self.lrow + self.n]
        dual = self.np.array(sol.row_dual)
        return value, [float(v) for v in act], dual

    def leaf(self, box, dual):
        """A verified leaf for the node, or None: the duals scaled and rounded, for the first
        denominator whose exact bound reaches the cost."""
        for q in DENOMINATORS:
            prices = {}
            for k, (a, b, _) in enumerate(self.flights):
                v = round(q * abs(float(dual[self.crow + k])))
                if v:
                    prices[(a, b)] = v
            charges = [round(-q * float(dual[self.lrow + x])) for x in range(self.n)]
            # A charge needs an end of the range on its side; without one it is dropped.
            charges = [0 if (ch > 0 and box[x][1] is None) else ch for x, ch in enumerate(charges)]
            b = leaf_bound(self.d, self.db, self.c, self.table, self.t, self.p, self.M, box, q, charges, prices)
            if b is not None and b >= self.target:
                return ("leaf", q, charges, prices)
        return None


def find_tree(lp: SplitLP, allowed=None, max_lps=60):
    """A tree of case splits that closes the gap, or (None, why). `allowed`: the cities to split on."""
    n = lp.n
    allowed = list(range(n)) if allowed is None else allowed

    def node(box):
        if lp.lps >= max_lps:
            return None, "limit on the programs"
        r = lp.solve(box)
        if r is None:
            return None, "a program did not finish"
        value, L, dual = r
        if math.ceil(value - EPS) >= lp.target:
            leaf = lp.leaf(box, dual)
            if leaf is not None:
                return leaf, None
        frac = [(abs(L[x] - math.floor(L[x] + EPS) - 0.5), x) for x in allowed if EPS < L[x] - math.floor(L[x] + EPS) < 1 - EPS]
        if not frac:
            if math.ceil(value - EPS) >= lp.target:
                return None, "no denominator gives verified prices at a leaf"
            return None, "a fractional plan with whole numbers of landings in the cities of the splits"
        x = min(frac)[1]
        k = math.floor(L[x] + EPS)
        lo, hi = box[x]
        low, why = node([(lo, k if hi is None else min(hi, k)) if y == x else box[y] for y in range(n)])
        if low is None:
            return None, why
        high, why = node([(max(lo, k + 1), hi) if y == x else box[y] for y in range(n)])
        if high is None:
            return None, why
        return ("branch", x, k, low, high), None

    return node([(0, None)] * n)


def find_any(d, db, c, t, p, M, target, table=None, seconds=300.0, max_lps=60, singles_first=True):
    """The first tree found: on one city (each in turn), then on all. Returns (tree or None, record)."""
    table = table or tri_lower(d, db)
    lp = SplitLP(d, db, c, table, t, p, M, target, seconds)
    n = len(d)
    tries = ([[x] for x in range(n)] if singles_first else []) + [list(range(n))]
    why = {}
    for allowed in tries:
        before = lp.lps
        tree, reason = find_tree(lp, allowed, before + max_lps)
        name = "all" if len(allowed) == n and n > 1 else f"city {allowed[0] + 1}"
        if tree is not None:
            st = tree_stats(tree)
            return tree, {"closes": True, "on": name, "lps": lp.lps, "leaves": st["leaves"], "depth": st["depth"],
                          "cities": sorted(x + 1 for x in st["cities"]), "max_q": st["max_q"]}
        why[name] = reason
    return None, {"closes": False, "lps": lp.lps, "why": why}
