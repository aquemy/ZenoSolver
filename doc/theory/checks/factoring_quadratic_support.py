"""Exact mod-M^3 support, lifted-lattice controls, and counted Euclidean reuse.

This is a research primitive, not a new factoring algorithm. M is a positive
power of four. Counts retain all arithmetic-filtered points of a rational
hyperbola panel. See factoring-quadratic-support.md for the cost boundary.
"""
from math import gcd, isqrt

from factoring_symbolic import Panel, ResidueLattice


def require(condition, message="invalid quadratic-support input"):
    if not condition:
        raise ValueError(message)


def integer(value):
    return type(value) is int


def ceildiv(a, b):
    require(b > 0)
    return -((-a) // b)


class FloorEngine:
    """Exact linear floor sums, optionally memoized after full normalization.

    Every request and expansion is counted. The sets retained for diagnostics
    are not free storage claimed for the uncached algorithm. No floating point
    or quadratic exponential-sum approximation is used.
    """
    def __init__(self, cached=False):
        self.cached = cached
        self.cache = {}
        self.seen = set()
        self.root_keys = set()
        self.nonterminal_roots = set()
        self.stats = dict(calls=0, normalized_requests=0, expansions=0,
                          cache_hits=0, terminal_returns=0, reciprocal_steps=0,
                          gcd_reductions=0, maximum_argument_bits=0)

    def sum(self, n, m, a, b):
        require(all(integer(x) for x in (n, m, a, b)) and n >= 0 and m > 0)
        self.stats["calls"] += 1
        total, frames, root = 0, [], True
        while n:
            self.stats["maximum_argument_bits"] = max(
                self.stats["maximum_argument_bits"], *(abs(x).bit_length() for x in (n, m, a, b)))
            qa, a = divmod(a, m)
            qb, b = divmod(b, m)
            affine = qa * n * (n - 1) // 2 + qb * n
            # A primitive triple stays primitive under Euclidean transposition.
            g = gcd(m, gcd(a, b)) if root else 1
            if g > 1:
                self.stats["gcd_reductions"] += 1
                m, a, b = m // g, a // g, b // g
            key = (n, m, a, b)
            self.stats["normalized_requests"] += 1
            self.seen.add(key)
            if root:
                self.root_keys.add(key)
            top = a * n + b
            if a * (n - 1) + b < m:
                self.stats["terminal_returns"] += 1
                total = affine
                break
            if root:
                self.nonterminal_roots.add(key)
            if self.cached and key in self.cache:
                self.stats["cache_hits"] += 1
                total = affine + self.cache[key]
                break
            self.stats["expansions"] += 1
            self.stats["reciprocal_steps"] += 1
            frames.append((key, affine))
            n, b = divmod(top, m)
            m, a = a, m
            root = False
        else:
            total = 0
        while frames:
            key, affine = frames.pop()
            if self.cached:
                self.cache[key] = total
            total += affine
        return total

    def line_sum(self, lo, hi, line):
        if hi < lo:
            return 0
        a, b, m = line
        return self.sum(hi - lo + 1, m, a, a * lo + b)

    def report(self):
        return dict(**self.stats, distinct_normalized_states=len(self.seen),
                    distinct_root_states=len(self.root_keys),
                    distinct_nonterminal_roots=len(self.nonterminal_roots),
                    stored_values=len(self.cache))


def panel_count(panel, engine, lo=None, hi=None):
    lo = panel.lo if lo is None else max(panel.lo, lo)
    hi = panel.hi if hi is None else min(panel.hi, hi)
    if hi < lo:
        return 0
    value = engine.line_sum(lo, hi, panel.upper)
    value += engine.line_sum(lo, min(hi, panel.split), panel.neg_lower_left)
    value += engine.line_sum(max(lo, panel.split + 1), hi, panel.neg_lower_right)
    value += hi - lo + 1
    require(value >= 0, "negative panel count")
    return value


class QuadraticSupport:
    """Preprocessing belongs to one explicit (N,M,r), never supplied for free."""
    MODES = ("lifted", "cached", "columns", "period")

    def __init__(self, n, modulus, residue):
        require(all(integer(x) for x in (n, modulus, residue)))
        root = isqrt(modulus) if modulus >= 0 else 0
        require(n >= 3 and n % 2 == 1 and modulus >= 4
                and root * root == modulus and root & (root - 1) == 0
                and 0 < residue < modulus and residue % 2 == 1)
        self.n, self.m, self.r, self.root = n, modulus, residue, root
        inverse = pow(residue, -1, modulus)
        other = n * inverse % modulus
        carry = (n - residue * other) // modulus
        self.base = ResidueLattice(modulus, residue, other,
                                   -other * inverse % modulus, carry * inverse % modulus)
        y0, lam = self.base.ybase, self.base.slope
        require((residue * y0 - n) % (modulus * modulus) == 0)
        require((residue * lam + y0) % modulus == 0)
        c = (residue * y0 - n) // (modulus * modulus)
        b = (residue * lam + y0) // modulus
        self.q = tuple(-inverse * x % modulus for x in (lam, b, c))
        self.components = {}
        self.lift_inverse = None
        self.period = None
        self.engines = {"lifted": FloorEngine(False), "cached": FloorEngine(True)}
        self.preparation = dict(base_modular_inversions=1, quadratic_coefficients=3,
                                lift_modular_inversions=0, lifted_components=0,
                                period_entries=0)
        self.work = dict(count_queries=0, component_visits=0,
                         component_panels=0, direct_columns=0,
                         period_columns=0, rank_requests=0, rank_steps=0)

    def quadratic(self, u):
        a, b, c = self.q
        return (a * u * u + b * u + c) % self.m

    def panel(self, left, right):
        require(integer(left) and integer(right) and 1 <= left < right)
        return Panel(self.n, left, right, self.base)

    def component(self, a):
        require(integer(a) and 0 <= a < self.root)
        if a not in self.components:
            lifted = self.m * self.root
            period = lifted * lifted
            if self.lift_inverse is None:
                self.lift_inverse = pow(self.r, -1, period)
                self.preparation["lift_modular_inversions"] += 1
            inv, shift = self.lift_inverse, self.m * a
            # The omitted term has shift^3 divisible by M^3=lifted^2.
            inv_a = (inv - shift * inv * inv + shift * shift * inv * inv * inv) % period
            residue = self.r + shift
            y0 = self.n * inv_a % period
            other = y0 % lifted
            self.components[a] = ResidueLattice(
                lifted, residue, other, -self.n * inv_a * inv_a % lifted,
                (y0 - other) // lifted)
            self.preparation["lifted_components"] += 1
        return self.components[a]

    def _bounds(self, panel, lo, hi):
        require(isinstance(panel, Panel) and panel.n == self.n and panel.lattice == self.base)
        lo = panel.lo if lo is None else max(panel.lo, lo)
        hi = panel.hi if hi is None else min(panel.hi, hi)
        require(integer(lo) and integer(hi))
        return lo, hi

    def count(self, panel, mode="cached", lo=None, hi=None):
        require(mode in self.MODES)
        lo, hi = self._bounds(panel, lo, hi)
        self.work["count_queries"] += 1
        if hi < lo:
            return 0
        if mode in self.engines:
            width = hi - lo + 1
            classes = range(self.root) if width >= self.root else ((lo + j) % self.root for j in range(width))
            total = 0
            for a in classes:
                self.work["component_visits"] += 1
                lattice = self.component(a)
                lifted_panel = Panel(self.n, panel.left, panel.right, lattice)
                self.work["component_panels"] += 1
                tlo, thi = ceildiv(lo - a, self.root), (hi - a) // self.root
                total += panel_count(lifted_panel, self.engines[mode], tlo, thi)
            return total
        if mode == "period" and self.period is None:
            self.period = tuple(self.quadratic(u) for u in range(self.m))
            self.preparation["period_entries"] += self.m
        total, q = 0, self.quadratic(lo)
        a, b, _ = self.q
        for u in range(lo, hi + 1):
            lower, upper = panel.vertical(u)
            if mode == "period":
                q = self.period[u % self.m]
                self.work["period_columns"] += 1
            else:
                self.work["direct_columns"] += 1
            total += max(0, (upper - q) // self.m - (lower - 1 - q) // self.m)
            q = (q + 2 * a * u + a + b) % self.m
        return total

    def select(self, panel, rank, mode="cached"):
        require(integer(rank) and 1 <= rank <= self.count(panel, mode), "invalid support rank")
        self.work["rank_requests"] += 1
        lo, hi = panel.lo, panel.hi
        while lo < hi:
            self.work["rank_steps"] += 1
            mid = (lo + hi) // 2
            if self.count(panel, mode, panel.lo, mid) >= rank:
                hi = mid
            else:
                lo = mid + 1
        u = lo
        rank -= self.count(panel, mode, panel.lo, u - 1)
        lower, upper = panel.vertical(u)
        first = lower + (self.quadratic(u) - lower) % self.m
        v = first + (rank - 1) * self.m
        require(v <= upper)
        point = self.base.point(u, v)
        require(verify_witness(self.n, panel.left, panel.right, self.m, self.r, point))
        return point

    def report(self, mode):
        return dict(preprocessing=dict(self.preparation), work=dict(self.work),
                    floor=self.engines[mode].report() if mode in self.engines else None)


def verify_witness(n, left, right, modulus, residue, point):
    """Physical-coordinate check independent of Panel and the q coefficients."""
    try:
        require(all(integer(x) for x in (n, left, right, modulus, residue)))
        require(n >= 3 and n % 2 == 1 and modulus > 0 and 1 <= left < right)
        require(type(point) in (tuple, list) and len(point) == 2 and all(integer(z) for z in point))
        x, y = point
        return (left <= x <= right and x % modulus == residue
                and (x * y - n) % (modulus ** 3) == 0
                and left * right * y <= n * (left + right - x)
                and left * left * y >= n * (2 * left - x)
                and right * right * y >= n * (2 * right - x))
    except (TypeError, ValueError, ZeroDivisionError):
        return False


def dyadic_frontier(n, depth):
    """All intervals at a fixed bisection depth in every factor-range slab.

    Single abscissas are returned separately: their factor test needs no panel.
    No prime labels, oracle factors, or candidate-density selection is used.
    """
    require(integer(n) and n >= 3 and integer(depth) and depth >= 0)
    intervals, singles, left, limit = [], [], 2, isqrt(n)
    while left <= limit:
        pending = [(left, min(2 * left - 1, limit), 0)]
        while pending:
            a, b, d = pending.pop()
            if a == b:
                singles.append(a)
            elif d == depth:
                intervals.append((a, b))
            else:
                mid = (a + b) // 2
                pending.extend(((mid + 1, b, d + 1), (a, mid, d + 1)))
        left *= 2
    return intervals, singles
