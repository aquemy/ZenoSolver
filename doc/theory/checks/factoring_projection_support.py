"""Distinct-column counts and exact curve ranges on triangular support.

This is a research primitive, not a factorer or an independently checkable
negative-count certificate. It relies on the existing exact point counters.

Write C(I) for a point count on integer columns I. Each column contains one
vertical arithmetic progression, of physical period Q=M^2 for affine support
or Q=M^3 for the canonical quadratic support. If J consists of columns whose
closed physical triangle section has height at least Q, then

    D(I) = C(I) - C(J) + |J|.

Outside J a section contains at most one progression point. Inside J it always
contains at least one. Equality belongs to J: a section of height Q can contain
two progression endpoints. The two linear height inequalities make J an integer
interval, intersected with the query, so D needs at most two point-count calls.

Selection uses O(log(U+1)) such queries for U coordinate positions. The exact
curve range uses the first/last supported coordinate on each sign run of its
adjacent finite difference. A cubic has at most seven integer sign runs, giving
O(log(U+1)) point-count calls in total and constant many rational evaluations.
For H-bit inputs, affine point counts take O(H) integer arithmetic operations;
the lifted quadratic baseline takes O(min(sqrt(M),U)*H), including its component
visits. Rank and range add O(H) count queries. Cached quadratic counts retain
their existing preprocessing and potentially growing state storage. Counters
below report queries and engine work, not equivalent time units or a speedup.

Range extrema could also use point-count existence alone; distinct counts are
needed for the cardinality/rank contract, not for that existence test.
"""
from fractions import Fraction

from factoring_hyperbola_closure import _difference_numerator
from factoring_line_peeling import integer, require, validate_panel
from factoring_quadratic_closure import polynomial_value, sign_runs
from factoring_quadratic_support import QuadraticSupport


class ProjectionSupport:
    """One panel, with optional reusable canonical QuadraticSupport context.

The panel and supplied context must not be mutated during use. Passing no
quadratic context selects the ordinary affine lattice, including shifted
integer coordinates. A supplied context retains its explicitly charged state.
All rank requests are one-based; predecessor/successor are inclusive and return
None when the clipped query has no supported coordinate.
"""

    def __init__(self, panel, quadratic=None, count_mode="cached"):
        validate_panel(panel)
        require(all(integer(getattr(panel, name)) for name in ("lo", "hi", "split")),
                "nonintegral panel coordinates")
        require(all(type(getattr(panel, name)) is tuple and len(getattr(panel, name)) == 3
                    and all(integer(x) for x in getattr(panel, name))
                    for name in ("upper", "neg_lower_left", "neg_lower_right")),
                "nonintegral panel boundaries")
        require(type(count_mode) is str and count_mode in QuadraticSupport.MODES,
                "unknown quadratic count mode")
        require(quadratic is None or isinstance(quadratic, QuadraticSupport),
                "invalid quadratic context")
        if quadratic is not None:
            require(quadratic.n == panel.n and quadratic.base == panel.lattice,
                    "quadratic context does not match panel")
        self.panel, self.quadratic, self.count_mode = panel, quadratic, count_mode
        m, r = panel.lattice.modulus, panel.lattice.a0
        self.period = m**(2 if quadratic is None else 3)
        a, b, scale = panel.left, panel.right, panel.n*(panel.right-panel.left)
        denominator = m*scale
        left_numerator = (a-r)*scale+self.period*a*a*b
        right_numerator = (b-r)*scale-self.period*a*b*b
        self.dense_lo = max(panel.lo, -((-left_numerator)//denominator))
        self.dense_hi = min(panel.hi, right_numerator//denominator)
        self.work = dict(dense_intervals_prepared=1, projection_count_queries=0,
                         point_count_queries=0, empty_queries=0, dense_only_queries=0,
                         prefix_requests=0, rank_searches=0, rank_steps=0,
                         predecessor_requests=0, successor_requests=0,
                         range_queries=0, range_sign_queries=0, monotone_pieces=0,
                         range_value_evaluations=0)

    def _bounds(self, lo, hi):
        require(lo is None or integer(lo), "invalid lower query coordinate")
        require(hi is None or integer(hi), "invalid upper query coordinate")
        return (self.panel.lo if lo is None else max(lo, self.panel.lo),
                self.panel.hi if hi is None else min(hi, self.panel.hi))

    def _point_count(self, lo, hi):
        self.work["point_count_queries"] += 1
        if self.quadratic is None:
            return self.panel.count(lo, hi)
        return self.quadratic.count(self.panel, self.count_mode, lo, hi)

    def count(self, lo=None, hi=None):
        """Number of distinct supported u coordinates, not number of points."""
        lo, hi = self._bounds(lo, hi)
        self.work["projection_count_queries"] += 1
        if hi < lo:
            self.work["empty_queries"] += 1
            return 0
        first, last = max(lo, self.dense_lo), min(hi, self.dense_hi)
        if first == lo and last == hi:
            self.work["dense_only_queries"] += 1
            return hi-lo+1
        total = self._point_count(lo, hi)
        if first <= last:
            total += last-first+1-self._point_count(first, last)
        require(0 <= total <= hi-lo+1, "invalid distinct-coordinate count")
        return total

    def prefix_count(self, u):
        require(integer(u), "invalid prefix coordinate")
        self.work["prefix_requests"] += 1
        return self.count(hi=u)

    def _select(self, rank, lo, hi, total):
        require(integer(rank) and 1 <= rank <= total, "invalid distinct-coordinate rank")
        self.work["rank_searches"] += 1
        base = lo
        while lo < hi:
            self.work["rank_steps"] += 1
            middle = (lo+hi)//2
            if self.count(base, middle) >= rank:
                hi = middle
            else:
                lo = middle+1
        return lo

    def select(self, rank, lo=None, hi=None):
        require(integer(rank), "invalid distinct-coordinate rank")
        lo, hi = self._bounds(lo, hi)
        return self._select(rank, lo, hi, self.count(lo, hi))

    def predecessor(self, u, lo=None, hi=None):
        require(integer(u), "invalid predecessor coordinate")
        self.work["predecessor_requests"] += 1
        lo, hi = self._bounds(lo, hi)
        hi = min(hi, u)
        total = self.count(lo, hi)
        return self._select(total, lo, hi, total) if total else None

    def successor(self, u, lo=None, hi=None):
        require(integer(u), "invalid successor coordinate")
        self.work["successor_requests"] += 1
        lo, hi = self._bounds(lo, hi)
        lo = max(lo, u)
        total = self.count(lo, hi)
        return self._select(1, lo, hi, total) if total else None

    def hyperbola_range(self, coefficients, lo=None, hi=None):
        """Exact min/max of (a+bu+cu^2+d*v_hyp(u))/M on supported u.

        Coefficient congruences and nonconstancy are not required for this range
        operation. A returned interval is a range on triangular support's
        projection, which remains an overapproximation of divisor abscissas.
        """
        require(type(coefficients) in (tuple, list) and len(coefficients) == 4
                and all(integer(x) for x in coefficients), "invalid curve coefficients")
        lo, hi = self._bounds(lo, hi)
        self.work["range_queries"] += 1
        if hi < lo:
            return None
        a, b, c, d = coefficients
        lat, n = self.panel.lattice, self.panel.n
        m, r, y0, lam = lat.modulus, lat.a0, lat.ybase, lat.slope
        # P=M^3*x*h is integral even without the certificate congruences.
        polynomial = (m*m*r*a-d*r*y0+d*n,
                      m**3*a+m*m*r*b-d*m*y0-d*m*r*lam,
                      m**3*b+m*m*r*c-d*m*m*lam, m**3*c)
        difference = _difference_numerator(polynomial, r, m)
        self.work["range_sign_queries"] += 1
        runs = sign_runs(difference, lo, hi-1)
        pieces = [(first, last+1, sign) for first, last, sign in runs] or [(lo, hi, 0)]
        candidates = set()
        for first, last, sign in pieces:
            self.work["monotone_pieces"] += 1
            supported_first = self.successor(first, first, last)
            if supported_first is None:
                continue
            candidates.add(supported_first)
            if sign and supported_first < last:
                candidates.add(self.predecessor(last, supported_first, last))
        if not candidates:
            return None
        self.work["range_value_evaluations"] += len(candidates)
        values = [Fraction(polynomial_value(polynomial, u), m**3*(r+m*u))
                  for u in candidates]
        return min(values), max(values)

    def report(self):
        """Projection work plus cumulative work of its supplied count context."""
        underlying = (dict(kind="affine", panel_count_calls=self.panel.count_calls)
                      if self.quadratic is None else
                      dict(kind="quadratic", **self.quadratic.report(self.count_mode)))
        return dict(vertical_period=self.period,
                    dense_interval=None if self.dense_hi < self.dense_lo else [self.dense_lo, self.dense_hi],
                    projection=dict(self.work), underlying=underlying)
