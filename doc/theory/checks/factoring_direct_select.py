"""Exact lexicographic panel prefixes by direct Euclidean strip hitting.

No lattice counts, feasibility bisection, or scans through empty columns are
used. Fixed-many line deletions are partitioned into fixed-many convex sign
cells. Each cell is decomposed by its active lower and upper affine edges.
The strip routine advances a common continued-fraction prefix and explicitly
handles the first integer level where the two edge slopes separate.
"""
from dataclasses import asdict, dataclass
from itertools import product

from factoring_line_peeling import (ceildiv, inequalities, integer, normalize_line,
                                    require, validate_panel)


@dataclass
class DirectWork:
    direct_sign_cells: int = 0
    direct_polygon_calls: int = 0
    direct_strip_calls: int = 0
    direct_euclidean_steps: int = 0
    direct_nested_stops: int = 0
    direct_linear_clips: int = 0
    direct_columns: int = 0
    direct_points: int = 0
    direct_max_depth: int = 0


def clip(lo, hi, coefficient, constant, work):
    """Integer interval satisfying coefficient*x+constant >= 0."""
    work.direct_linear_clips += 1
    if coefficient > 0:
        lo = max(lo, ceildiv(-constant, coefficient))
    elif coefficient < 0:
        hi = min(hi, constant // -coefficient)
    elif constant < 0:
        return 1, 0
    return lo, hi


def strip_first(lo, hi, lower, upper, work=None):
    """First (x,y) with lo<=x<=hi and lower(x)<=y<=upper(x).

    A line is (a,b,m), denoting (a*x+b)/m, with positive m. Input
    coefficients are exact integers. This independently useful low-level
    routine has no panel dependency and uses an explicit stack, not Python
    recursion, even for thousands of continued-fraction steps.
    """
    if work is None:
        work = DirectWork()
    require(integer(lo) and integer(hi))
    for line in (lower, upper):
        require(type(line) in (tuple, list) and len(line) == 3)
        require(all(integer(value) for value in line) and line[2] > 0)
    work.direct_strip_calls += 1
    transforms = []
    answer = None
    while lo <= hi:
        a, b, m = lower
        c, d, n = upper
        # Remove every real-empty column before using monotonicity arguments.
        lo, hi = clip(lo, hi, c * m - a * n, d * m - b * n, work)
        if lo > hi:
            break
        y = ceildiv(a * lo + b, m)
        if y <= (c * lo + d) // n:
            answer = lo, y
            break

        # An integral slope between the two edges makes the sheared vertical
        # intervals nested. Otherwise both slopes share an open unit interval.
        if a * n <= c * m:
            q = ceildiv(a, m)
            separated = q * n <= c
        else:
            q = ceildiv(c, n)
            separated = q * m <= a
        if separated:
            work.direct_nested_stops += 1
            aa, cc = a - q * m, c - q * n
            if aa <= 0 <= cc:
                k = (cc * lo + d) // n
                candidates = []
                for level in (k, k + 1):
                    left, right = clip(lo, hi, -aa, level * m - b, work)
                    left, right = clip(left, right, cc, d - level * n, work)
                    if left <= right:
                        candidates.append((left, level + q * left))
                if candidates:
                    answer = min(candidates)
            # In the other order the initially empty integer interval shrinks.
            break

        q = a // m
        aa, cc = a - q * m, c - q * n
        require(0 < aa < m and 0 < cc < n, "non-common shear")
        next_lo = ceildiv(aa * lo + b, m)
        next_hi = (cc * hi + d) // n
        # First transformed column is strictly above upper(lo), because the
        # original left column has no lattice point. Inverse-upper therefore
        # enforces x>lo; next_hi ensures its ceiling does not exceed hi.
        lower, upper = (n, -d, cc), (m, -b, aa)
        lo, hi = next_lo, next_hi
        transforms.append(q)
        work.direct_euclidean_steps += 1
        work.direct_max_depth = max(work.direct_max_depth, len(transforms))
    if answer is None:
        return None
    x, y = answer
    for q in reversed(transforms):
        x, y = y, x + q * y
    return x, y


def polygon_first(constraints, lo, hi, work):
    """First lattice point of a bounded polygon, with inequalities a*x+b*y+c>=0."""
    work.direct_polygon_calls += 1
    lower, upper = [], []
    for a, b, c in constraints:
        if b > 0:
            lower.append((-a, -c, b))
        elif b < 0:
            upper.append((a, c, -b))
        else:
            lo, hi = clip(lo, hi, a, c, work)
    if lo > hi:
        return None
    require(lower and upper, "vertical bounds are required")
    best = None
    for low in lower:
        for high in upper:
            left, right = lo, hi
            a, b, m = low
            for c, d, n in lower:
                left, right = clip(left, right, a * n - c * m,
                                    b * n - d * m, work)
                if left > right:
                    break
            if left > right:
                continue
            a, b, m = high
            for c, d, n in upper:
                left, right = clip(left, right, c * m - a * n,
                                    d * m - b * n, work)
                if left > right:
                    break
            if left > right:
                continue
            if best is not None:
                right = min(right, best[0])
            point = strip_first(left, right, low, high, work)
            if point is not None and (best is None or point < best):
                best = point
    if best is not None:
        require(all(a * best[0] + b * best[1] + c >= 0 for a, b, c in constraints),
                "strip result outside polygon")
    return best


def cell_prefix(constraints, lo, hi, limit, work):
    out = []
    while len(out) < limit and lo <= hi:
        point = polygon_first(constraints, lo, hi, work)
        if point is None:
            break
        x, y = point
        work.direct_columns += 1
        top = min((a * x + c) // -b for a, b, c in constraints if b < 0)
        # Only requested output points are enumerated, never a whole column.
        for offset in range(min(limit - len(out), top - y + 1)):
            out.append((x, y + offset))
            work.direct_points += 1
        lo = x + 1
    return out


def select_first(panel, lines=(), limit=5):
    """Return (lexicographically first remaining lattice points, diagnostic work).

    At most two distinct integral lines are deleted. Returned points use the
    panel lattice coordinates (u,v), not physical coordinates (x,y). The
    requested prefix length is explicit; costs are linear in this numeric
    length, so callers use a fixed small limit. There are no count queries.
    """
    validate_panel(panel)
    require(integer(limit) and limit >= 0, "invalid prefix length")
    require(type(lines) in (tuple, list) and len(lines) <= 2, "at most two lines required")
    canonical = []
    for line in lines:
        require(type(line) in (tuple, list) and len(line) == 3)
        canonical.append(normalize_line(*line))
    require(len(set(canonical)) == len(canonical), "duplicate deleted lines")
    work = DirectWork()
    if not limit or panel.lo > panel.hi:
        return [], asdict(work)
    base = inequalities(panel)
    candidates = []
    for signs in product((-1, 1), repeat=len(canonical)):
        work.direct_sign_cells += 1
        constraints = list(base)
        for sign, (a, b, c) in zip(signs, canonical):
            # Integral strict side: sign*(a*u+b*v-c) >= 1.
            constraints.append((sign * a, sign * b, -sign * c - 1))
        candidates.extend(cell_prefix(constraints, panel.lo, panel.hi, limit, work))
    # Sign cells are disjoint on lattice points; sorting merges fixed prefixes.
    require(len(set(candidates)) == len(candidates), "sign cells overlap")
    return sorted(candidates)[:limit], asdict(work)
