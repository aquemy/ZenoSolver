"""Exact count-only closure of convex affine-lattice factoring panels.

Generation uses floor-count rank/select and removes at most d lines. Checking
uses rational triangle/line intersections instead of the generator's integer
line parameterization. No candidate-set enumeration or higher moments occur
in either path. Theorem scope and prior art: factoring-convex-closure-barrier.md.
"""
from dataclasses import asdict, dataclass
from fractions import Fraction
from math import gcd

from factoring_symbolic import Panel, intersect_line


def integer(value):
    return type(value) is int


def require(condition, message="invalid line-peeling input"):
    if not condition:
        raise ValueError(message)


def identity(panel):
    lat = panel.lattice
    return [panel.n, panel.left, panel.right, lat.modulus, lat.a0,
            lat.b0, lat.slope, lat.intercept]


def validate_panel(panel):
    require(isinstance(panel, Panel))
    values = identity(panel)
    require(all(integer(x) for x in values))
    require(panel.n > 0 and 1 <= panel.left < panel.right and panel.lattice.modulus > 0)
    rebuilt = Panel(panel.n, panel.left, panel.right, panel.lattice)
    names = ("lo", "hi", "split", "upper", "neg_lower_left", "neg_lower_right")
    require(all(getattr(panel, name) == getattr(rebuilt, name) for name in names))


def normalize_line(a, b, c):
    require(all(integer(x) for x in (a, b, c)) and (a or b))
    g = gcd(a, b)
    require(c % g == 0, "line has no integer points")
    a, b, c = a // g, b // g, c // g
    if a < 0 or (a == 0 and b < 0):
        a, b, c = -a, -b, -c
    return a, b, c


def through(first, second):
    require(first != second)
    a, b = second[1] - first[1], first[0] - second[0]
    return normalize_line(a, b, a * first[0] + b * first[1])


def ceildiv(a, b):
    require(b > 0)
    return -((-a) // b)


def bezout(a, b):
    old_r, r, old_s, s, old_t, t = abs(a), abs(b), 1, 0, 0, 1
    while r:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    require(old_r == 1)
    return old_s if a >= 0 else -old_s, old_t if b >= 0 else -old_t


def inequalities(panel):
    au, bu, mu = panel.upper
    al, bl, ml = panel.neg_lower_left
    ar, br, mr = panel.neg_lower_right
    return ((1, 0, -panel.lo), (-1, 0, panel.hi),
            (au, -mu, bu), (al, ml, bl), (ar, mr, br))


def inside(panel, point):
    u, v = point
    return all(a * u + b * v + c >= 0 for a, b, c in inequalities(panel))


def restrict_interval(lo, hi, coefficient, constant):
    """Intersect integer [lo,hi] with coefficient*t+constant>=0."""
    if coefficient > 0:
        bound = ceildiv(-constant, coefficient)
        lo = bound if lo is None else max(lo, bound)
    elif coefficient < 0:
        bound = constant // (-coefficient)
        hi = bound if hi is None else min(hi, bound)
    elif constant < 0:
        return 1, 0
    return lo, hi


def line_segment(panel, line):
    a, b, c = line
    u, v = bezout(a, b)
    u, v, du, dv = u * c, v * c, b, -a
    lo = hi = None
    for alpha, beta, gamma in inequalities(panel):
        lo, hi = restrict_interval(lo, hi, alpha * du + beta * dv,
                                   alpha * u + beta * v + gamma)
        if lo is not None and hi is not None and lo > hi:
            return u, v, du, dv, 1, 0
    require(lo is not None and hi is not None, "unbounded panel line")
    return u, v, du, dv, lo, hi


def line_intersection(first, second):
    a, b, c = first
    d, e, f = second
    determinant = a * e - d * b
    if not determinant:
        return None
    un, vn = c * e - f * b, a * f - d * c
    if un % determinant or vn % determinant:
        return None
    return un // determinant, vn // determinant


@dataclass
class Work:
    panel_count_queries: int = 0
    line_interval_counts: int = 0
    intersection_tests: int = 0
    select_requests: int = 0
    select_steps: int = 0
    sampled_points: int = 0
    line_removals: int = 0


class Remaining:
    """Rank/select over a panel after deleting an explicitly bounded line union."""
    def __init__(self, panel, lines=(), work=None):
        self.panel, self.lines = panel, tuple(lines)
        require(len(set(self.lines)) == len(self.lines), "duplicate lines")
        self.work = work if work is not None else Work()
        self.segments = tuple(line_segment(panel, line) for line in self.lines)
        crossings = {}
        for i, first in enumerate(self.lines):
            for j in range(i):
                self.work.intersection_tests += 1
                point = line_intersection(first, self.lines[j])
                if point is not None and inside(panel, point):
                    crossings.setdefault(point, set()).update((i, j))
        self.crossings = tuple((point, len(indices) - 1)
                               for point, indices in sorted(crossings.items()))

    def count(self, lo=None, hi=None):
        p = self.panel
        lo = p.lo if lo is None else max(p.lo, lo)
        hi = p.hi if hi is None else min(p.hi, hi)
        if hi < lo:
            return 0
        self.work.panel_count_queries += 1
        count = p.count(lo, hi)
        for u, v, du, dv, lower, upper in self.segments:
            self.work.line_interval_counts += 1
            lower, upper = restrict_interval(lower, upper, du, u - lo)
            lower, upper = restrict_interval(lower, upper, -du, hi - u)
            count -= max(0, upper - lower + 1)
        count += sum(multiplicity for (u, _), multiplicity in self.crossings if lo <= u <= hi)
        require(count >= 0, "negative remainder count")
        return count

    def select(self, rank):
        require(integer(rank) and 1 <= rank <= self.count(), "invalid point rank")
        self.work.select_requests += 1
        p = self.panel
        lo, hi = p.lo, p.hi
        while lo < hi:
            self.work.select_steps += 1
            mid = (lo + hi) // 2
            if self.count(p.lo, mid) >= rank:
                hi = mid
            else:
                lo = mid + 1
        u = lo
        rank -= self.count(p.lo, u - 1)
        lower, upper = p.vertical(u)
        excluded = set()
        for a, b, c in self.lines:
            if b == 0:
                require(a * u != c, "selected a removed column")
            elif (c - a * u) % b == 0:
                v = (c - a * u) // b
                if lower <= v <= upper:
                    excluded.add(v)
        v = lower + rank - 1
        for forbidden in sorted(excluded):
            if forbidden <= v:
                v += 1
        require(v <= upper and inside(p, (u, v)))
        require(all(a * u + b * v != c for a, b, c in self.lines))
        self.work.sampled_points += 1
        return u, v


SELECTORS = ("rank", "direct")


def select_prefix(remaining, limit, selector, extra_work):
    """Yield a fixed lexicographic prefix; keep direct diagnostics separate."""
    require(selector in SELECTORS, "unknown selector")
    if selector == "rank":
        for rank in range(1, limit + 1):
            yield remaining.select(rank)
        return
    from factoring_direct_select import select_first
    points, diagnostics = select_first(remaining.panel, remaining.lines, limit)
    require(len(points) == limit, "direct selector returned an incomplete prefix")
    require(points == sorted(set(points)), "direct prefix not distinct and ordered")
    for key, value in diagnostics.items():
        require(key.startswith("direct_") and integer(value) and value >= 0,
                "invalid direct work counter")
        extra_work[key] = (max(extra_work.get(key, 0), value) if key.endswith("_max_depth")
                           else extra_work.get(key, 0) + value)
    for point in points:
        require(inside(remaining.panel, point)
                and all(a * point[0] + b * point[1] != c
                        for a, b, c in remaining.lines), "invalid direct point")
        remaining.work.select_requests += 1
        remaining.work.sampled_points += 1
        yield point


def close_panel(panel, degree=2, selector="rank"):
    """Return an exact finite-cover candidate, or an unresolved result.

    Work counts are selected arithmetic categories, not a time or bit-cost sum.
    No promise that a low-degree vanishing polynomial exists is required.
    """
    validate_panel(panel)
    require(integer(degree) and degree >= 1)
    require(selector in SELECTORS, "unknown selector")
    require(selector != "direct" or degree <= 2,
            "direct selector supports degree at most two")
    work, lines, total, extra_work = Work(), [], None, {}
    while True:
        remaining = Remaining(panel, lines, work)
        count = remaining.count()
        if total is None:
            total = count
        if count <= degree * degree:
            points = list(select_prefix(remaining, count, selector, extra_work))
            certificate = dict(schema_version=1, panel=identity(panel), degree_budget=degree,
                               lines=[list(line) for line in lines],
                               exception_points=[list(point) for point in points],
                               candidate_count=total)
            return dict(status="closed", certificate=certificate, work=dict(asdict(work), **extra_work))
        if len(lines) == degree:
            return dict(status="unresolved", certificate=None, work=dict(asdict(work), **extra_work))
        residues = {}
        for point in select_prefix(remaining, degree * degree + 1, selector, extra_work):
            residue = point[0] % degree, point[1] % degree
            if residue in residues:
                lines.append(through(residues[residue], point))
                work.line_removals += 1
                break
            residues[residue] = point
        else:
            raise ValueError("residue collision missing")


def triangle_vertices(panel):
    """Independent rational coordinates of the real triangle's three vertices."""
    a, b, n, lat = panel.left, panel.right, panel.n, panel.lattice
    physical = ((Fraction(a), Fraction(n, a)), (Fraction(b), Fraction(n, b)),
                (Fraction(2 * a * b, a + b), Fraction(2 * n, a + b)))
    out = []
    for x, y in physical:
        u = (x - lat.a0) / lat.modulus
        v = (y - lat.ybase - lat.modulus * lat.slope * u) / lat.modulus ** 2
        out.append((u, v))
    return out


def checked_line_count(panel, line):
    """Count by triangle-edge intersection, independent of integer line_segment."""
    a, b, c = line
    vertices = triangle_vertices(panel)
    contacts = set()
    for first, second in zip(vertices, vertices[1:] + vertices[:1]):
        f = a * first[0] + b * first[1] - c
        g = a * second[0] + b * second[1] - c
        if f == 0:
            contacts.add(first)
        if g == 0:
            contacts.add(second)
        if f * g < 0:
            t = f / (f - g)
            contacts.add(tuple(x + t * (y - x) for x, y in zip(first, second)))
    if not contacts:
        return 0
    if b == 0:
        if c % a:
            return 0
        lower, upper = min(z[1] for z in contacts), max(z[1] for z in contacts)
    else:
        modulus = abs(b)
        residue = c * pow(a, -1, modulus) % modulus if modulus > 1 else 0
        lower = (min(z[0] for z in contacts) - residue) / modulus
        upper = (max(z[0] for z in contacts) - residue) / modulus
    low = ceildiv(lower.numerator, lower.denominator)
    high = upper.numerator // upper.denominator
    return max(0, high - low + 1)


def verify_cover(panel, certificate):
    """Verify full coverage; the generator's line parameterization is not trusted."""
    try:
        validate_panel(panel)
        require(type(certificate) is dict and set(certificate) == {
            "schema_version", "panel", "degree_budget", "lines",
            "exception_points", "candidate_count"})
        require(type(certificate["schema_version"]) is int and certificate["schema_version"] == 1)
        require(type(certificate["panel"]) is list and all(integer(x) for x in certificate["panel"]))
        require(certificate["panel"] == identity(panel))
        d = certificate["degree_budget"]
        require(integer(d) and d >= 1)
        require(type(certificate["lines"]) is list and len(certificate["lines"]) <= d)
        lines = []
        for line in certificate["lines"]:
            require(type(line) is list and len(line) == 3)
            require(tuple(line) == normalize_line(*line))
            lines.append(tuple(line))
        require(len(lines) == len(set(lines)))
        total = panel.count()
        require(integer(certificate["candidate_count"]) and certificate["candidate_count"] == total)
        covered = sum(checked_line_count(panel, line) for line in lines)
        intersections = set()
        for i, (a, b, c) in enumerate(lines):
            for e, f, g in lines[:i]:
                determinant = a * f - e * b
                if determinant:
                    intersections.add((Fraction(c * f - g * b, determinant),
                                       Fraction(a * g - e * c, determinant)))
        for u, v in intersections:
            if u.denominator != 1 or v.denominator != 1:
                continue
            physical = panel.lattice.point(int(u), int(v))
            if panel.contains(physical):
                multiplicity = sum(a * u + b * v == c for a, b, c in lines)
                covered -= multiplicity - 1
        points = certificate["exception_points"]
        require(type(points) is list and len(points) <= d * d)
        seen = set()
        for point in points:
            require(type(point) is list and len(point) == 2 and all(integer(x) for x in point))
            u, v = point
            require((u, v) not in seen and panel.contains(panel.lattice.point(u, v)))
            require(all(a * u + b * v != c for a, b, c in lines))
            seen.add((u, v))
        return 0 <= covered <= total and len(points) == total - covered
    except (AttributeError, KeyError, IndexError, TypeError, ValueError, ZeroDivisionError):
        return False


def recover_factors(panel, certificate):
    """Return every proper divisor represented by a valid cover of this panel."""
    require(verify_cover(panel, certificate), "invalid cover")
    lat = panel.lattice
    candidates = set()
    for a, b, c in certificate["lines"]:
        physical_a = a * lat.modulus - b * lat.slope
        physical_c = c * lat.modulus ** 2 + physical_a * lat.a0 + b * lat.ybase
        candidates.update(intersect_line(panel.n, (physical_a, b, physical_c)))
    for u, v in certificate["exception_points"]:
        x, y = lat.point(u, v)
        if x * y == panel.n:
            candidates.add(x)
    return sorted(x for x in candidates if 1 < x < panel.n and panel.n % x == 0
                  and panel.contains((x, panel.n // x)))
