"""Exact lattice-width closure for rational factoring triangles.

The minimum-width direction is global: two-dimensional Gauss reduction plus a
proved constant-size reduced-coordinate search. It is not a sampled-direction
heuristic. Existing cover verification and line-root recovery remain unchanged.
See factoring-width-closure.md for the reduction and the fixed-cap guarantee.
"""
from dataclasses import asdict, dataclass
from fractions import Fraction
from math import gcd, lcm

from factoring_line_peeling import (identity, integer, require, triangle_vertices,
                                    validate_panel)
from factoring_symbolic import intersect_line


@dataclass
class Work:
    width_gauss_steps: int = 0
    width_direction_tests: int = 0
    width_layer_count: int = 0
    width_panel_count_queries: int = 0


def dot(first, second):
    return first[0] * second[0] + first[1] * second[1]


def subtract(first, scale, second):
    return first[0] - scale * second[0], first[1] - scale * second[1]


def primitive(direction):
    a, b = direction
    common = gcd(a, b)
    require(common > 0, "zero width direction")
    a, b = a // common, b // common
    if a < 0 or (a == 0 and b < 0):
        a, b = -a, -b
    return a, b


def gauss_reduce(first, second, work):
    """Reduce an integral nonsingular basis, retaining its integer preimages."""
    require(first[0] * second[1] != first[1] * second[0], "singular triangle")
    first_direction, second_direction = (1, 0), (0, 1)
    while True:
        work.width_gauss_steps += 1
        if dot(first, first) > dot(second, second):
            first, second = second, first
            first_direction, second_direction = second_direction, first_direction
        norm = dot(first, first)
        # Nearest integer, with exact half-integers rounded toward +infinity.
        quotient = (2 * dot(first, second) + norm) // (2 * norm)
        if quotient == 0:
            return first, second, first_direction, second_direction
        second = subtract(second, quotient, first)
        second_direction = subtract(second_direction, quotient, first_direction)


def minimum_width(vertices, work=None):
    """Return primitive direction and exact rational support interval.

    Input is three noncollinear rational vertices. No floating point, integer
    point enumeration, or assumption about their signs is used.
    """
    require(len(vertices) == 3 and all(len(point) == 2 for point in vertices))
    require(all(type(value) in (int, Fraction) for point in vertices for value in point),
            "vertices must be exact rational coordinates")
    vertices = tuple(tuple(Fraction(value) for value in point) for point in vertices)
    work = work if work is not None else Work()
    origin = vertices[0]
    edges = tuple(tuple(point[j] - origin[j] for j in range(2)) for point in vertices[1:])
    denominator = lcm(*(value.denominator for edge in edges for value in edge))
    first = tuple(int(denominator * edge[0]) for edge in edges)
    second = tuple(int(denominator * edge[1]) for edge in edges)
    _, _, first_direction, second_direction = gauss_reduce(first, second, work)
    directions = set()
    for i in range(-3, 4):
        for j in range(-3, 4):
            if i or j:
                directions.add(primitive((i * first_direction[0] + j * second_direction[0],
                                          i * first_direction[1] + j * second_direction[1])))
    best = None
    for direction in sorted(directions):
        work.width_direction_tests += 1
        s = first[0] * direction[0] + second[0] * direction[1]
        t = first[1] * direction[0] + second[1] * direction[1]
        candidate = max(abs(s), abs(t), abs(s-t)), direction
        if best is None or candidate < best:
            best = candidate
    direction = best[1]
    projections = tuple(direction[0] * u + direction[1] * v for u, v in vertices)
    return direction, min(projections), max(projections)


def close_panel_width(panel, max_layers=52):
    """Cover all lattice points by at most max_layers parallel integer lines.

    The cap applies to every integer layer intersecting the real triangle,
    including layers with no lattice points in that intersection. Certificate
    checking is still the independent rational-edge cover checker.
    """
    validate_panel(panel)
    require(integer(max_layers) and max_layers >= 1, "invalid width-layer cap")
    work = Work()
    direction, low, high = minimum_width(triangle_vertices(panel), work)
    lower = -((-low.numerator) // low.denominator)
    upper = high.numerator // high.denominator
    count = max(0, upper - lower + 1)
    work.width_layer_count = count
    if count > max_layers:
        return dict(status="unresolved", certificate=None, work=asdict(work))
    lines = [[*direction, level] for level in range(lower, upper + 1)]
    work.width_panel_count_queries += 1
    certificate = dict(schema_version=1, panel=identity(panel), degree_budget=max_layers,
                       lines=lines, exception_points=[], candidate_count=panel.count())
    return dict(status="closed", certificate=certificate, work=asdict(work))


def verify_width_cover(panel, certificate):
    """Check every real-triangle integer layer without trusting width reduction.

    Physical vertex projections are recomputed directly. No pairwise line
    intersections or per-line clipping is needed for a parallel-layer cover.
    The generic verifier remains an independent cross-check in controls.
    """
    try:
        validate_panel(panel)
        require(type(certificate) is dict and set(certificate) == {
            "schema_version", "panel", "degree_budget", "lines",
            "exception_points", "candidate_count"})
        require(integer(certificate["schema_version"]) and certificate["schema_version"] == 1)
        require(type(certificate["panel"]) is list and all(integer(x) for x in certificate["panel"]))
        require(certificate["panel"] == identity(panel))
        budget = certificate["degree_budget"]
        require(integer(budget) and budget >= 1)
        require(type(certificate["exception_points"]) is list and not certificate["exception_points"])
        require(type(certificate["lines"]) is list and len(certificate["lines"]) <= budget)
        require(integer(certificate["candidate_count"]) and certificate["candidate_count"] == panel.count())
        lines = certificate["lines"]
        if not lines:
            return certificate["candidate_count"] == 0
        require(all(type(line) is list and len(line) == 3 and all(integer(x) for x in line)
                    for line in lines))
        a, b, _ = lines[0]
        require((a, b) == primitive((a, b)))
        lat, left, right, n = panel.lattice, panel.left, panel.right, panel.n
        physical_a = a * lat.modulus - b * lat.slope
        constant = -physical_a * lat.a0 - b * lat.ybase
        physical_vertices = ((Fraction(left), Fraction(n, left)),
                             (Fraction(right), Fraction(n, right)),
                             (Fraction(2 * left * right, left + right), Fraction(2 * n, left + right)))
        values = [(physical_a * x + b * y + constant) / lat.modulus ** 2
                  for x, y in physical_vertices]
        low, high = min(values), max(values)
        lower = -((-low.numerator) // low.denominator)
        upper = high.numerator // high.denominator
        require(len(lines) == max(0, upper - lower + 1))
        return all(line == [a, b, lower + index] for index, line in enumerate(lines))
    except (AttributeError, KeyError, IndexError, TypeError, ValueError, ZeroDivisionError):
        return False


def recover_width_factors(panel, certificate):
    """Check a parallel-layer cover and solve each exact line-hyperbola system."""
    require(verify_width_cover(panel, certificate), "invalid width cover")
    lat, candidates = panel.lattice, set()
    for a, b, c in certificate["lines"]:
        physical_a = a * lat.modulus - b * lat.slope
        physical_c = c * lat.modulus ** 2 + physical_a * lat.a0 + b * lat.ybase
        candidates.update(intersect_line(panel.n, (physical_a, b, physical_c)))
    return sorted(x for x in candidates if 1 < x < panel.n and panel.n % x == 0
                  and panel.contains((x, panel.n // x)))
