"""Checked polynomial-level covers of actual divisor points on xy=N.

This contract is narrower than a cover of the triangular modular support.
It nevertheless recovers every proper first divisor in the given interval and
suffix. Generation uses an exact quadratic Taylor shear and thirteen LLL-basis
combinations. Checking rebuilds the rational function from physical coordinates
and uses a separately expanded finite-difference cubic. No divisor or panel
point enumeration occurs in generation, checking, or cubic recovery.
"""
from fractions import Fraction
from itertools import product
from math import comb

from factoring_line_peeling import identity, integer, require, validate_panel
from factoring_quadratic_closure import (integer_polynomial_roots, lll_reduce,
    polynomial_value, sign_runs)
from factoring_symbolic import lattice_for_residue


def _validate(panel):
    validate_panel(panel)
    n, m, r = panel.n, panel.lattice.modulus, panel.lattice.a0
    require(n >= 3 and n % 2 == 1 and m >= 2 and m & (m - 1) == 0
            and 0 < r < m and r % 2 == 1,
            "hyperbola closure requires an odd input and a power-of-two modulus")
    require(panel.lattice == lattice_for_residue(n, m, r), "noncanonical suffix lattice")


def _parameters(panel):
    lat, n = panel.lattice, panel.n
    m, r, lam, y0 = lat.modulus, lat.a0, lat.slope, lat.ybase
    require((r * y0 - n) % (m * m) == 0 and (r * lam + y0) % m == 0)
    return m, r, lam, y0, (r * y0 - n) // (m * m), (r * lam + y0) // m


def _nearest(value):
    return (2 * value.numerator + value.denominator) // (2 * value.denominator)


def _integer_levels(low, high):
    return -((-low.numerator) // low.denominator), high.numerator // high.denominator


def _difference_numerator(polynomial, offset, slope):
    shifted = [sum(polynomial[j] * comb(j, i) for j in range(i, len(polynomial)))
               for i in range(len(polynomial))]
    result = [0] * (len(polynomial) + 1)
    for i, coefficient in enumerate(polynomial):
        result[i] += offset * shifted[i] - (offset + slope) * coefficient
        result[i + 1] += slope * (shifted[i] - coefficient)
    require(result[-1] == 0, "finite-difference degree did not decrease")
    return result[:-1]


def _extremal_coordinates(difference, lo, hi):
    if hi < lo:
        return []
    coordinates = {lo, hi}
    for first, last, _ in sign_runs(difference, lo, hi - 1):
        coordinates.add(first)
        coordinates.add(last + 1)
    return sorted(coordinates)


def integer_ratio_range(polynomial, offset, slope, lo, hi):
    """Exact extrema of P(u)/(offset+slope*u) over integer lo<=u<=hi.

    The polynomial has degree at most three and the denominator must be positive
    throughout the interval. The range of an empty integer interval is None.
    Finite-difference sign runs locate extrema in bit-polynomial work, without a
    scan of the coordinate interval or a real-algebraic-number representation.
    """
    require(type(polynomial) in (tuple, list) and 1 <= len(polynomial) <= 4
            and all(integer(x) for x in polynomial))
    require(all(integer(x) for x in (offset, slope, lo, hi)))
    if hi < lo:
        return None
    require(offset + slope * lo > 0 and offset + slope * hi > 0,
            "rational denominator must be positive")
    difference = _difference_numerator(polynomial, offset, slope)
    values = [Fraction(polynomial_value(polynomial, u), offset + slope * u)
              for u in _extremal_coordinates(difference, lo, hi)]
    return min(values), max(values)


def _quotient_polynomial(panel, coefficients):
    """Integral P with g(u,v_hyperbola)/M = P(u)/(r+M*u)."""
    a, b, c, d = coefficients
    m, r, lam, _, constant, linear = _parameters(panel)
    numerators = (r * a - d * constant, m * a + r * b - d * linear,
                  m * b + r * c - d * lam)
    require(all(value % m == 0 for value in numerators), "invalid coefficient congruences")
    return tuple(value // m for value in numerators) + (c,)


def hyperbola_range(panel, coefficients):
    """Exact integer-coordinate range of g/M on the hyperbola, not the triangle."""
    _validate(panel)
    require(type(coefficients) in (tuple, list) and len(coefficients) == 4
            and all(integer(x) for x in coefficients))
    return integer_ratio_range(_quotient_polynomial(panel, coefficients),
                               panel.lattice.a0, panel.lattice.modulus, panel.lo, panel.hi)


def candidate_coefficients(panel, work=None):
    """Yield thirteen candidates from a quadratic Taylor-sheared coefficient lattice.

    With center u0, radius U, and Taylor remainder bound W, the weighted lattice
    determinant is M^2*U^3*W. Its fixed-dimensional LLL reduction is a generator,
    not an optimization over all possible polynomials. Empty/singleton integer
    domains have a direct nonconstant certificate and require no reduction.
    """
    _validate(panel)
    if work is None:
        work = {}
    for key in ("lll_size_reductions", "lll_swaps"):
        work.setdefault(key, 0)
    m, r, lam, y0, constant, linear = _parameters(panel)
    if panel.hi <= panel.lo:
        yield -m * panel.lo, m, 0, 0
        return
    u0 = Fraction(panel.lo + panel.hi, 2)
    radius = Fraction(panel.hi - panel.lo, 2)
    x0 = r + m * u0
    x_min = r + m * panel.lo
    v0 = (Fraction(panel.n, x0) - y0 - m * lam * u0) / (m * m)
    derivative = -Fraction(panel.n, m * x0 * x0) - Fraction(lam, m)
    square = Fraction(panel.n, x0 ** 3)
    remainder = Fraction(panel.n * m * radius ** 3, x0 ** 3 * x_min)
    inverse = pow(r, -1, m)
    q0, q1, q2 = (-inverse * value % m for value in (constant, linear, lam))
    originals = ((m, 0, 0), (0, m, 0), (-q1, -q2, 1))
    rows = [(radius * (b + 2 * u0 * c + derivative * d),
             radius ** 2 * (c + square * d), remainder * d)
            for b, c, d in originals]
    reduced = lll_reduce(rows, originals, work)
    seen = set()
    for multipliers in product((-1, 0, 1), repeat=3):
        if not any(multipliers):
            continue
        b, c, d = (sum(multipliers[j] * reduced[j][i] for j in range(3)) for i in range(3))
        if next(value for value in (c, d, b) if value) < 0:
            b, c, d = -b, -c, -d
        if (b, c, d) in seen:
            continue
        seen.add((b, c, d))
        a = -d * q0 % m
        center_value = a + b * u0 + c * u0 * u0 + d * v0
        a -= m * _nearest(center_value / m)
        yield a, b, c, d


def close_panel_hyperbola(panel, cap=52):
    """Return a checked-candidate cover of all actual proper divisor points."""
    _validate(panel)
    require(integer(cap) and cap >= 1, "invalid hyperbola-level cap")
    work = dict(lll_size_reductions=0, lll_swaps=0, coefficient_candidates=0,
                hyperbola_levels=0, panel_count_queries=0)
    best = None
    for coefficients in candidate_coefficients(panel, work):
        work["coefficient_candidates"] += 1
        bounds = hyperbola_range(panel, coefficients)
        if bounds is None:
            lower, upper, width = 1, 0, Fraction(0)
        else:
            low, high = bounds
            lower, upper = _integer_levels(low, high)
            width = high - low
        count = max(0, upper - lower + 1)
        key = count, width, sum(abs(value).bit_length() for value in coefficients), coefficients
        if best is None or key < best[0]:
            best = key, coefficients, lower, upper
    _, coefficients, lower, upper = best
    work["hyperbola_levels"] = max(0, upper - lower + 1)
    if work["hyperbola_levels"] > cap:
        return dict(status="unresolved", certificate=None, work=work)
    certificate = dict(schema_version=1, kind="hyperbola-only", panel=identity(panel),
                       level_budget=cap, coefficients=list(coefficients),
                       levels=list(range(lower, upper + 1)))
    return dict(status="closed", certificate=certificate, work=work)


def _checker_range(panel, coefficients):
    """Independent physical expansion, sharing only the integer sign primitive."""
    if panel.hi < panel.lo:
        return None
    a, b, c, d = coefficients
    n, lat = panel.n, panel.lattice
    m, r, lam, y0 = lat.modulus, lat.a0, lat.slope, lat.ybase
    # The positive denominator is M^3*(r+M*u)*(r+M*(u+1)).
    z0, z1, z2 = r * (r + m), m * (2 * r + m), m * m
    t0, t1 = m * m * (c + b) - d * m * lam, 2 * m * m * c
    difference = (z0 * t0 - d * n * m, z0 * t1 + z1 * t0,
                  z1 * t1 + z2 * t0, z2 * t1)
    def value(u):
        x = r + m * u
        y = Fraction(n, x)
        v = (y - y0 - m * lam * u) / (m * m)
        return (a + b * u + c * u * u + d * v) / m
    # Spell out the endpoint collection separately from the generator helper.
    coordinates = {panel.lo, panel.hi}
    for first, last, _ in sign_runs(difference, panel.lo, panel.hi - 1):
        coordinates.update((first, last + 1))
    values = [value(u) for u in coordinates]
    return min(values), max(values)


def verify_hyperbola_cover(panel, certificate):
    """Check the all-proper-divisor contract; this is not a modular-support cover."""
    try:
        _validate(panel)
        require(type(certificate) is dict and set(certificate) == {
            "schema_version", "kind", "panel", "level_budget", "coefficients", "levels"})
        require(integer(certificate["schema_version"]) and certificate["schema_version"] == 1)
        require(certificate["kind"] == "hyperbola-only")
        require(type(certificate["panel"]) is list and all(integer(x) for x in certificate["panel"]))
        require(certificate["panel"] == identity(panel))
        cap = certificate["level_budget"]
        require(integer(cap) and cap >= 1)
        coefficients = certificate["coefficients"]
        require(type(coefficients) is list and len(coefficients) == 4 and all(integer(x) for x in coefficients))
        a, b, c, d = coefficients
        require(b or c or d, "constant polynomial cannot recover factors")
        lat, n = panel.lattice, panel.n
        m, r, lam, y0 = lat.modulus, lat.a0, lat.slope, lat.ybase
        # Reconstruct these coefficients instead of calling _parameters/q support.
        require((r * y0 - n) % (m * m) == 0 and (r * lam + y0) % m == 0)
        constant, linear = (r * y0 - n) // (m * m), (r * lam + y0) // m
        require((r * a - d * constant) % m == 0 and (r * b - d * linear) % m == 0
                and (r * c - d * lam) % m == 0, "invalid coefficient congruences")
        bounds = _checker_range(panel, coefficients)
        lower, upper = (1, 0) if bounds is None else _integer_levels(*bounds)
        levels = certificate["levels"]
        require(type(levels) is list and all(integer(x) for x in levels) and len(levels) <= cap)
        require(len(levels) == max(0, upper - lower + 1))
        return all(level == lower + index for index, level in enumerate(levels))
    except (AttributeError, KeyError, IndexError, TypeError, ValueError, ZeroDivisionError):
        return False


def recover_hyperbola_factors(panel, certificate):
    """Recover every proper first divisor in this interval and canonical suffix."""
    require(verify_hyperbola_cover(panel, certificate), "invalid hyperbola cover")
    polynomial = _quotient_polynomial(panel, certificate["coefficients"])
    m, r, n, found = panel.lattice.modulus, panel.lattice.a0, panel.n, set()
    for level in certificate["levels"]:
        equation = list(polynomial)
        equation[0] -= level * r
        equation[1] -= level * m
        for u in integer_polynomial_roots(equation, panel.lo, panel.hi):
            x = r + m * u
            if 1 < x < n and n % x == 0 and panel.contains((x, n // x)):
                found.add(x)
    return sorted(found)
