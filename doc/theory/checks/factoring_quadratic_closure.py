"""Checked modular-quadratic level covers for exact factoring panels.

The fixed-dimensional LLL generator is an established small-polynomial device.
Certificates prove complete coverage without enumerating modular support, and
integer cubic roots are isolated without divisor enumeration. See the companion
note for scope, a strict width separation, and the unchanged global exponent.
"""
from fractions import Fraction
from itertools import product
from math import comb

from factoring_line_peeling import identity, integer, require, triangle_vertices, validate_panel
from factoring_quadratic_support import QuadraticSupport
from factoring_symbolic import lattice_for_residue


def _validate(panel):
    validate_panel(panel)
    n, m, r = panel.n, panel.lattice.modulus, panel.lattice.a0
    require(n >= 3 and n % 2 == 1 and m >= 4 and m & (m - 1) == 0
            and m.bit_length() % 2 == 1 and 0 < r < m and r % 2 == 1,
            "quadratic closure requires an odd input and a power-of-four modulus")
    require(panel.lattice == lattice_for_residue(n, m, r), "noncanonical suffix lattice")


def evaluate(coefficients, u, v):
    a, b, c, d = coefficients
    return a + b * u + c * u * u + d * v


def quadratic_range(vertices, coefficients):
    """Exact extrema of a+bu+cu^2+dv on a nondegenerate triangle."""
    a, b, c, d = coefficients
    values = [evaluate(coefficients, *point) for point in vertices]
    for first, second in zip(vertices, vertices[1:] + vertices[:1]):
        u, v = first
        du, dv = second[0] - u, second[1] - v
        second_coefficient = c * du * du
        first_coefficient = (b + 2 * c * u) * du + d * dv
        if second_coefficient:
            position = -first_coefficient / (2 * second_coefficient)
            if 0 < position < 1:
                values.append(evaluate(coefficients, u + position * du, v + position * dv))
    return min(values), max(values)


def _gram_schmidt(rows):
    orthogonal, norms, mu = [], [], [[Fraction(0) for _ in rows] for _ in rows]
    for i, row in enumerate(rows):
        residual = list(row)
        for j, prior in enumerate(orthogonal):
            mu[i][j] = sum(x * y for x, y in zip(row, prior)) / norms[j]
            residual = [x - mu[i][j] * y for x, y in zip(residual, prior)]
        orthogonal.append(residual)
        norm = sum(x * x for x in residual)
        require(norm > 0, "singular coefficient lattice")
        norms.append(norm)
    return mu, norms


def _nearest(value):
    return (2 * value.numerator + value.denominator) // (2 * value.denominator)


def lll_reduce(rows, originals, work):
    """Exact delta=3/4 LLL, retaining the integral coefficient preimages."""
    rows = [list(map(Fraction, row)) for row in rows]
    originals = [list(row) for row in originals]
    k = 1
    while k < len(rows):
        for j in range(k - 1, -1, -1):
            mu, _ = _gram_schmidt(rows)
            multiple = _nearest(mu[k][j])
            if multiple:
                rows[k] = [x - multiple * y for x, y in zip(rows[k], rows[j])]
                originals[k] = [x - multiple * y for x, y in zip(originals[k], originals[j])]
                work["lll_size_reductions"] += 1
        mu, norms = _gram_schmidt(rows)
        if norms[k] >= (Fraction(3, 4) - mu[k][k - 1] ** 2) * norms[k - 1]:
            k += 1
        else:
            rows[k], rows[k - 1] = rows[k - 1], rows[k]
            originals[k], originals[k - 1] = originals[k - 1], originals[k]
            k = max(1, k - 1)
            work["lll_swaps"] += 1
    return originals


def _levels(low, high, modulus):
    low, high = Fraction(low, modulus), Fraction(high, modulus)
    return -((-low.numerator) // low.denominator), high.numerator // high.denominator


def _candidate_coefficients(panel, vertices, work):
    support = QuadraticSupport(panel.n, panel.lattice.modulus, panel.lattice.a0)
    quadratic, linear, constant = support.q
    left, right = vertices[:2]
    center_u = (left[0] + right[0]) / 2
    radius_u = (right[0] - left[0]) / 2
    slope = (right[1] - left[1]) / (right[0] - left[0])
    remainders = [v - slope * u for u, v in vertices]
    center_v = (min(remainders) + max(remainders)) / 2
    radius_v = (max(remainders) - min(remainders)) / 2
    require(radius_u > 0 and radius_v > 0)
    m = panel.lattice.modulus
    originals = ((m, 0, 0), (0, m, 0), (-linear, -quadratic, 1))
    rows = [(radius_u * (b + 2 * center_u * c + slope * d), radius_u ** 2 * c, radius_v * d)
            for b, c, d in originals]
    reduced = lll_reduce(rows, originals, work)
    seen = set()
    for multipliers in product((-1, 0, 1), repeat=3):
        if not any(multipliers):
            continue
        b, c, d = (sum(multipliers[j] * reduced[j][i] for j in range(3)) for i in range(3))
        if next(x for x in (c, d, b) if x) < 0:
            b, c, d = -b, -c, -d
        if (b, c, d) in seen:
            continue
        seen.add((b, c, d))
        a = -d * constant % m
        value = evaluate((a, b, c, d), center_u, center_v + slope * center_u)
        a -= m * _nearest(value / m)
        yield a, b, c, d


def close_panel_quadratic(panel, cap=52):
    """Try at most thirteen short coefficient combinations and return a cover.

    The generator is bounded and is not an optimizer over all polynomials.
    The only candidate enumeration is in a fixed three-dimensional coefficient
    basis, never over the panel, residue classes, or a numeric root interval.
    """
    _validate(panel)
    require(integer(cap) and cap >= 1, "invalid quadratic-level cap")
    work = dict(lll_size_reductions=0, lll_swaps=0, coefficient_candidates=0,
                quadratic_levels=0, panel_count_queries=0)
    vertices, best = triangle_vertices(panel), None
    for coefficients in _candidate_coefficients(panel, vertices, work):
        work["coefficient_candidates"] += 1
        low, high = quadratic_range(vertices, coefficients)
        lower, upper = _levels(low, high, panel.lattice.modulus)
        count = max(0, upper - lower + 1)
        key = count, high - low, sum(abs(x).bit_length() for x in coefficients), coefficients
        if best is None or key < best[0]:
            best = key, coefficients, lower, upper
    _, coefficients, lower, upper = best
    work["quadratic_levels"] = max(0, upper - lower + 1)
    if work["quadratic_levels"] > cap:
        return dict(status="unresolved", certificate=None, work=work)
    certificate = dict(schema_version=1, panel=identity(panel), level_budget=cap,
                       coefficients=list(coefficients), levels=list(range(lower, upper + 1)))
    return dict(status="closed", certificate=certificate, work=work)


def _checker_range(panel, coefficients):
    """Reconstruct edges from physical vertices and interpolate their quadratics."""
    n, left, right, lat = panel.n, panel.left, panel.right, panel.lattice
    physical = ((Fraction(left), Fraction(n, left)), (Fraction(right), Fraction(n, right)),
                (Fraction(2 * left * right, left + right), Fraction(2 * n, left + right)))
    def physical_value(point):
        x, y = point
        u = (x - lat.a0) / lat.modulus
        v = (y - lat.ybase - lat.modulus * lat.slope * u) / lat.modulus ** 2
        return evaluate(coefficients, u, v)
    values = [physical_value(point) for point in physical]
    for index in range(3):
        first, second = physical[index], physical[(index + 1) % 3]
        midpoint = tuple((x + y) / 2 for x, y in zip(first, second))
        f0, f1, fm = physical_value(first), physical_value(second), physical_value(midpoint)
        square = 2 * (f0 + f1 - 2 * fm)
        linear = f1 - f0 - square
        if square and 0 < -linear / (2 * square) < 1:
            values.append(f0 - linear ** 2 / (4 * square))
    return min(values), max(values)


def verify_quadratic_cover(panel, certificate):
    """No LLL, floor sums, residue enumeration, or quadratic-support oracle."""
    try:
        _validate(panel)
        require(type(certificate) is dict and set(certificate) == {
            "schema_version", "panel", "level_budget", "coefficients", "levels"})
        require(integer(certificate["schema_version"]) and certificate["schema_version"] == 1)
        require(type(certificate["panel"]) is list and all(integer(x) for x in certificate["panel"]))
        require(certificate["panel"] == identity(panel))
        cap = certificate["level_budget"]
        require(integer(cap) and cap >= 1)
        coefficients = certificate["coefficients"]
        require(type(coefficients) is list and len(coefficients) == 4 and all(integer(x) for x in coefficients))
        a, b, c, d = coefficients
        require(b or c or d, "constant polynomial cannot recover factors")
        m, r, lam, y0 = (panel.lattice.modulus, panel.lattice.a0,
                          panel.lattice.slope, panel.lattice.ybase)
        constant, linear = (r * y0 - panel.n) // (m * m), (r * lam + y0) // m
        require((r * a - d * constant) % m == 0 and (r * b - d * linear) % m == 0
                and (r * c - d * lam) % m == 0, "polynomial does not vanish on modular support")
        low, high = _checker_range(panel, coefficients)
        lower, upper = _levels(low, high, m)
        levels = certificate["levels"]
        require(type(levels) is list and all(integer(x) for x in levels) and len(levels) <= cap)
        require(len(levels) == max(0, upper - lower + 1))
        return all(level == lower + index for index, level in enumerate(levels))
    except (AttributeError, KeyError, IndexError, TypeError, ValueError, ZeroDivisionError):
        return False


def _trim(polynomial):
    polynomial = list(polynomial)
    while len(polynomial) > 1 and polynomial[-1] == 0:
        polynomial.pop()
    return polynomial


def polynomial_value(polynomial, value):
    result = 0
    for coefficient in reversed(polynomial):
        result = result * value + coefficient
    return result


def _append_run(runs, lo, hi, sign):
    if lo > hi:
        return
    if runs and runs[-1][2] == sign and runs[-1][1] + 1 == lo:
        runs[-1] = runs[-1][0], hi, sign
    else:
        runs.append((lo, hi, sign))


def _first_true(lo, hi, predicate):
    """First true on a false-then-true interval, or hi+1."""
    upper = hi + 1
    while lo < upper:
        mid = (lo + upper) // 2
        if predicate(mid):
            upper = mid
        else:
            lo = mid + 1
    return lo


def sign_runs(polynomial, lo, hi):
    """Exact integer sign intervals using finite differences and binary search."""
    if hi < lo:
        return []
    polynomial = _trim(polynomial)
    if len(polynomial) == 1:
        value = polynomial[0]
        return [(lo, hi, (value > 0) - (value < 0))]
    difference = [sum(polynomial[j] * comb(j, i) for j in range(i + 1, len(polynomial)))
                  for i in range(len(polynomial) - 1)]
    monotonicity = sign_runs(difference, lo, hi - 1) if lo < hi else []
    runs, next_lo = [], lo
    intervals = [(first, last + 1, sign) for first, last, sign in monotonicity]
    if not intervals:
        intervals = [(lo, hi, 0)]
    for first, last, sign in intervals:
        first = max(first, next_lo)
        if first > last:
            continue
        if sign == 0:
            value = polynomial_value(polynomial, first)
            _append_run(runs, first, last, (value > 0) - (value < 0))
        else:
            def value_at(x):
                return sign * polynomial_value(polynomial, x)
            nonnegative = _first_true(first, last, lambda x: value_at(x) >= 0)
            positive = _first_true(nonnegative, last, lambda x: value_at(x) > 0)
            _append_run(runs, first, nonnegative - 1, -sign)
            _append_run(runs, nonnegative, positive - 1, 0)
            _append_run(runs, positive, last, sign)
        next_lo = last + 1
    return runs


def integer_polynomial_roots(polynomial, lo, hi):
    require(all(integer(x) for x in polynomial) and integer(lo) and integer(hi))
    polynomial = _trim(polynomial)
    require(any(polynomial) and len(polynomial) <= 4, "expected nonzero polynomial of degree at most three")
    roots = []
    for first, last, sign in sign_runs(polynomial, lo, hi):
        if sign == 0:
            require(last - first + 1 <= len(polynomial) - 1, "too many roots")
            roots.extend(range(first, last + 1))
    return roots


def recover_quadratic_factors(panel, certificate):
    """All proper first factors represented in a verified covered panel."""
    require(verify_quadratic_cover(panel, certificate), "invalid quadratic cover")
    a, b, c, d = certificate["coefficients"]
    lat, n, found = panel.lattice, panel.n, set()
    m, r = lat.modulus, lat.a0
    constant, linear = (r * lat.ybase - n) // (m * m), (r * lat.slope + lat.ybase) // m
    for level in certificate["levels"]:
        intercept = a - level * m
        polynomial = (r * intercept - d * constant,
                      m * intercept + r * b - d * linear,
                      m * b + r * c - d * lat.slope, m * c)
        for u in integer_polynomial_roots(polynomial, panel.lo, panel.hi):
            x = r + m * u
            if 1 < x < n and n % x == 0 and panel.contains((x, n // x)):
                found.add(x)
    return sorted(found)
