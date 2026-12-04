"""Conditional square-root search through exact lattice-width layers.

This adapts the known Hittmeir/Harvey linear-form collision mechanism. A
negative answer excludes proper PRIME divisors in the panel, not all composite
factor pairs or modular candidates. Low-order bases explicitly remain unresolved.
The independent checker does not invoke the generator or width optimizer.
"""
from bisect import bisect_left
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt

from factoring_line_peeling import identity, integer, require, triangle_vertices, validate_panel
from factoring_symbolic import intersect_line, lattice_for_residue
from factoring_width_closure import Work as WidthWork, minimum_width, primitive


def polynomial_multiply(first, second, modulus, work=None):
    """Carry-safe Kronecker multiplication, with linear-time byte packing.

    Packed integers contain all coefficients and are larger than log(modulus).
    Counters expose their sizes; Python's big-integer multiplication is not
    assumed to use an asymptotically quasi-linear multiplication algorithm.
    """
    require(integer(modulus) and modulus >= 3)
    require(all(integer(c) and 0 <= c < modulus for c in first + second))
    work = Counter() if work is None else work
    if not first or not second:
        return []
    output_count = len(first) + len(second) - 1
    coefficient_bound = min(len(first), len(second)) * (modulus - 1) ** 2
    byte_width = (coefficient_bound.bit_length() + 7) // 8
    packed_first = int.from_bytes(b"".join(c.to_bytes(byte_width, "little") for c in first), "little")
    packed_second = int.from_bytes(b"".join(c.to_bytes(byte_width, "little") for c in second), "little")
    packed_result = packed_first * packed_second
    work["polynomial_products"] += 1
    work["coefficient_visits"] += len(first) + len(second) + output_count
    work["packed_input_bits_total"] += packed_first.bit_length() + packed_second.bit_length()
    work["packed_output_bits_total"] += packed_result.bit_length()
    work["maximum_packed_bits"] = max(work["maximum_packed_bits"], packed_first.bit_length(),
                                       packed_second.bit_length(), packed_result.bit_length())
    work["maximum_polynomial_degree"] = max(work["maximum_polynomial_degree"], output_count - 1)
    data = packed_result.to_bytes(output_count * byte_width, "little")
    return [int.from_bytes(data[i * byte_width:(i + 1) * byte_width], "little") % modulus
            for i in range(output_count)]


def product_polynomial(roots, modulus, work=None):
    work = Counter() if work is None else work
    level = [[-root % modulus, 1] for root in roots]
    if not level:
        return [1]
    while len(level) > 1:
        level = [polynomial_multiply(level[i], level[i + 1], modulus, work)
                 if i + 1 < len(level) else level[i] for i in range(0, len(level), 2)]
    return level[0]


def geometric_evaluate(coefficients, beta, steps, modulus, work=None):
    """Evaluate f(beta**i), 0<=i<steps, by one exact Bluestein convolution."""
    require(integer(steps) and steps >= 0 and integer(modulus) and modulus >= 3)
    require(integer(beta) and 0 <= beta < modulus and gcd(beta, modulus) == 1)
    require(coefficients and all(integer(c) and 0 <= c < modulus for c in coefficients))
    work = Counter() if work is None else work
    if not steps:
        return []
    degree = len(coefficients) - 1
    weighted, weight, ratio = [], 1, beta
    for coefficient in coefficients:
        weighted.append(coefficient * weight % modulus)
        weight, ratio = weight * ratio % modulus, ratio * beta % modulus
    inverse = pow(beta, -1, modulus)
    weight = pow(beta, -degree * (degree + 1) // 2, modulus)
    ratio = pow(beta, degree, modulus)
    work["modular_power_calls"] += 3
    work["power_exponent_bits"] += 1 + abs(-degree * (degree + 1) // 2).bit_length() + degree.bit_length()
    chirp = []
    for unused in range(-degree, steps):
        chirp.append(weight)
        weight, ratio = weight * ratio % modulus, ratio * inverse % modulus
    convolution = polynomial_multiply(weighted, chirp, modulus, work)
    values, weight, ratio = [], 1, 1
    for index in range(steps):
        values.append(weight * convolution[degree + index] % modulus)
        weight, ratio = weight * ratio % modulus, ratio * beta % modulus
    work["modular_multiplications"] += 3 * len(coefficients) + 2 * len(chirp) + 3 * steps
    return values


def line_factor(n, a, b, c):
    """Exact physical-line recovery, including zero and signed coefficients."""
    if a == 0:
        value = c // b if c % b == 0 else 0
        return value if 1 < value < n and n % value == 0 else None
    if b == 0:
        value = c // a if c % a == 0 else 0
        return value if 1 < value < n and n % value == 0 else None
    discriminant = c * c - 4 * a * b * n
    if discriminant < 0:
        return None
    root = isqrt(discriminant)
    if root * root != discriminant:
        return None
    for numerator in (c - root, c + root):
        if numerator % (2 * a) == 0:
            value = numerator // (2 * a)
            if 1 < value < n and n % value == 0 and a * value + b * (n // value) == c:
                return value
    return None


def sorted_baby_index(sorted_babies, target):
    """Deterministic comparison lookup; integer hash collisions are irrelevant."""
    position = bisect_left(sorted_babies, (target, -1))
    if position < len(sorted_babies) and sorted_babies[position][0] == target:
        return sorted_babies[position][1]
    return None


def validate_layers(n, a, b, c0, step, count, alpha):
    require(all(integer(x) for x in (n, a, b, c0, step, count, alpha)), "noninteger layer input")
    require(n >= 3 and (a or b) and step > 0 and count >= 0 and 0 <= alpha < n,
            "invalid layer input")


def batch_layers(n, a, b, c0, step, count, alpha=2):
    """Find any proper factor or exclude proper prime-factor rows in these layers.

    Layer j is a*x+b*y=c0+step*j, 0<=j<count. A positive factor may lie
    outside the supplied layers, because an auxiliary GCD already suffices.
    Successful exclusion does not assert absence of composite-divisor rows.
    """
    validate_layers(n, a, b, c0, step, count, alpha)
    work = Counter()

    def result(status, factor=None, reason=None):
        return dict(status=status, factor=factor, reason=reason, work=dict(work))

    if not count:
        return result("no_prime_factor")
    divisor = gcd(alpha, n)
    work["gcds"] += 1
    if 1 < divisor < n:
        return result("factor", divisor)
    if divisor == n:
        return result("unresolved", reason="base")
    size = isqrt(count - 1) + 1
    blocks = (count + size - 1) // size
    beta = pow(alpha, step, n)
    work["modular_power_calls"] += 1
    work["power_exponent_bits"] += step.bit_length()
    babies = [1]
    for index in range(1, size):
        babies.append(babies[-1] * beta % n)
        work["modular_multiplications"] += 1
        divisor = gcd(babies[-1] - 1, n)
        work["gcds"] += 1
        if 1 < divisor < n:
            return result("factor", divisor)
        if divisor == n:
            return result("unresolved", reason="order")
    lookup = sorted((value, index) for index, value in enumerate(babies))
    gamma = pow(alpha, a + b * n - c0, n)
    giant_step = pow(beta, -size, n)
    work["modular_power_calls"] += 2
    work["power_exponent_bits"] += abs(a + b * n - c0).bit_length() + size.bit_length()
    giants = []
    for block in range(blocks):
        work["giant_steps"] += 1
        baby_index = sorted_baby_index(lookup, gamma)
        if baby_index is not None:
            work["exact_collisions"] += 1
            index = baby_index + size * block
            if index < count:
                work["line_checks"] += 1
                divisor = line_factor(n, a, b, c0 + step * index)
                if divisor:
                    return result("factor", divisor)
            else:
                work["padding_collisions"] += 1
        else:
            giants.append(gamma)
        gamma = gamma * giant_step % n
        work["modular_multiplications"] += 1
    polynomial = product_polynomial(giants, n, work)
    values = geometric_evaluate(polynomial, beta, size, n, work)
    work["baby_steps"] = size
    work["retained_giants"] = len(giants)
    for baby, value in zip(babies, values):
        divisor = gcd(value, n)
        work["gcds"] += 1
        if 1 < divisor < n:
            return result("factor", divisor)
        if divisor == n:
            work["collision_localizations"] += 1
            for giant in giants:
                divisor = gcd(baby - giant, n)
                work["gcds"] += 1
                if 1 < divisor < n:
                    return result("factor", divisor)
            raise RuntimeError("a nonzero difference product failed to expose a proper divisor")
    return result("no_prime_factor")


def verify_layer_exclusion(n, a, b, c0, step, count, alpha=2):
    """Separate proof-checking flow, sharing only exact polynomial primitives.

    No call to batch_layers, line_factor, or the width optimizer occurs. The
    existing independently structured line solver checks exact exponent hits.
    """
    try:
        validate_layers(n, a, b, c0, step, count, alpha)
        if count == 0:
            return True
        if gcd(alpha, n) != 1:
            return False
        size = isqrt(count - 1) + 1
        beta = pow(alpha, step, n)
        babies = []
        value = 1
        for index in range(size):
            if index and gcd(value - 1, n) != 1:
                return False
            babies.append(value)
            value = value * beta % n
        index_by_value = sorted((value, index) for index, value in enumerate(babies))
        target = pow(alpha, a + b * n - c0, n)
        advance = pow(beta, -size, n)
        remaining = []
        for block_start in range(0, count, size):
            baby_index = sorted_baby_index(index_by_value, target)
            if baby_index is not None:
                index = block_start + baby_index
                if index < count:
                    roots = intersect_line(n, (a, b, c0 + step * index))
                    if any(1 < x < n and n % x == 0 for x in roots):
                        return False
            else:
                remaining.append(target)
            target = target * advance % n
        polynomial = product_polynomial(remaining, n)
        return all(gcd(value, n) == 1 for value in geometric_evaluate(polynomial, beta, size, n))
    except (ArithmeticError, AttributeError, KeyError, TypeError, ValueError):
        return False


def validate_suffix_panel(panel):
    validate_panel(panel)
    n, lat = panel.n, panel.lattice
    require(n >= 3 and n % 2 == 1 and lat.modulus >= 2 and lat.modulus & (lat.modulus - 1) == 0)
    require(lat == lattice_for_residue(n, lat.modulus, lat.a0), "noncanonical suffix lattice")


def close_panel_bsgs(panel, alpha=2):
    """Conditional layer batch, with a small independently recomputable certificate."""
    validate_suffix_panel(panel)
    width_work = WidthWork()
    direction, low, high = minimum_width(triangle_vertices(panel), width_work)
    lower, upper = -((-low.numerator) // low.denominator), high.numerator // high.denominator
    a, b = direction
    lat = panel.lattice
    physical_a = a * lat.modulus - b * lat.slope
    step = lat.modulus ** 2
    c0 = lower * step + physical_a * lat.a0 + b * lat.ybase
    result = batch_layers(panel.n, physical_a, b, c0, step, max(0, upper - lower + 1), alpha)
    result["work"].update(width_gauss_steps=width_work.width_gauss_steps,
                          width_direction_tests=width_work.width_direction_tests,
                          width_layer_count=max(0, upper - lower + 1))
    result["certificate"] = (dict(schema_version=1, panel=identity(panel), direction=list(direction),
                                  lower=lower, upper=upper, alpha=alpha)
                             if result["status"] == "no_prime_factor" else None)
    return result


def verify_panel_exclusion(panel, certificate):
    """Check physical support bounds and prime exclusion, without trusting width selection."""
    try:
        validate_suffix_panel(panel)
        require(type(certificate) is dict and set(certificate) == {
            "schema_version", "panel", "direction", "lower", "upper", "alpha"})
        require(integer(certificate["schema_version"]) and certificate["schema_version"] == 1)
        require(type(certificate["panel"]) is list and all(integer(x) for x in certificate["panel"]))
        require(certificate["panel"] == identity(panel))
        direction = certificate["direction"]
        require(type(direction) is list and len(direction) == 2 and all(integer(x) for x in direction))
        a, b = direction
        require(tuple(direction) == primitive(direction))
        require(all(integer(certificate[key]) for key in ("lower", "upper", "alpha")))
        lat, n, left, right = panel.lattice, panel.n, panel.left, panel.right
        physical_a = a * lat.modulus - b * lat.slope
        constant = physical_a * lat.a0 + b * lat.ybase
        step = lat.modulus ** 2
        vertices = ((Fraction(left), Fraction(n, left)), (Fraction(right), Fraction(n, right)),
                    (Fraction(2 * left * right, left + right), Fraction(2 * n, left + right)))
        projections = [(physical_a * x + b * y - constant) / step for x, y in vertices]
        low, high = min(projections), max(projections)
        lower, upper = -((-low.numerator) // low.denominator), high.numerator // high.denominator
        require((certificate["lower"], certificate["upper"]) == (lower, upper))
        return verify_layer_exclusion(n, physical_a, b, lower * step + constant, step,
                                      max(0, upper - lower + 1), certificate["alpha"])
    except (ArithmeticError, AttributeError, KeyError, TypeError, ValueError):
        return False
