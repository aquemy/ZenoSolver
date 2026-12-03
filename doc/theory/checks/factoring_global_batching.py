"""Global shared-baby factoring search over a fixed geometric partition.

Known collision/product-tree ingredients are reused. The fifth-root partition
with exact width has a conditional fifth-exponent cost; fixed base2 failures
fall back to the unchanged complete width52 search. No novelty is asserted.
"""
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt

from factoring_layer_bsgs import (geometric_evaluate, line_factor, polynomial_multiply,
                                 product_polynomial, sorted_baby_index)
from factoring_line_peeling import identity, integer, require, triangle_vertices
from factoring_peeling_search import factor as width_factor, verify_result as verify_width_result
from factoring_symbolic import Panel, intersect_line, lattice_for_residue
from factoring_width_closure import Work as WidthWork, minimum_width, primitive

PARTITIONS = ("dyadic", "fifth")
DIRECTIONS = ("width", "coordinate")


def ceil_fifth_root(n):
    require(integer(n) and n >= 0, "invalid fifth-root argument")
    if not n:
        return 0
    low, high = 0, 1 << ((n.bit_length() + 4) // 5)
    while low + 1 < high:
        middle = (low + high) // 2
        if middle ** 5 >= n:
            high = middle
        else:
            low = middle
    return high


def partition_intervals(n, partition):
    """Disjoint integer bins; no real-number rounding or factor labels."""
    require(integer(n) and n >= 2 and partition in PARTITIONS)
    splits = 1 if partition == "dyadic" else ceil_fifth_root(n)
    left, limit = 2, isqrt(n)
    while left <= limit:
        right = min(2 * left - 1, limit)
        length = right - left + 1
        pieces = min(splits, length)
        for index in range(pieces):
            yield (left + index * length // pieces,
                   left + (index + 1) * length // pieces - 1)
        left *= 2


def validate_union(n, layers, step, alpha):
    require(integer(n) and n >= 3 and integer(step) and step > 0
            and integer(alpha) and 0 <= alpha < n, "invalid union input")
    require(type(layers) in (list, tuple), "layers must be explicit")
    for layer in layers:
        require(type(layer) in (list, tuple) and len(layer) == 4
                and all(integer(value) for value in layer), "invalid layer record")
        a, b, c0, count = layer
        require((a or b) and count >= 0, "invalid layer coefficients or count")


def batch_layer_union(n, layers, step=4, alpha=2):
    """One collision search for all supplied signed linear-form progressions.

    A negative result excludes proper PRIME-divisor rows throughout the union.
    A proper factor may be discovered by an auxiliary collision outside it.
    """
    validate_union(n, layers, step, alpha)
    work = Counter()
    total = sum(layer[3] for layer in layers)
    work["layer_total"] = total
    work["layer_groups"] = len(layers)

    def done(status, factor=None, reason=None):
        return dict(status=status, factor=factor, reason=reason, work=dict(work))

    if not total:
        return done("no_prime_factor")
    size = isqrt(total - 1) + 1
    work["baby_length"] = size
    divisor = gcd(alpha, n)
    work["gcds"] += 1
    if 1 < divisor < n:
        return done("factor", divisor)
    if divisor == n:
        return done("unresolved", reason="base")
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
            return done("factor", divisor)
        if divisor == n:
            return done("unresolved", reason="order")
    lookup = sorted((value, index) for index, value in enumerate(babies))
    advance = pow(beta, -size, n)
    work["modular_power_calls"] += 1
    work["power_exponent_bits"] += size.bit_length()
    giants = []
    for a, b, c0, count in layers:
        if not count:
            continue
        target = pow(alpha, a + b * n - c0, n)
        work["modular_power_calls"] += 1
        work["power_exponent_bits"] += abs(a + b * n - c0).bit_length()
        for offset in range(0, count, size):
            work["giant_steps"] += 1
            baby_index = sorted_baby_index(lookup, target)
            if baby_index is None:
                giants.append(target)
            else:
                work["exact_collisions"] += 1
                index = offset + baby_index
                if index < count:
                    work["line_checks"] += 1
                    divisor = line_factor(n, a, b, c0 + step * index)
                    if divisor is not None:
                        return done("factor", divisor, "exact_line")
                else:
                    work["padding_collisions"] += 1
            target = target * advance % n
            work["modular_multiplications"] += 1
    work["retained_giants"] = len(giants)
    polynomial = product_polynomial(giants, n, work)
    values = geometric_evaluate(polynomial, beta, size, n, work)
    for baby, value in zip(babies, values):
        divisor = gcd(value, n)
        work["gcds"] += 1
        if 1 < divisor < n:
            return done("factor", divisor, "polynomial_gcd")
        if divisor == n:
            work["collision_localizations"] += 1
            for giant in giants:
                divisor = gcd(baby - giant, n)
                work["gcds"] += 1
                if 1 < divisor < n:
                    return done("factor", divisor, "localized_gcd")
            raise RuntimeError("nonzero global differences failed to localize a zero product")
    return done("no_prime_factor")


def verify_layer_union_exclusion(n, layers, step=4, alpha=2):
    """Independent global checking flow, sharing exact polynomial arithmetic.

    Repeating the local checker once per panel would lose the global bound.
    Instead this checker reconstructs one union polynomial and one evaluation.
    """
    try:
        validate_union(n, layers, step, alpha)
        total = sum(row[3] for row in layers)
        if not total:
            return True
        if gcd(alpha, n) != 1:
            return False
        size = isqrt(total - 1) + 1
        beta = pow(alpha, step, n)
        powers, value = [], 1
        for index in range(size):
            if index and gcd(value - 1, n) != 1:
                return False
            powers.append(value)
            value = value * beta % n
        ordered = sorted((value, index) for index, value in enumerate(powers))
        advance = pow(beta, -size, n)
        remaining = []
        for a, b, c0, count in layers:
            if not count:
                continue
            target = pow(alpha, a + b * n - c0, n)
            for offset in range(0, count, size):
                index = sorted_baby_index(ordered, target)
                if index is None:
                    remaining.append(target)
                elif offset + index < count:
                    roots = intersect_line(n, (a, b, c0 + step * (offset + index)))
                    if any(1 < value < n and n % value == 0 for value in roots):
                        return False
                target = target * advance % n
        polynomial = product_polynomial(remaining, n)
        values = geometric_evaluate(polynomial, beta, size, n)
        return all(gcd(value, n) == 1 for value in values)
    except (ArithmeticError, AttributeError, KeyError, TypeError, ValueError):
        return False


def prepare_panel(panel, direction, geometry):
    vertices = triangle_vertices(panel)
    if direction == "width":
        measured = WidthWork()
        normal, low, high = minimum_width(vertices, measured)
        geometry["width_gauss_steps"] += measured.width_gauss_steps
        geometry["width_direction_tests"] += measured.width_direction_tests
    else:
        normal = 1, 0
        low, high = min(vertex[0] for vertex in vertices), max(vertex[0] for vertex in vertices)
    lower, upper = -((-low.numerator) // low.denominator), high.numerator // high.denominator
    a, b = normal
    lattice = panel.lattice
    physical_a = a * lattice.modulus - b * lattice.slope
    c0 = lower * lattice.modulus ** 2 + physical_a * lattice.a0 + b * lattice.ybase
    description = dict(left=panel.left, right=panel.right, kind="prime_exclusion",
                       normal=list(normal), lower=lower, upper=upper)
    return description, (physical_a, b, c0, max(0, upper - lower + 1))


def factor(n, partition="fifth", direction="width"):
    """Complete fixed-policy factor finder; all algorithm inputs derive from N."""
    require(integer(n) and n >= 2, "N must be an integer at least two")
    require(partition in PARTITIONS and direction in DIRECTIONS, "unknown fixed policy")
    panels, layers = [], []
    work = dict(partition_count=1 if partition == "dyadic" else ceil_fifth_root(n),
                prepared_panels=0, singleton_checks=0, used_width_fallback=False,
                geometry={"width_gauss_steps": 0, "width_direction_tests": 0}, kernel={},
                layer_total=0, baby_length=0, giant_bound=0)

    def done(divisor, reason, fallback=None):
        require(divisor is None or integer(divisor) and 1 < divisor < n and n % divisor == 0)
        return dict(schema_version=1, n=n, factor=divisor,
                    cofactor=None if divisor is None else n // divisor,
                    partition=partition, direction=direction, reason=reason,
                    panels=panels, fallback=fallback, work=work)

    if n % 2 == 0:
        return done(2 if n > 2 else None, "even")
    root = isqrt(n)
    if root * root == n:
        return done(root, "square")
    lattice = lattice_for_residue(n, 2, 1)
    for left, right in partition_intervals(n, partition):
        if left == right:
            work["singleton_checks"] += 1
            panels.append(dict(left=left, right=right, kind="singleton"))
            if n % left == 0:
                return done(left, "singleton")
        else:
            row, layer = prepare_panel(Panel(n, left, right, lattice), direction, work["geometry"])
            panels.append(row)
            layers.append(layer)
            work["prepared_panels"] += 1
    total = sum(row[3] for row in layers)
    size = isqrt(total - 1) + 1 if total else 0
    work["layer_total"], work["baby_length"] = total, size
    work["giant_bound"] = sum((row[3] + size - 1) // size for row in layers) if total else 0
    outcome = batch_layer_union(n, layers, step=4, alpha=2)
    work["kernel"] = outcome["work"]
    if outcome["status"] == "factor":
        return done(outcome["factor"], "global_" + (outcome["reason"] or "order_gcd"))
    if outcome["status"] == "no_prime_factor":
        return done(None, "complete_prime_exclusion")
    require(outcome["status"] == "unresolved", "unknown global kernel status")
    work["used_width_fallback"] = True
    fallback = width_factor(n, closure="width_52", selector="rank")
    return done(fallback["factor"], "width_fallback", fallback)


def verify_result(n, result):
    """Check a factor or a complete partition and shared prime-exclusion proof.

    Generator partitioning, width optimization and batch control flow are not
    invoked. The proof deliberately shares the exact polynomial primitives.
    """
    try:
        require(integer(n) and n >= 2 and type(result) is dict)
        require(integer(result["schema_version"]) and result["schema_version"] == 1)
        require(integer(result["n"]) and result["n"] == n)
        require(result["partition"] in PARTITIONS and result["direction"] in DIRECTIONS)
        divisor = result["factor"]
        if divisor is not None:
            return (integer(divisor) and 1 < divisor < n and n % divisor == 0
                    and integer(result["cofactor"]) and result["cofactor"] == n // divisor)
        require(result["cofactor"] is None and type(result["panels"]) is list)
        if result["reason"] == "width_fallback":
            fallback = result["fallback"]
            require(type(fallback) is dict and fallback.get("factor") is None
                    and fallback.get("closure") == "width_52")
            return verify_width_result(n, fallback)
        require(result["fallback"] is None)
        if n == 2:
            return result["reason"] == "even" and result["panels"] == []
        require(n % 2 == 1 and isqrt(n) ** 2 != n and result["reason"] == "complete_prime_exclusion")
        # Reconstruct the specified integer partition independently of the generator.
        splits = 1 if result["partition"] == "dyadic" else ceil_fifth_root(n)
        expected, start, limit = [], 2, isqrt(n)
        while start <= limit:
            length = min(start, limit - start + 1)
            number = min(splits, length)
            boundaries = [start + i * length // number for i in range(number + 1)]
            expected.extend(zip(boundaries[:-1], (value - 1 for value in boundaries[1:])))
            start *= 2
        require(len(expected) == len(result["panels"]))
        lattice = lattice_for_residue(n, 2, 1)
        layers = []
        for row, (left, right) in zip(result["panels"], expected):
            require(type(row) is dict and integer(row["left"]) and integer(row["right"]))
            require((row["left"], row["right"]) == (left, right))
            if left == right:
                require(set(row) == {"left", "right", "kind"} and row["kind"] == "singleton")
                require(n % left != 0)
                continue
            require(set(row) == {"left", "right", "kind", "normal", "lower", "upper"})
            require(row["kind"] == "prime_exclusion" and type(row["normal"]) is list)
            require(len(row["normal"]) == 2 and all(integer(value) for value in row["normal"]))
            a, b = row["normal"]
            require(tuple(row["normal"]) == primitive(row["normal"]))
            if result["direction"] == "coordinate":
                require((a, b) == (1, 0))
            require(integer(row["lower"]) and integer(row["upper"]))
            physical_a = 2 * a - b * lattice.slope
            constant = physical_a + b * lattice.ybase
            vertices = ((Fraction(left), Fraction(n, left)), (Fraction(right), Fraction(n, right)),
                        (Fraction(2 * left * right, left + right), Fraction(2 * n, left + right)))
            values = [(physical_a * x + b * y - constant) / 4 for x, y in vertices]
            low, high = min(values), max(values)
            lower, upper = -((-low.numerator) // low.denominator), high.numerator // high.denominator
            require((row["lower"], row["upper"]) == (lower, upper))
            layers.append((physical_a, b, 4 * lower + constant, max(0, upper - lower + 1)))
        return verify_layer_union_exclusion(n, layers, step=4, alpha=2)
    except (ArithmeticError, AttributeError, KeyError, TypeError, ValueError):
        return False
