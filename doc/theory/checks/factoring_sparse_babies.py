"""Shared explicit baby exponents and independently checked represented rows.

A row (A,B,C0,K,t,shift) represents physical indices
    k = block*t + e - shift, 0 <= k < K, e in E, e < t.
Blocks start at zero. The caller must separately prove that these indices cover
its required mask. This kernel is not a complete factoring wrapper.

Pairwise separation modulo every prime divisor is certified by a monic
subproduct tree and derivative evaluation. Generic multipoint evaluation uses
Newton inversion with constant term one, valid over composite modulus rings.
Python packed multiplication carries the existing implementation limitations.
"""
from bisect import bisect_left
from collections import Counter
from math import gcd

from factoring_layer_bsgs import polynomial_multiply, product_polynomial
from factoring_line_peeling import integer, require
from factoring_symbolic import intersect_line


def _trim(coefficients):
    result = list(coefficients)
    while len(result) > 1 and result[-1] == 0:
        result.pop()
    return result or [0]


def _polynomial(coefficients, n):
    require(type(coefficients) in (tuple, list) and bool(coefficients), "empty polynomial")
    require(all(integer(c) and 0 <= c < n for c in coefficients), "invalid coefficient")


def _series_inverse(coefficients, length, n, work):
    require(coefficients[0] == 1 and length >= 1)
    result = [1]
    work['series_inverse_calls'] += 1
    while len(result) < length:
        precision = min(length, 2 * len(result))
        product = polynomial_multiply(coefficients[:precision], result, n, work)[:precision]
        correction = [((2 if i == 0 else 0) - (product[i] if i < len(product) else 0)) % n
                      for i in range(precision)]
        result = polynomial_multiply(result, correction, n, work)[:precision]
        work['series_inverse_steps'] += 1
        work['ring_coefficient_operations'] += precision
    return result


def monic_remainder(coefficients, divisor, n, work=None):
    """Polynomial remainder over Z/N; no division by a nonunit is used."""
    require(integer(n) and n >= 3)
    _polynomial(coefficients, n)
    _polynomial(divisor, n)
    require(divisor[-1] == 1, "divisor must be monic and unpadded")
    work = Counter() if work is None else work
    work['remainder_calls'] += 1
    work['validated_polynomial_coefficients'] += len(coefficients) + len(divisor)
    first = _trim(coefficients)
    degree = len(divisor) - 1
    if degree == 0:
        return [0]
    if len(first) < len(divisor):
        return first
    length = len(first) - len(divisor) + 1
    inverse = _series_inverse(list(reversed(divisor)), length, n, work)
    quotient_reversed = polynomial_multiply(list(reversed(first))[:length], inverse, n, work)[:length]
    quotient = list(reversed(quotient_reversed))
    product = polynomial_multiply(divisor, quotient, n, work)
    result = [(first[i] - (product[i] if i < len(product) else 0)) % n for i in range(degree)]
    work['ring_coefficient_operations'] += degree
    return _trim(result)


def _subproduct_tree(points, n, work):
    work['subproduct_trees'] += 1
    work['subproduct_leaves'] += len(points)
    work['ring_coefficient_operations'] += len(points)
    if not points:
        return []
    levels = [[[-point % n, 1] for point in points]]
    while len(levels[-1]) > 1:
        previous = levels[-1]
        levels.append([polynomial_multiply(previous[i], previous[i + 1], n, work)
                       if i + 1 < len(previous) else previous[i]
                       for i in range(0, len(previous), 2)])
    return levels


def _evaluate_tree(coefficients, tree, n, work):
    work['multipoint_evaluations'] += 1
    if not tree:
        return []
    residues = [monic_remainder(coefficients, tree[-1][0], n, work)]
    for level in reversed(tree[:-1]):
        residues = [monic_remainder(residues[index // 2], divisor, n, work)
                    for index, divisor in enumerate(level)]
    work['evaluated_points'] += len(residues)
    return [residue[0] for residue in residues]


def multipoint_evaluate(coefficients, points, n, work=None):
    """Literal point list, including duplicates; arithmetic needs no separation."""
    require(integer(n) and n >= 3)
    _polynomial(coefficients, n)
    require(type(points) in (list, tuple) and all(integer(p) and 0 <= p < n for p in points))
    work = Counter() if work is None else work
    work['validated_polynomial_coefficients'] += len(coefficients)
    work['validated_evaluation_points'] += len(points)
    return _evaluate_tree(coefficients, _subproduct_tree(points, n, work), n, work)


def _validate(n, rows, exponents, alpha):
    require(integer(n) and n >= 3 and integer(alpha) and 0 <= alpha < n, "invalid modulus/base")
    require(type(rows) in (list, tuple) and type(exponents) in (list, tuple), "explicit inputs required")
    for row in rows:
        require(type(row) in (list, tuple) and len(row) == 6 and all(integer(v) for v in row),
                "invalid row")
        a, b, unused_c0, count, block, shift = row
        require((a or b) and count >= 0 and block > 0 and 0 <= shift <= 2, "invalid row domain")
    require(all(integer(e) and e >= 0 for e in exponents), "invalid baby exponent")
    ordered = sorted(exponents)
    require(all(ordered[i-1] != ordered[i] for i in range(1, len(ordered))),
            "duplicate integer baby exponent")
    bound = max((row[4] for row in rows), default=0)
    require(all(e < bound for e in exponents), "baby exponent outside every row family")


def _power(base, exponent, n, work):
    work['modular_power_calls'] += 1
    work['power_exponent_bits'] += abs(exponent).bit_length()
    return pow(base, exponent, n)


def _gcd(value, n, work):
    work['gcds'] += 1
    return gcd(value, n)


def _derivative(coefficients, n, work):
    work['ring_coefficient_operations'] += max(0, len(coefficients) - 1)
    return [i * coefficients[i] % n for i in range(1, len(coefficients))] or [0]


def _recover(n, a, b, c, work):
    work['line_recoveries'] += 1
    # Generator uses direct quadratic/linear recovery; checker uses intersect_line.
    from factoring_layer_bsgs import line_factor
    return line_factor(n, a, b, c)


def batch_sparse_rows(n, rows, exponents, alpha=2):
    """Find a factor, exclude represented prime-divisor rows, or return unresolved."""
    _validate(n, rows, exponents, alpha)
    work = Counter(input_rows_checked=len(rows), input_exponents_checked=len(exponents),
                   row_groups=len(rows), row_index_total=sum(row[3] for row in rows),
                   baby_exponent_count=len(exponents),
                   giant_bound=sum((row[3] + row[5] + row[4] - 1) // row[4]
                                   for row in rows if row[3]))
    def done(status, divisor=None, reason=None):
        return dict(status=status, factor=divisor, reason=reason, work=dict(work))
    if not exponents or not any(row[3] for row in rows):
        return done('no_prime_factor')
    divisor = _gcd(alpha, n, work)
    if divisor != 1:
        return done('factor', divisor, 'base_gcd') if divisor < n else done('unresolved', reason='base')
    beta = _power(alpha, 4, n, work)
    powers = [(_power(beta, exponent, n, work), exponent) for exponent in sorted(exponents)]
    lookup = sorted(powers)
    work['exponents_sorted'] += len(exponents)
    work['baby_lookup_entries_sorted'] += len(powers)
    work['baby_values_prepared'] += len(powers)
    for index in range(1, len(lookup)):
        work['baby_duplicate_comparisons'] += 1
        if lookup[index - 1][0] == lookup[index][0]:
            return done('unresolved', reason='duplicate_baby_residue')
    babies = [value for value, unused_e in powers]
    tree = _subproduct_tree(babies, n, work)
    derivative = _derivative(tree[-1][0], n, work)
    separated = _evaluate_tree(derivative, tree, n, work)
    product = 1
    for value in separated:
        product = product * value % n
        work['modular_multiplications'] += 1
    divisor = _gcd(product, n, work)
    if 1 < divisor < n:
        return done('factor', divisor, 'separation_gcd')
    if divisor == n:
        work['separation_localizations'] += 1
        for point, value in zip(babies, separated):
            local = _gcd(value, n, work)
            if 1 < local < n:
                return done('factor', local, 'separation_localized_gcd')
            if local == n:
                for other in babies:
                    if other != point:
                        local = _gcd(point - other, n, work)
                        if 1 < local < n:
                            return done('factor', local, 'separation_difference_gcd')
                raise RuntimeError('distinct baby residues failed to localize nonunit separation')
        raise RuntimeError('nonunit derivative product had only unit factors')
    remaining = []
    for a, b, c0, count, block, shift in rows:
        if not count:
            continue
        target = _power(alpha, a + b * n - c0 + 4 * shift, n, work)
        advance = _power(beta, -block, n, work)
        for offset in range(0, count + shift, block):
            work['giant_steps'] += 1
            low, high = 0, len(lookup)
            while low < high:
                middle = (low + high) // 2
                work['baby_lookup_comparisons'] += 1
                if lookup[middle][0] < target:
                    low = middle + 1
                else:
                    high = middle
            index = low
            if index == len(lookup) or lookup[index][0] != target:
                remaining.append(target)
            else:
                work['exact_collisions'] += 1
                exponent = lookup[index][1]
                physical = offset + exponent - shift
                if exponent >= block:
                    work['wrong_family_collisions'] += 1
                elif not 0 <= physical < count:
                    work['padding_collisions'] += 1
                else:
                    divisor = _recover(n, a, b, c0 + 4 * physical, work)
                    if divisor is not None:
                        return done('factor', divisor, 'exact_line')
            target = target * advance % n
            work['modular_multiplications'] += 1
    work['retained_giants'] = len(remaining)
    polynomial = product_polynomial(remaining, n, work)
    values = _evaluate_tree(polynomial, tree, n, work)
    for baby, value in zip(babies, values):
        divisor = _gcd(value, n, work)
        if 1 < divisor < n:
            return done('factor', divisor, 'polynomial_gcd')
        if divisor == n:
            work['collision_localizations'] += 1
            for giant in remaining:
                divisor = _gcd(baby - giant, n, work)
                if 1 < divisor < n:
                    return done('factor', divisor, 'localized_gcd')
            raise RuntimeError('nonzero sparse differences failed to localize a zero product')
    return done('no_prime_factor')


def verify_sparse_exclusion(n, rows, exponents, alpha=2):
    """Separate checking flow for precisely the represented rows, not full masks."""
    try:
        _validate(n, rows, exponents, alpha)
        if not exponents or not any(row[3] for row in rows):
            return True
        if gcd(alpha, n) != 1:
            return False
        beta = pow(alpha, 4, n)
        ordered_exponents = sorted(exponents)
        babies = [pow(beta, exponent, n) for exponent in ordered_exponents]
        indexed = sorted(zip(babies, ordered_exponents))
        if any(indexed[i-1][0] == indexed[i][0] for i in range(1, len(indexed))):
            return False
        work = Counter()
        tree = _subproduct_tree(babies, n, work)
        root = tree[-1][0]
        derivative = [degree * coefficient % n for degree, coefficient in enumerate(root)][1:] or [0]
        if any(gcd(value, n) != 1 for value in _evaluate_tree(derivative, tree, n, work)):
            return False
        remaining = []
        for a, b, c0, count, block, shift in rows:
            if not count:
                continue
            for number in range(1 + (count - 1 + shift) // block):
                target = pow(alpha, a + b * n - c0 + 4 * shift - 4 * number * block, n)
                location = bisect_left(indexed, (target, -1))
                if location == len(indexed) or indexed[location][0] != target:
                    remaining.append(target)
                    continue
                exponent = indexed[location][1]
                physical = number * block + exponent - shift
                if exponent < block and 0 <= physical < count:
                    roots = intersect_line(n, (a, b, c0 + 4 * physical))
                    if any(1 < factor < n and n % factor == 0 for factor in roots):
                        return False
        polynomial = product_polynomial(remaining, n, work)
        return all(gcd(value, n) == 1 for value in _evaluate_tree(polynomial, tree, n, work))
    except (ArithmeticError, AttributeError, KeyError, IndexError, TypeError, ValueError, RecursionError):
        return False
