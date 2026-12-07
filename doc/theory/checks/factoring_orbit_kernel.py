"""Carry-safe signed-orbit collision kernel, not a whole factoring algorithm.

The wrapper uses the Harvey--Hittmeir orientation a*q+b*p=C for pq=N.
Its negative result concerns proper PRIME divisors in the explicitly supplied
CRT sign set and C window. Pairwise-coprime composite odd moduli are allowed,
but then that sign set need not be the whole quadratic-root set.

Unequally splitting k sign choices gives lists of sizes d and H' * 2**k/d.
The best power-of-two d costs O(sqrt(2**k * H')) list entries when H'<=2**k,
and O(2**k+H') otherwise. Fast monic multipoint arithmetic adds logarithmic
factors. This is a known meet-in-the-middle construction, not a new factoring
exponent or a claim about Python multiplication's asymptotic complexity.
"""
from collections import Counter
from math import gcd

from factoring_layer_bsgs import line_factor, product_polynomial
from factoring_line_peeling import integer, require
from factoring_sparse_babies import _derivative, _evaluate_tree, _subproduct_tree


def _gcd(value, n, work):
    work['gcds'] += 1
    work['gcd_argument_bits'] += abs(value).bit_length() + n.bit_length()
    return gcd(value, n)


def _power(base, exponent, n, work):
    work['modular_power_calls'] += 1
    work['power_exponent_bits'] += abs(exponent).bit_length()
    return pow(base, exponent, n)


def _done(status, work, factor=None, reason=None):
    return dict(status=status, factor=factor, reason=reason, work=dict(work))


def _entries(entries, n):
    require(type(entries) in (list, tuple), 'explicit collision list required')
    for entry in entries:
        require(type(entry) in (list, tuple) and len(entry) == 2,
                'collision entry must be (residue, label)')
        require(integer(entry[0]) and 0 <= entry[0] < n, 'invalid collision residue')


def _collision_lists(n, left, right, recover, work):
    work['left_entries_checked'] += len(left)
    work['right_entries_checked'] += len(right)
    work['collision_residue_bits'] += sum(value.bit_length() for value, _ in left)
    work['collision_residue_bits'] += sum(value.bit_length() for value, _ in right)
    if not left or not right:
        return _done('no_collision', work)
    ordered = sorted(left, key=lambda entry: entry[0])
    work['left_entries_sorted'] += len(left)
    for index in range(1, len(ordered)):
        work['left_duplicate_comparisons'] += 1
        if ordered[index - 1][0] == ordered[index][0]:
            return _done('unresolved', work, reason='duplicate_left_residue')
    for value, _ in (*left, *right):
        divisor = _gcd(value, n, work)
        if divisor != 1:
            return (_done('factor', work, divisor, 'input_gcd') if divisor < n else
                    _done('unresolved', work, reason='nonunit_input'))
    points = [value for value, _ in left]
    tree = _subproduct_tree(points, n, work)
    values = _evaluate_tree(_derivative(tree[-1][0], n, work), tree, n, work)
    product = 1
    for value in values:
        product = product * value % n
        work['modular_multiplications'] += 1
    divisor = _gcd(product, n, work)
    if 1 < divisor < n:
        return _done('factor', work, divisor, 'separation_gcd')
    if divisor == n:
        work['separation_localizations'] += 1
        for point, value in zip(points, values):
            local = _gcd(value, n, work)
            if 1 < local < n:
                return _done('factor', work, local, 'separation_localized_gcd')
            if local == n:
                for other in points:
                    work['separation_difference_visits'] += 1
                    if other != point:
                        local = _gcd(point - other, n, work)
                        if 1 < local < n:
                            return _done('factor', work, local, 'separation_difference_gcd')
                raise RuntimeError('distinct left residues failed separation localization')
        raise RuntimeError('nonunit separation product had only unit factors')
    remaining = []
    for target, right_label in right:
        low, high = 0, len(ordered)
        while low < high:
            middle = (low + high) // 2
            work['left_lookup_comparisons'] += 1
            if ordered[middle][0] < target:
                low = middle + 1
            else:
                high = middle
        work['right_queries_visited'] += 1
        if low == len(ordered) or ordered[low][0] != target:
            remaining.append(target)
            continue
        work['exact_collisions'] += 1
        if recover is None:
            return _done('unresolved', work, reason='exact_collision_without_recovery')
        work['recovery_callbacks'] += 1
        divisor = recover(ordered[low][1], right_label)
        require(divisor is None or (integer(divisor) and 1 < divisor < n and n % divisor == 0),
                'recovery callback returned an invalid factor')
        if divisor is not None:
            return _done('factor', work, divisor, 'exact_recovery')
        work['discharged_exact_queries'] += 1
    work['retained_right_entries'] += len(remaining)
    polynomial = product_polynomial(remaining, n, work)
    values = _evaluate_tree(polynomial, tree, n, work)
    for point, value in zip(points, values):
        divisor = _gcd(value, n, work)
        if 1 < divisor < n:
            return _done('factor', work, divisor, 'polynomial_gcd')
        if divisor == n:
            work['collision_localizations'] += 1
            for target in remaining:
                work['collision_difference_visits'] += 1
                divisor = _gcd(point - target, n, work)
                if 1 < divisor < n:
                    return _done('factor', work, divisor, 'localized_gcd')
            raise RuntimeError('nonzero collision differences failed localization')
    return _done('no_collision', work)


def collision_lists(n, left, right, recover=None):
    """Factor, discharge all represented collisions, or explicitly remain unresolved.

    Lists contain (residue, label) pairs. A callback receives the matching left
    and right labels for a full-N equality. Returning None MUST certify that
    this exact labelled query contains no sought prime factor. Without that
    caller-supplied semantic obligation, exact equalities stay unresolved.
    Thus no_collision means no *undischarged* prime-modulus collision; it does
    not deny full-N equalities already discharged by the callback.

    Duplicate left residues remain unresolved. Derivative separation certifies
    that an exact query cannot also match another left point modulo a factor.
    Every auxiliary proper GCD is a valid positive result, independently of
    labels. Labels are opaque and are never sorted or hashed.
    """
    require(integer(n) and n >= 3, 'invalid collision modulus')
    require(recover is None or callable(recover), 'invalid recovery callback')
    _entries(left, n)
    _entries(right, n)
    return _collision_lists(n, left, right, recover, Counter())


def _signed_half(coefficients, positives, negatives, n, work, inverse=False):
    """Return (alpha**(signed sum), signed sum), in deterministic sign order."""
    entries = [(1, 0)]
    for coefficient, positive, negative in zip(coefficients, positives, negatives):
        if inverse:
            positive, negative = negative, positive
        following = []
        for value, raw_sum in entries:
            following.append((value * positive % n, raw_sum + coefficient))
            following.append((value * negative % n, raw_sum - coefficient))
        work['signed_half_nodes'] += len(following)
        work['modular_multiplications'] += len(following)
        work['raw_sum_additions'] += len(following)
        entries = following
    return entries


def batch_signed_orbit(n, moduli, r, a, b, low, high, alpha=2):
    """Find a factor or exclude represented proper PRIME divisors.

    Required p satisfy p==+/-r modulo each pairwise-coprime odd input modulus,
    with low<=a*(n/p)+b*p<=high. Require b*r*r==a*n (mod product(moduli)) and
    primitive (a,b). Composite input moduli deliberately represent only their
    two specified signs. The complete factoring algorithm must acquire and
    cover other residue sets, intervals and coefficients separately.

    Signed CRT sums are not reduced modulo m*m; their carries enlarge the t
    window. Every full-N equality is recovered on its own exact physical line
    or discharged as padding. Low-order collisions are never silently removed.
    Work counters are deterministic logical operation/size diagnostics, not a
    bit-cost proof or timings. The callback recovery uses exact square roots.
    """
    require(all(integer(value) for value in (n, r, a, b, low, high, alpha)),
            'noninteger signed-orbit input')
    require(n >= 3 and low <= high and 0 <= alpha < n and (a or b),
            'invalid signed-orbit domain')
    require(type(moduli) in (tuple, list) and bool(moduli), 'explicit nonempty moduli required')
    require(all(integer(q) and q >= 3 and q % 2 for q in moduli), 'moduli must be odd and >=3')
    work = Counter(input_moduli_checked=len(moduli), input_integer_bits=sum(
        abs(value).bit_length() for value in (n, r, a, b, low, high, alpha, *moduli)))
    require(_gcd(a, abs(b), work) == 1, 'coefficients must be primitive')
    m = 1
    for q in moduli:
        require(_gcd(m, q, work) == 1, 'moduli must be pairwise coprime')
        m *= q
        work['crt_modulus_products'] += 1
    require(_gcd(n, m, work) == 1 and _gcd(r, m, work) == 1,
            'N and r must be coprime to the CRT modulus')
    require((b * r * r - a * n) % m == 0, 'stationarity congruence fails')
    work['stationarity_checks'] += 1
    square = m * m
    metadata = dict(n=n, m=m, moduli=list(moduli), r=r, a=a, b=b,
                    low=low, high=high, alpha=alpha, sign_count=1 << len(moduli))
    def finish(result):
        result.update(metadata)
        if result['status'] == 'no_collision':
            result['status'] = 'no_prime_factor'
        return result
    divisor = _gcd(alpha, n, work)
    if divisor != 1:
        return finish(_done('factor', work, divisor, 'base_gcd') if divisor < n else
                      _done('unresolved', work, reason='base'))
    coefficients = []
    for q in moduli:
        q_square = q * q
        local = (a * n * pow(r, -1, q_square) + b * r) % q_square
        partial = square // q_square
        raw = local * partial * pow(partial, -1, q_square) % square
        if 2 * raw > square:
            raw -= square
        coefficients.append(raw)
        work['crt_inversions'] += 2
        work['crt_coefficients'] += 1
        work['crt_inverse_modulus_bits'] += 2 * q_square.bit_length()
        work['crt_coefficient_bits'] += abs(raw).bit_length()
    radius = sum(abs(value) for value in coefficients)
    t_low = -((radius - low) // square)
    t_high = (high + radius) // square
    length = max(0, t_high - t_low + 1)
    h = 1 << len(moduli)
    metadata.update(crt_coefficients=coefficients, raw_radius=radius,
                    t_low=t_low, t_high=t_high, carry_window=length)
    if not length:
        metadata.update(left_count=0, right_count=0, split_bits=0, planned_list_entries=0)
        return finish(_done('no_collision', work))
    best = None
    for split in range(len(moduli) + 1):
        left_count = 1 << split
        score = left_count + length * (h // left_count)
        work['split_candidates'] += 1
        if best is None or score < best[0]:
            best = score, split
    score, split = best
    left_count = 1 << split
    right_count = length * (h // left_count)
    metadata.update(left_count=left_count, right_count=right_count, split_bits=split,
                    planned_list_entries=score)
    positives = [_power(alpha, coefficient, n, work) for coefficient in coefficients]
    negatives = [_power(alpha, -coefficient, n, work) for coefficient in coefficients]
    left = _signed_half(coefficients[:split], positives[:split], negatives[:split], n, work)
    right_halves = _signed_half(coefficients[split:], positives[split:], negatives[split:],
                                n, work, inverse=True)
    advance = _power(alpha, -square, n, work)
    initial = _power(alpha, a * n + b - square * t_low, n, work)
    right = []
    for value, raw_sum in right_halves:
        target = initial * value % n
        work['modular_multiplications'] += 1
        for index in range(length):
            right.append((target, (raw_sum, t_low + index)))
            if index + 1 < length:
                target = target * advance % n
                work['modular_multiplications'] += 1
    work['left_values_generated'] += len(left)
    work['right_values_generated'] += len(right)
    work['raw_window_positions'] += length
    def recover(left_sum, right_label):
        right_sum, t = right_label
        physical = left_sum + right_sum + square * t
        work['physical_lines_reconstructed'] += 1
        if not low <= physical <= high:
            work['padding_collisions'] += 1
            return None
        work['line_recoveries'] += 1
        work['recovery_coefficient_bits'] += sum(abs(value).bit_length()
                                                for value in (n, b, a, physical))
        return line_factor(n, b, a, physical)
    return finish(_collision_lists(n, left, right, recover, work))
