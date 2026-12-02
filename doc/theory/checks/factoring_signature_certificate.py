#!/usr/bin/env python3
"""Exact finite-interval quadratic majorants of modular factor-sum survivors.

Research diagnostic only. No factoring advantage or MZT-price transfer is
asserted. Generation and verification never iterate over the target interval.
"""
from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt, prod

SCHEMA = 'factoring-signature-v1'


def _add(counts, key, amount=1):
    counts[key] = counts.get(key, 0) + amount


def _integer(value, name, minimum=None):
    if type(value) is not int or (minimum is not None and value < minimum):
        raise ValueError(f'{name}: expected integer')


def _validate(number, lower, upper, primes, degree, counts):
    _integer(number, 'number', 2)
    _integer(lower, 'lower')
    _integer(upper, 'upper')
    _integer(degree, 'degree')
    if lower > upper or degree not in (1, 2):
        raise ValueError('expected nonempty interval and degree one or two')
    if type(primes) not in (list, tuple) or not 1 <= len(primes) <= 8:
        raise ValueError('expected one to eight primes')
    primes = tuple(primes)
    for p in primes:
        _integer(p, 'prime', 3)
        if p > 97 or p % 2 == 0:
            raise ValueError('diagnostic supports odd primes at most 97')
        for divisor in range(3, isqrt(p) + 1, 2):
            _add(counts, 'validation_trial_divisions')
            if p % divisor == 0:
                raise ValueError('modulus is not prime')
        _add(counts, 'validation_number_remainders')
        if number % p == 0:
            raise ValueError('a selected prime divides number; use that factor directly')
    if tuple(sorted(set(primes))) != primes:
        raise ValueError('primes must be distinct and increasing')
    return primes


def _features(k, degree):
    return tuple(subset for size in range(1, min(k, degree) + 1)
                 for subset in combinations(range(k), size))


def _required_subsets(features):
    subsets = {()}
    subsets.update(features)
    subsets.update(tuple(sorted(set(a) | set(b))) for a in features for b in features)
    return tuple(sorted(subsets, key=lambda s: (len(s), s)))


def _generator_bad_sets(number, primes, counts):
    result = []
    for p in primes:
        bad = []
        for value in range(p):
            _add(counts, 'local_legendre_evaluations')
            if pow((value * value - 4 * number) % p, (p - 1) // 2, p) == p - 1:
                bad.append(value)
        result.append(tuple(bad))
    return tuple(result)


def _checker_bad_sets(number, primes, counts):
    # Independent local construction: enumerate x+N/x, without Legendre tests.
    result = []
    for p in primes:
        allowed = set()
        for x in range(1, p):
            _add(counts, 'local_unit_image_evaluations')
            _add(counts, 'modular_inverse_calls')
            allowed.add((x + number * pow(x, -1, p)) % p)
        result.append(tuple(s for s in range(p) if s not in allowed))
        _add(counts, 'local_complement_membership_tests', p)
    return tuple(result)


def _budget(subsets, bad, cap):
    _integer(cap, 'max_moment_terms', 1)
    terms = sum(prod(len(bad[i]) for i in subset) for subset in subsets if subset)
    if terms > cap:
        raise ValueError('moment residue-combination budget exceeded')
    return terms


def _generator_moments(lower, upper, primes, bad, subsets, counts):
    moments = {(): upper - lower + 1}
    for subset in subsets:
        if not subset:
            continue
        residues, modulus = [0], 1
        for index in subset:
            p = primes[index]
            inverse = pow(modulus, -1, p)
            _add(counts, 'modular_inverse_calls')
            merged = []
            for old in residues:
                for residue in bad[index]:
                    _add(counts, 'crt_merge_pairs')
                    merged.append(old + modulus * (((residue - old) * inverse) % p))
            residues, modulus = merged, modulus * p
        total = 0
        for residue in residues:
            total += (upper - residue) // modulus - (lower - 1 - residue) // modulus
            _add(counts, 'progression_floor_divisions', 2)
            _add(counts, 'moment_count_accumulations')
        moments[subset] = total
        _add(counts, 'moment_subsets')
    return moments


def _checker_moments(lower, upper, primes, bad, subsets, counts):
    moments = {(): upper - lower + 1}
    for subset in subsets:
        if not subset:
            continue
        modulus = prod(primes[i] for i in subset)
        weights = []
        for index in subset:
            quotient = modulus // primes[index]
            weights.append(quotient * pow(quotient, -1, primes[index]))
            _add(counts, 'modular_inverse_calls')
        total = 0
        for choice in product(*(bad[i] for i in subset)):
            residue = sum(a * b for a, b in zip(choice, weights)) % modulus
            _add(counts, 'crt_idempotent_products', len(subset))
            _add(counts, 'crt_idempotent_additions', len(subset))
            _add(counts, 'crt_combinations')
            first = lower + ((residue - lower) % modulus)
            _add(counts, 'progression_start_remainders')
            _add(counts, 'progression_interval_tests')
            if first <= upper:
                total += 1 + (upper - first) // modulus
                _add(counts, 'progression_floor_divisions')
                _add(counts, 'moment_count_accumulations')
        moments[subset] = total
        _add(counts, 'moment_subsets')
    return moments


def _matrix(features, moments, counts):
    matrix = [[Fraction(moments[tuple(sorted(set(a) | set(b)))]) for b in features]
              for a in features]
    vector = [Fraction(moments[a]) for a in features]
    _add(counts, 'moment_matrix_reads', len(features) ** 2 + len(features))
    return matrix, vector


def solve(matrix, vector, counts):
    """Exact deterministic RREF; singular Gram systems use zero free coordinates."""
    n = len(vector)
    rows = [list(row) + [value] for row, value in zip(matrix, vector)]
    pivot_columns, position = [], 0
    for column in range(n):
        pivot = None
        for row in range(position, n):
            _add(counts, 'rational_pivot_tests')
            if rows[row][column]:
                pivot = row
                break
        if pivot is None:
            continue
        rows[position], rows[pivot] = rows[pivot], rows[position]
        scale = rows[position][column]
        for j in range(column, n + 1):
            rows[position][j] /= scale
            _add(counts, 'rational_divisions')
        for row in range(n):
            if row == position or not rows[row][column]:
                continue
            scale = rows[row][column]
            for j in range(column, n + 1):
                rows[row][j] -= scale * rows[position][j]
                _add(counts, 'rational_multiplications')
                _add(counts, 'rational_subtractions')
        pivot_columns.append(column)
        position += 1
        if position == n:
            break
    if any(not any(row[:-1]) and row[-1] for row in rows):
        raise ValueError('inconsistent Gram system')
    weights = [Fraction(0) for _ in range(n)]
    for row, column in enumerate(pivot_columns):
        weights[column] = rows[row][-1]
    return weights, position


def _quadratic_bound(width, matrix, vector, weights, counts):
    value = Fraction(width)
    for i, weight in enumerate(weights):
        value -= 2 * weight * vector[i]
        _add(counts, 'bound_rational_multiplications', 2)
        _add(counts, 'bound_rational_additions')
        for j, other in enumerate(weights):
            value += weight * other * matrix[i][j]
            _add(counts, 'bound_rational_multiplications', 2)
            _add(counts, 'bound_rational_additions')
    if value < 0:
        raise ValueError('negative sum-of-squares bound')
    return value


def _pair(value):
    return [value.numerator, value.denominator]


def _fraction(value):
    if (type(value) is not list or len(value) != 2 or
            any(type(x) is not int for x in value) or value[1] <= 0 or
            gcd(value[0], value[1]) != 1):
        raise ValueError('expected reduced rational [numerator, positive denominator]')
    return Fraction(*value)


def generate(number, lower, upper, primes, degree=1, *, max_moment_terms=100000):
    counts = {}
    primes = _validate(number, lower, upper, primes, degree, counts)
    features = _features(len(primes), degree)
    subsets = _required_subsets(features)
    bad = _generator_bad_sets(number, primes, counts)
    terms = _budget(subsets, bad, max_moment_terms)
    moments = _generator_moments(lower, upper, primes, bad, subsets, counts)
    matrix, vector = _matrix(features, moments, counts)
    weights, rank = solve(matrix, vector, counts)
    bound = _quadratic_bound(upper - lower + 1, matrix, vector, weights, counts)
    certificate = dict(schema=SCHEMA, number=number, lower=lower, upper=upper,
                       primes=list(primes), degree=degree,
                       weights=[_pair(w) for w in weights], bound=_pair(bound),
                       excludes=bound < 1)
    probabilities = [Fraction(len(group), p) for group, p in zip(bad, primes)]
    ratios = [q / (1 - q) for q in probabilities]
    denominator = sum((prod(ratios[i] for i in subset)
                       for size in range(min(degree, len(primes)) + 1)
                       for subset in combinations(range(len(primes)), size)), Fraction(0))
    independent_bound = Fraction(upper - lower + 1) / denominator
    return dict(certificate=certificate, operations=dict(sorted(counts.items())),
                feature_count=len(features), gram_rank=rank,
                distinct_moments=len(moments), moment_residue_combinations=terms,
                independent_model_bound=_pair(independent_bound),
                observed_to_independent_ratio=_pair(bound / independent_bound),
                largest_weight_numerator_bits=max(abs(w.numerator).bit_length() for w in weights),
                largest_weight_denominator_bits=max(w.denominator.bit_length() for w in weights),
                certificate_rational_words=2 * (len(weights) + 1))


def verify(certificate, *, max_moment_terms=100000):
    keys = {'schema', 'number', 'lower', 'upper', 'primes', 'degree', 'weights', 'bound', 'excludes'}
    if type(certificate) is not dict or set(certificate) != keys or certificate['schema'] != SCHEMA:
        raise ValueError('invalid certificate schema')
    counts = {}
    primes = _validate(certificate['number'], certificate['lower'], certificate['upper'],
                       certificate['primes'], certificate['degree'], counts)
    if type(certificate['primes']) is not list or type(certificate['weights']) is not list:
        raise ValueError('expected JSON lists')
    features = _features(len(primes), certificate['degree'])
    if len(certificate['weights']) != len(features):
        raise ValueError('wrong number of weights')
    weights = [_fraction(value) for value in certificate['weights']]
    claimed = _fraction(certificate['bound'])
    if type(certificate['excludes']) is not bool:
        raise ValueError('excludes must be Boolean')
    subsets = _required_subsets(features)
    bad = _checker_bad_sets(certificate['number'], primes, counts)
    _budget(subsets, bad, max_moment_terms)
    moments = _checker_moments(certificate['lower'], certificate['upper'], primes, bad, subsets, counts)
    matrix, vector = _matrix(features, moments, counts)
    bound = _quadratic_bound(certificate['upper'] - certificate['lower'] + 1,
                              matrix, vector, weights, counts)
    if bound != claimed or certificate['excludes'] != (bound < 1):
        raise ValueError('incorrect claimed bound or decision')
    return dict(bound=_pair(bound), excludes=bound < 1,
                operations=dict(sorted(counts.items())), verified_moments=len(moments))
