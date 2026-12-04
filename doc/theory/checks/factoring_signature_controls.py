#!/usr/bin/env python3
"""Frozen split diagnostic for exact signature certificates; normal/-O identical.

PROTOCOL below is fixed before the first cohort run. Evaluation integers are
not used to choose feature degree, prime sets, anchors, widths, or thresholds.
This is a small internal prospective split, not external preregistration or a
representative factoring benchmark. Operation categories are not unit-cost
wall-clock comparisons. No randomness or timing enters the persisted record.
"""
import argparse
from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
import json
from math import isqrt, prod
from datetime import datetime, timezone
import platform
from statistics import median
from time import perf_counter_ns
from pathlib import Path

from factoring_crt_baselines import build_system, factor_sum_interval, interval_sieve, crt_combinations, mitm_interval
from factoring_signature_certificate import (
    generate, verify, solve, _features, _required_subsets, _generator_bad_sets,
    _checker_bad_sets, _generator_moments, _checker_moments,
)

PROTOCOL = {
    'version': 1,
    'frozen_before_first_cohort_run': True,
    'development_numbers': [323, 437, 1009, 1517],
    'evaluation_numbers': [667, 899, 1013, 1763],
    'prime_sets': [[3, 5, 7], [3, 5, 7, 11, 13]],
    'degrees': [1, 2],
    'factor_interval_widths': [2, 5],
    'anchors': ['quarter', 'half', 'top'],
    'max_moment_terms': 100000,
    'success_rule': 'exact independently recomputed squared-sum bound strictly below one',
    'cost_rule': 'retain generation and verification categories plus all direct baseline categories; no mixed-operation speedup claim',
    'stopping_rule': 'do not expand degree or tune prime sets if this fixed probe has no clear generation-plus-checking advantage',
    'scope': 'necessary modular factor-sum conditions; no parity or discriminant-square test in any matched method',
}


def require(value, message):
    if not value:
        raise RuntimeError(message)


def pair(value):
    return [value.numerator, value.denominator]


def rejected(call):
    try:
        call()
    except ValueError:
        return
    raise RuntimeError('invalid input or certificate accepted')


def add_counts(*dictionaries):
    result = {}
    for dictionary in dictionaries:
        for key, value in dictionary.items():
            result[key] = result.get(key, 0) + value
    return dict(sorted(result.items()))


def literal(number, lower, upper, primes, degree, weights=None):
    # Independent arithmetic oracle: explicitly construct square sets and test
    # every interval value; neither modular inversion nor Euler's criterion.
    squares = [{x * x % p for x in range(p)} for p in primes]
    features = tuple(s for size in range(1, min(degree, len(primes)) + 1)
                     for s in combinations(range(len(primes)), size))
    subsets = _required_subsets(features)
    moments = {subset: 0 for subset in subsets}
    signatures, survivors, weight_counts = set(), [], {}
    squared_sum = Fraction(0)
    for s in range(lower, upper + 1):
        signature = tuple(int((s * s - 4 * number) % p not in square)
                          for p, square in zip(primes, squares))
        signatures.add(signature)
        weight_counts[sum(signature)] = weight_counts.get(sum(signature), 0) + 1
        if not any(signature):
            survivors.append(s)
        for subset in subsets:
            moments[subset] += prod(signature[i] for i in subset)
        if weights is not None:
            value = 1 - sum(w * prod(signature[i] for i in feature)
                            for w, feature in zip(weights, features))
            squared_sum += value * value
    minimum_obstruction = None
    if not survivors:
        minimum_obstruction = next(size for size in range(1, len(primes) + 1)
            if any(all(any(bits[i] for i in subset) for bits in signatures)
                   for subset in combinations(range(len(primes)), size)))
    return dict(minimum_obstruction_moduli=minimum_obstruction,
                moments=moments, survivors=tuple(survivors), squared_sum=squared_sum,
                distinct_signatures=len(signatures),
                occupied_weight_layers=sorted(weight_counts),
                signature_weight_counts=[[k, weight_counts[k]] for k in sorted(weight_counts)])


def independent_controls():
    moments_checked = points = certificates = exclusions = 0
    for number in (17, 19, 23, 29, 31, 37):
        for primes in ((3, 5), (3, 5, 7)):
            for lower, width in ((-11, 1), (-4, 7), (0, 15), (18, 31)):
                upper = lower + width - 1
                for degree in (1, 2):
                    generated = generate(number, lower, upper, primes, degree)
                    certificate = generated['certificate']
                    checked = verify(certificate)
                    weights = [Fraction(*w) for w in certificate['weights']]
                    oracle = literal(number, lower, upper, primes, degree, weights)
                    features = _features(len(primes), degree)
                    subsets = _required_subsets(features)
                    gbad = _generator_bad_sets(number, primes, {})
                    cbad = _checker_bad_sets(number, primes, {})
                    require(gbad == cbad, 'independent local images disagree')
                    gm = _generator_moments(lower, upper, primes, gbad, subsets, {})
                    cm = _checker_moments(lower, upper, primes, cbad, subsets, {})
                    require(gm == cm == oracle['moments'], 'moment count mismatch')
                    require(pair(oracle['squared_sum']) == checked['bound'], 'literal squared sum mismatch')
                    require(oracle['squared_sum'] >= len(oracle['survivors']), 'majorant failed')
                    require(not checked['excludes'] or not oracle['survivors'], 'false exclusion')
                    # Stationarity on the independently enumerated Gram matrix
                    # proves the generated weights minimize this quadratic form.
                    for feature in features:
                        lhs = sum(weights[j] * oracle['moments'][tuple(sorted(set(feature) | set(other)))]
                                  for j, other in enumerate(features))
                        require(lhs == oracle['moments'][feature], 'nonoptimal generated weights')
                    moments_checked += len(subsets)
                    points += width
                    certificates += 1
                    exclusions += checked['excludes']
    # Full periods test arbitrary origins and enormous endpoints without an
    # interval loop: each local signature combination repeats exactly.
    large = generate(323, 10 ** 80, 10 ** 80 + 15015 * 10 ** 20 - 1,
                     (3, 5, 7, 11, 13), 2)
    verify(large['certificate'])
    require(large['certificate']['bound'] == large['independent_model_bound'],
            'full-period independent model mismatch')
    return dict(certificates=certificates, exclusions=exclusions,
                literal_interval_points=points, independently_checked_moments=moments_checked,
                huge_interval_width=15015 * 10 ** 20,
                huge_interval_origin_digits=81,
                huge_interval_certificate_excludes=large['certificate']['excludes'])


def independence_and_shell_controls():
    checks = 0
    for probabilities in ((Fraction(1, 2),) * 5,
                          (Fraction(1, 3), Fraction(2, 5), Fraction(3, 7), Fraction(1, 4))):
        k = len(probabilities)
        for degree in (1, 2):
            features = _features(k, degree)
            moment = lambda subset: prod(probabilities[i] for i in subset)
            matrix = [[moment(set(a) | set(b)) for b in features] for a in features]
            vector = [moment(a) for a in features]
            weights, _ = solve(matrix, vector, {})
            observed = 1 - sum(a * b for a, b in zip(weights, vector))
            denominator = sum((prod(probabilities[i] / (1 - probabilities[i]) for i in subset)
                               for size in range(degree + 1)
                               for subset in combinations(range(k), size)), Fraction(0))
            require(observed == 1 / denominator, 'independence barrier mismatch')
            checks += 1
    # Synthetic few-weight signature shells demonstrate the proposed structure;
    # they are not arithmetic factoring instances or benchmark successes.
    shells = []
    for layers in ((2,), (1, 3)):
        signatures = [bits for bits in product((0, 1), repeat=5) if sum(bits) in layers]
        for bits in signatures:
            value = prod(1 - Fraction(sum(bits), w) for w in layers)
            require(value == 0, 'few-weight separating polynomial failed')
        require(prod(1 - Fraction(0, w) for w in layers) == 1, 'zero signature normalization failed')
        shells.append(dict(dimension=5, layers=list(layers), signatures=len(signatures),
                           separating_degree=len(layers), exact_bound=0))
    return dict(independent_probability_models_checked=checks, synthetic_shell_controls=shells)


def corruption_controls():
    certificate = generate(323, 35, 40, (3, 5, 7), 2)['certificate']
    changes = []
    for key, value in [('schema', 'wrong'), ('number', True), ('lower', 41),
                       ('primes', [3, 3, 7]), ('primes', [3, 5, 9]), ('degree', True),
                       ('degree', 3), ('weights', certificate['weights'][:-1]),
                       ('bound', [True, 1]), ('bound', [2, 2]), ('excludes', 1),
                       ('excludes', not certificate['excludes'])]:
        mutation = deepcopy(certificate)
        mutation[key] = value
        changes.append(mutation)
    for value in ([1, 0], [1, -2], [1.0, 1]):
        mutation = deepcopy(certificate)
        mutation['weights'][0] = value
        changes.append(mutation)
    mutation = deepcopy(certificate)
    mutation['bound'][0] += mutation['bound'][1]
    changes.append(mutation)
    mutation = deepcopy(certificate)
    mutation['unexpected'] = 0
    changes.append(mutation)
    for mutation in changes:
        rejected(lambda m=mutation: verify(m))
    calls = [lambda: generate(323, 1, 0, (3, 5)),
             lambda: generate(323, 0, 10, (3, 5), degree=3),
             lambda: generate(323, 0, 10, (17,)),
             lambda: generate(323, 0, 10, (101,)),
             lambda: generate(323, 0, 10, (3, 5, 7), 2, max_moment_terms=1),
             lambda: verify(certificate, max_moment_terms=True)]
    for call in calls:
        rejected(call)
    # Verification intentionally accepts sound nonoptimal weights.
    weak = deepcopy(certificate)
    weak['weights'] = [[0, 1] for _ in weak['weights']]
    weak['bound'] = [weak['upper'] - weak['lower'] + 1, 1]
    weak['excludes'] = False
    verify(weak)
    return dict(corrupt_certificates_rejected=len(changes), malformed_calls_rejected=len(calls),
                sound_nonoptimal_certificate_accepted=True)


def pairwise_crt_filter(system, lower, upper):
    # A direct arithmetic comparator, using the already built local supports.
    # Stop each subset at its first survivor, and stop the filter at its first
    # empty subset. No certificate or rational linear algebra is involved.
    counts = dict(subsets=0, modular_inverses=0, crt_products=0,
                  crt_additions=0, progression_tests=0)
    k = len(system.moduli)
    for size in (1, 2):
        for subset in combinations(range(k), size):
            counts['subsets'] += 1
            modulus = prod(system.moduli[i] for i in subset)
            weights = []
            for i in subset:
                part = modulus // system.moduli[i]
                weights.append(part * pow(part, -1, system.moduli[i]))
                counts['modular_inverses'] += 1
            survived = False
            for choice in product(*(system.residues[i] for i in subset)):
                residue = sum(a * b for a, b in zip(choice, weights)) % modulus
                counts['crt_products'] += size
                counts['crt_additions'] += size
                counts['progression_tests'] += 1
                if lower + (residue - lower) % modulus <= upper:
                    survived = True
                    break
            if not survived:
                return dict(empty=True, first_failed_subset=[system.moduli[i] for i in subset], operations=counts)
    return dict(empty=False, first_failed_subset=None, operations=counts)


def cohort(split, numbers):
    rows = []
    for number in numbers:
        root = isqrt(number)
        seen = set()
        for width in PROTOCOL['factor_interval_widths']:
            for anchor in PROTOCOL['anchors']:
                lo = max(2, root // 4 if anchor == 'quarter' else
                         root // 2 if anchor == 'half' else root - width + 1)
                hi = min(root, lo + width - 1)
                if (lo, hi) in seen:
                    continue
                seen.add((lo, hi))
                lower, upper = factor_sum_interval(number, lo, hi)
                for primes in PROTOCOL['prime_sets']:
                    if lower > upper:
                        rows.append(dict(split=split, number=number, factor_interval=[lo, hi],
                                         sum_interval=[lower, upper], primes=primes,
                                         trivial_empty_integer_sum_interval=True,
                                         all_individual_moduli_survive=False, modular_empty=True,
                                         true_factor_witnesses=[], attempts=[]))
                        continue
                    system = build_system(number, primes)
                    direct = interval_sieve(system, lower, upper, first_only=True)
                    crt = crt_combinations(system, lower, upper, first_only=True)
                    mitm = mitm_interval(system, lower, upper, first_only=True)
                    paired = pairwise_crt_filter(system, lower, upper)
                    require(direct['complete'] and crt['complete'] and mitm['complete'], 'baseline incomplete')
                    require(direct['empty'] == crt['empty'] == mitm['empty'], 'baseline disagreement')
                    local = all(any(lower + (residue - lower) % p <= upper for residue in residues)
                                for p, residues in zip(primes, system.residues))
                    true_factors = [x for x in range(lo, hi + 1) if number % x == 0]
                    attempts = []
                    previous_bound = None
                    for degree in PROTOCOL['degrees']:
                        generated = generate(number, lower, upper, primes, degree,
                                             max_moment_terms=PROTOCOL['max_moment_terms'])
                        checked = verify(generated['certificate'])
                        weights = [Fraction(*w) for w in generated['certificate']['weights']]
                        oracle = literal(number, lower, upper, primes, degree, weights)
                        bound = Fraction(*checked['bound'])
                        require(pair(oracle['squared_sum']) == checked['bound'], 'cohort oracle mismatch')
                        require(paired['empty'] == (oracle['minimum_obstruction_moduli'] is not None and oracle['minimum_obstruction_moduli'] <= 2), 'pairwise comparator mismatch')
                        require(not checked['excludes'] or direct['empty'], 'cohort false exclusion')
                        require(not true_factors or not checked['excludes'], 'true factor excluded')
                        require(previous_bound is None or bound <= previous_bound, 'nested degree weakened optimum')
                        previous_bound = bound
                        generated['verification'] = checked
                        generated['generation_plus_checking_operations'] = add_counts(generated['operations'], checked['operations'])
                        generated['zero_bound'] = bound == 0
                        generated['literal_oracle'] = {k: oracle[k] for k in
                            ('distinct_signatures', 'occupied_weight_layers', 'signature_weight_counts', 'minimum_obstruction_moduli')}
                        attempts.append(generated)
                    rows.append(dict(split=split, number=number, factor_interval=[lo, hi],
                                     sum_interval=[lower, upper], primes=primes,
                                     all_individual_moduli_survive=local, modular_empty=direct['empty'],
                                     true_factor_witnesses=true_factors,
                                     baseline_construction=system.counts(),
                                     interval_sieve=direct, crt_enumeration=crt, crt_mitm=mitm,
                                     pairwise_crt_filter=paired,
                                     attempts=attempts))
    return rows


def summarize(rows):
    answer = dict(queries=len(rows), attempts=sum(len(row['attempts']) for row in rows),
                  modular_empty_queries=sum(row['modular_empty'] for row in rows),
                  empty_queries_surviving_individual_moduli=sum(row['modular_empty'] and row['all_individual_moduli_survive'] for row in rows),
                  queries_with_true_factors=sum(bool(row['true_factor_witnesses']) for row in rows),
                  empty_queries_surviving_all_pairwise_tests=sum(row['modular_empty'] and bool(row['attempts']) and not row['pairwise_crt_filter']['empty'] for row in rows),
                  false_exclusions=0,
                  trivial_empty_integer_sum_intervals=sum(row.get('trivial_empty_integer_sum_interval', False) for row in rows), degrees={})
    for degree in PROTOCOL['degrees']:
        selected = [(row, next(a for a in row['attempts'] if a['certificate']['degree'] == degree)) for row in rows if row['attempts']]
        successes = [(row, a) for row, a in selected if a['certificate']['excludes']]
        rational_keys = ('rational_divisions', 'rational_multiplications', 'rational_subtractions',
                         'bound_rational_multiplications', 'bound_rational_additions')
        answer['degrees'][str(degree)] = dict(
            exclusions=len(successes),
            exclusions_surviving_individual_moduli=sum(row['all_individual_moduli_survive'] for row, _ in successes),
            exact_zero_bounds=sum(a['zero_bound'] for _, a in selected),
            exclusions_surviving_all_pairwise_tests=sum(not row['pairwise_crt_filter']['empty'] for row, _ in successes),
            successful_attempts_with_rational_operations_alone_below_sieve_membership_tests=sum(
                sum(a['generation_plus_checking_operations'].get(k, 0) for k in rational_keys)
                < row['interval_sieve']['operations']['modular_membership_tests'] for row, a in successes),
            total_generation_plus_checking_operations=add_counts(*(a['generation_plus_checking_operations'] for _, a in selected)))
    return answer


def run():
    require(not set(PROTOCOL['development_numbers']) & set(PROTOCOL['evaluation_numbers']), 'split leakage')
    protocol_digest = sha256(json.dumps(PROTOCOL, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    controls = dict(independent=independent_controls(),
                    algebra=independence_and_shell_controls(), corruption=corruption_controls())
    development = cohort('development', PROTOCOL['development_numbers'])
    evaluation = cohort('evaluation', PROTOCOL['evaluation_numbers'])
    return dict(protocol=PROTOCOL, protocol_sha256=protocol_digest, controls=controls,
                summaries=dict(development=summarize(development), evaluation=summarize(evaluation)),
                rows=development + evaluation,
                interpretation='Exact low-degree arithmetic majorants. No novelty, speedup, MZT price-checker transfer, or general factoring bound established. Distinct operation categories must not be treated as equivalent wall-clock costs.')


def local_timings(result):
    rows = [row for row in result['rows'] if row['split'] == 'evaluation' and row['attempts']]
    methods = ['certificate_degree1_generate_and_verify', 'certificate_degree2_generate_and_verify',
               'direct_interval_sieve', 'direct_crt_enumeration', 'direct_crt_mitm', 'direct_pairwise_crt']
    records = {name: [] for name in methods}
    for repetition in range(3):
        order = methods[repetition:] + methods[:repetition]
        for name in order:
            start = perf_counter_ns()
            exclusions = 0
            for row in rows:
                number, primes = row['number'], row['primes']
                lower, upper = row['sum_interval']
                if name.startswith('certificate'):
                    degree = 1 if 'degree1' in name else 2
                    generated = generate(number, lower, upper, primes, degree)
                    exclusions += verify(generated['certificate'])['excludes']
                else:
                    system = build_system(number, primes)
                    if name == 'direct_interval_sieve':
                        answer = interval_sieve(system, lower, upper, first_only=True)
                    elif name == 'direct_crt_enumeration':
                        answer = crt_combinations(system, lower, upper, first_only=True)
                    elif name == 'direct_crt_mitm':
                        answer = mitm_interval(system, lower, upper, first_only=True)
                    else:
                        answer = pairwise_crt_filter(system, lower, upper)
                    exclusions += answer['empty']
            records[name].append(dict(repetition=repetition + 1, order_index=order.index(name),
                                     total_nanoseconds=perf_counter_ns() - start, exclusions=exclusions))
    medians = {name: int(median(run['total_nanoseconds'] for run in runs)) for name, runs in records.items()}
    return dict(protocol_sha256=result['protocol_sha256'],
                measured_at_utc=datetime.now(timezone.utc).isoformat(),
                python=platform.python_version(), platform=platform.system(), architecture=platform.machine(),
                evaluation_nontrivial_queries=len(rows), repetitions=3, runs=records,
                median_total_nanoseconds=medians,
                median_ratios_to_direct_interval_sieve={name: value / medians['direct_interval_sieve'] for name, value in medians.items()},
                interpretation='Local Python diagnostic only; three cyclically shifted repetitions after correctness controls; all local construction included each query; no preprocessing amortization; certificate generation plus independent checking; no hypothesis of equal exclusion power; not a general factoring benchmark.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--timings-output', type=Path)
    args = parser.parse_args()
    result = run()
    text = json.dumps(result, sort_keys=True, indent=2) + '\n'
    if args.output:
        args.output.write_text(text)
    if args.timings_output:
        args.timings_output.write_text(json.dumps(local_timings(result), sort_keys=True, indent=2) + '\n')
    print(json.dumps(dict(protocol_sha256=result['protocol_sha256'], controls=result['controls'],
                          summaries=result['summaries']), sort_keys=True, indent=2))
