"""Query-independent diagnostic for rounded CRT envelope certificates.

Project every final inclusive sum interval modulo M and merge the projected
spans without scanning M residues. Full coverage means this particular final
envelope representation cannot exclude ANY nonempty integer target interval.
Coverage is not exact CRT feasibility: final envelopes are over-approximations.
No new lower bound, factoring result, or speed advantage is claimed.
"""
import argparse
import json
from math import gcd
from pathlib import Path
from random import Random

from factoring_crt_baselines import build_system
from factoring_crt_certificate import generate, verify


def _integer(value, name, minimum=None):
    if type(value) is not int or (minimum is not None and value < minimum):
        raise ValueError(f'{name}: invalid integer')


def project_intervals(intervals, modulus):
    """Union of inclusive integer intervals modulo M in O(b log b) operations.

    Each of b input intervals becomes one or two spans in [0,M-1]. An interval
    with at least M integer points covers the whole residue ring. ``components``
    counts merged linear spans in [0,M-1]; ``cyclic_components`` also joins spans
    meeting across the M-1/0 boundary. Endpoint arithmetic operates on input-size
    integers; the bound is not a unit-cost bit-complexity claim.
    """
    _integer(modulus, 'modulus', 1)
    if type(intervals) not in (tuple, list):
        raise ValueError('intervals must be a tuple or list')
    projected = []
    for interval in intervals:
        if type(interval) not in (tuple, list) or len(interval) != 2:
            raise ValueError('each interval must have two endpoints')
        lower, upper = interval
        _integer(lower, 'lower')
        _integer(upper, 'upper')
        if lower > upper:
            raise ValueError('reversed interval')
        if upper - lower + 1 >= modulus:
            projected.append((0, modulus - 1))
            continue
        start, end = lower % modulus, upper % modulus
        if start <= end:
            projected.append((start, end))
        else:
            projected.extend(((0, end), (start, modulus - 1)))
    merged = []
    for lower, upper in sorted(projected):
        if merged and lower <= merged[-1][1] + 1:
            merged[-1] = (merged[-1][0], max(merged[-1][1], upper))
        else:
            merged.append((lower, upper))
    covered = sum(upper - lower + 1 for lower, upper in merged)
    cyclic_components = len(merged)
    if len(merged) > 1 and merged[0][0] == 0 and merged[-1][1] == modulus - 1:
        cyclic_components -= 1
    return dict(modulus=modulus, input_intervals=len(intervals),
                projected_spans=len(projected), spans=tuple(merged),
                covered_residues=covered, uncovered_residues=modulus - covered,
                components=len(merged), cyclic_components=cyclic_components,
                full=covered == modulus)


def final_envelope_coverage(certificate, modulus):
    """Extract final intervals independently of the query-intersection checker.

    The caller should first verify certificate soundness with its own groups.
    This function only describes coverage of the supplied final envelopes.
    """
    scale = certificate.scale
    _integer(scale, 'scale', 1)
    if not certificate.layers:
        raise ValueError('certificate must contain an initial layer')
    intervals = []
    for row in certificate.layers[-1]:
        _integer(row.bucket, 'bucket', 0)
        _integer(row.lower, 'residual lower', 0)
        _integer(row.upper, 'residual upper', 0)
        intervals.append((scale * row.bucket + row.lower,
                          scale * row.bucket + row.upper))
    return project_intervals(intervals, modulus)


def _require(condition, message):
    if not condition:
        raise AssertionError(message)


def _compare_literal(intervals, modulus):
    expected = {value % modulus for lower, upper in intervals
                for value in range(lower, upper + 1)}
    result = project_intervals(intervals, modulus)
    actual = {value for lower, upper in result['spans']
              for value in range(lower, upper + 1)}
    _require(actual == expected, 'projected union differs from literal residue enumeration')
    _require(result['covered_residues'] == len(expected), 'incorrect covered count')
    _require(result['uncovered_residues'] == modulus - len(expected), 'incorrect gap count')
    _require(result['full'] == (len(expected) == modulus), 'incorrect full coverage flag')
    previous = -2
    for lower, upper in result['spans']:
        _require(0 <= lower <= upper < modulus and lower > previous + 1,
                 'spans are not canonically merged')
        previous = upper
    # Count connected components of the literal subset of a cycle independently.
    cyclic = 1 if len(expected) == modulus else sum(
        value in expected and (value - 1) % modulus not in expected
        for value in range(modulus))
    _require(result['cyclic_components'] == cyclic, 'incorrect cyclic component count')
    return sum(upper - lower + 1 for lower, upper in intervals)


def run_controls():
    cases = literal_points = 0
    for modulus in range(1, 13):
        for lower in range(-modulus, modulus + 1):
            for width in range(2 * modulus + 1):
                literal_points += _compare_literal(((lower, lower + width),), modulus)
                cases += 1
    rng = Random(20261202)
    for _ in range(600):
        modulus = rng.randrange(1, 128)
        intervals = []
        for _ in range(rng.randrange(13)):
            lower = rng.randrange(-3 * modulus, 3 * modulus + 1)
            width = rng.choice((rng.randrange(modulus // 3 + 1),
                                rng.randrange(2 * modulus + 1)))
            intervals.append((lower, lower + width))
        literal_points += _compare_literal(intervals, modulus)
        cases += 1
    # Large endpoints and modulus: correct output must not need a residue scan.
    modulus = 10 ** 100 + 7
    huge = project_intervals(((modulus - 2, modulus + 2),), modulus)
    _require(huge['spans'] == ((0, 2), (modulus - 2, modulus - 1)) and
             huge['covered_residues'] == 5 and huge['cyclic_components'] == 1,
             'large-modulus wrap projection failed')
    full = project_intervals(((-modulus, -1),), modulus)
    _require(full['full'], 'whole-period projection failed')
    malformed = (((), 0), ((), True), (((0, 1),), 2.0), (((True, 1),), 3),
                 (((1, 0),), 3), (((0,),), 3), (None, 3))
    for args in malformed:
        try:
            project_intervals(*args)
        except ValueError:
            continue
        raise AssertionError('malformed projection input accepted')
    # Cross-check query-independent coverage against every singleton query for
    # these small verified arithmetic certificates; no factor oracle involved.
    singleton_queries = 0
    for number, moduli in ((101, (3, 5, 7)), (103, (4, 5)), (143, (3, 5))):
        system = build_system(number, moduli)
        for budget in (0, 4, 16, 64):
            certificate = generate(system.groups, system.modulus, 0, 0, max_ticks=budget)
            coverage = final_envelope_coverage(certificate, system.modulus)
            covered = {value for lower, upper in coverage['spans']
                       for value in range(lower, upper + 1)}
            for value in range(system.modulus):
                result = verify(system.groups, system.modulus, value, value, certificate)
                _require(result.excludes == (value not in covered),
                         'coverage diagnostic differs from singleton verifier query')
                singleton_queries += 1
    return dict(projection_cases=cases, literal_interval_points=literal_points,
                large_modulus_controls=2, malformed_input_rejections=len(malformed),
                verified_singleton_queries=singleton_queries)


def run_sweep():
    """Fixed query-independent coverage cohort; no true-factor information used."""
    number = 1000036000099
    primes = (3, 5, 7, 11, 13, 17, 19, 23)
    budgets = (16, 64, 256, 1024, 4096)
    records = []
    for prefix_length in range(3, len(primes) + 1):
        original = primes[:prefix_length]
        moduli = tuple(modulus for modulus in original if gcd(number, modulus) == 1)
        system = build_system(number, moduli)
        for budget in budgets:
            certificate = generate(system.groups, system.modulus, 0, 0, max_ticks=budget)
            checked = verify(system.groups, system.modulus, 0, 0, certificate)
            coverage = final_envelope_coverage(certificate, system.modulus)
            summary = {key: value for key, value in coverage.items() if key != 'spans'}
            records.append(dict(number=number, prime_prefix=original, moduli=moduli,
                                skipped_nonunit_moduli=tuple(m for m in original if m not in moduli),
                                group_sizes=tuple(map(len, system.groups)),
                                exact_crt_combinations=system.statistics()['combinations'],
                                construction_counts=system.counts(), budget=budget,
                                scale=certificate.scale,
                                generation_transitions=certificate.generation_transitions,
                                verification_transition_tests=checked.transition_tests,
                                stored_envelopes=checked.stored_envelopes,
                                final_envelopes=len(certificate.layers[-1]),
                                coverage=summary))
    return dict(scope='query-independent coverage of final envelope over-approximations',
                number=number, budgets=budgets, records=records,
                full_coverage_records=sum(record['coverage']['full'] for record in records),
                partial_coverage_records=sum(not record['coverage']['full'] for record in records),
                claim='Coverage diagnoses this representation at the stated budget; it is not exact CRT feasibility.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    output = json.dumps(dict(controls=run_controls(), sweep=run_sweep()), indent=2, sort_keys=True) + '\n'
    if args.output:
        args.output.write_text(output)
    print(output, end='')
