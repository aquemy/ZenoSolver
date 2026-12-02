"""Arithmetic-to-MZT integration control from a fixed modulo-eight relaxation.

Every true factor pair maps to an exact three-landing fill. The negative region
is already rejected by a four-pair modular test, so no new exclusion power,
novelty, or factorization speedup is claimed. Failed price budgets are retained.
"""
import argparse
from itertools import combinations_with_replacement
import json
from math import isqrt
from pathlib import Path

from factoring_direct_price import generate_tight_fill, check_generated, public_summary


def _integer(value, name, minimum):
    if type(value) is not int or value < minimum:
        raise ValueError(f'{name}: invalid integer')


def _odd_residues(lower, upper):
    """Residues represented by the interval; inspect four classes, not its values."""
    return tuple(r for r in (1, 3, 5, 7)
                 if lower + ((r - lower) % 8) <= upper)


def compile_modular_region(number, lower, upper):
    """Compile only interval residue support and xy=N (mod 8).

    This is a sound relaxation, not an equivalence to the original factor region.
    Three choice groups are X mod 8, Y mod 8, and the multiplication truth table.
    No factor search or actual factor pair is used in construction.
    """
    for value, name, minimum in ((number, 'number', 9), (lower, 'lower', 2),
                                 (upper, 'upper', 2)):
        _integer(value, name, minimum)
    if number % 2 != 1 or not lower <= upper <= isqrt(number):
        raise ValueError('expected odd N and 2<=lower<=upper<=sqrt(N)')
    y_lower = (number + upper - 1) // upper
    y_upper = number // lower
    xs, ys = _odd_residues(lower, upper), _odd_residues(y_lower, y_upper)
    multiplication = tuple((x, y) for x in (1, 3, 5, 7) for y in (1, 3, 5, 7)
                           if x * y % 8 == number % 8)
    groups = (tuple((x,) for x in xs), tuple((y,) for y in ys), multiplication)
    powers = tuple(4 ** j for j in range(9))
    raw_target = sum(powers)
    shift, landings = 2 * (raw_target + 1), 3
    choices, durations = [], []
    for group, rows in enumerate(groups):
        for row in rows:
            digits = [0] * 9
            digits[group] = 1
            if group < 2:
                for bit in range(3):
                    digits[3 + 3 * group + bit] = (row[0] >> bit) & 1
            else:
                for variable in range(2):
                    for bit in range(3):
                        digits[3 + 3 * variable + bit] = 1 - ((row[variable] >> bit) & 1)
            raw = sum(bit * power for bit, power in zip(digits, powers))
            choices.append((group, row))
            durations.append(shift + raw)
    return dict(number=number, lower=lower, upper=upper,
                y_lower=y_lower, y_upper=y_upper, modulus=8,
                x_residues=xs, y_residues=ys, multiplication_rows=multiplication,
                groups=groups, choices=choices, durations=durations,
                landings=landings, base=4, columns=9, raw_target=raw_target,
                shift=shift, target=landings * shift + raw_target)


def factor_witness(encoding, x, y):
    """Construct a positive control from supplied factors; never called by compile."""
    for value, name in ((x, 'x'), (y, 'y')):
        _integer(value, name, 1)
    if (x * y != encoding['number'] or
            not encoding['lower'] <= x <= encoding['upper']):
        raise ValueError('not a factor pair in the specified region')
    wanted = ((0, (x % 8,)), (1, (y % 8,)), (2, (x % 8, y % 8)))
    selection = tuple(encoding['choices'].index(choice) for choice in wanted)
    if sum(encoding['durations'][j] for j in selection) != encoding['target']:
        raise AssertionError('factor-to-fill construction failed')
    return selection


def _residue_oracle(encoding):
    """Direct arithmetic comparator; no planning recurrence or numeric encoding."""
    pairs = [(x, y) for x in encoding['x_residues'] for y in encoding['y_residues']]
    survivors = [(x, y) for x, y in pairs if x * y % 8 == encoding['number'] % 8]
    return dict(tested_pairs=len(pairs), pairs=pairs, survivors=survivors,
                rejects=not survivors,
                product_residues=sorted({x * y % 8 for x, y in pairs}))


def run_controls():
    negative = compile_modular_region(31, 3, 5)
    arithmetic = _residue_oracle(negative)
    sums = sorted({sum(values) for values in combinations_with_replacement(
        negative['durations'], negative['landings'])})
    if not arithmetic['rejects'] or negative['target'] in sums:
        raise AssertionError('negative modular control is not negative')
    probes = []
    for ticks in (64, 256, 1024, 4096, 16384, 32768, 65536):
        certificate = generate_tight_fill(negative['durations'], 3,
                                         negative['target'], max_ticks=ticks)
        checked = check_generated(certificate)
        full = checked.excludes(certificate['threshold'])
        if full:
            complete = check_generated(certificate, full=True)
            if complete.numerator != checked.numerator:
                raise AssertionError('full checker differs from scalar checker')
        summary = public_summary(certificate, checked)
        summary['full_network_crosscheck'] = full
        if full:
            summary['full_network_checked'] = dict(
                numerator=complete.numerator, flight_tests=complete.flight_tests,
                route_tests=complete.route_tests, wait_tests=complete.wait_tests)
        probes.append(summary)
    if [probe['proposed_exclusion'] for probe in probes] != [False] * 5 + [True] * 2:
        raise AssertionError('unexpected budgeted exclusion outcomes')
    positive = []
    for number, low, high, x, y in ((35, 3, 5, 5, 7), (77, 5, 8, 7, 11),
                                   (143, 9, 11, 11, 13)):
        encoded = compile_modular_region(number, low, high)
        selected = factor_witness(encoded, x, y)
        certificate = generate_tight_fill(encoded['durations'], 3,
                                         encoded['target'], max_ticks=32768)
        checked = check_generated(certificate, full=True)
        if checked.excludes(certificate['threshold']):
            raise AssertionError('certificate falsely excluded a true factor')
        positive.append(dict(number=number, lower=low, upper=high,
                             supplied_factor_pair=[x, y], witness=list(selected),
                             target=encoded['target'], exact_fill=True,
                             modular_survivors=_residue_oracle(encoded)['survivors'],
                             probe=public_summary(certificate, checked)))
    invalid = [(True, 3, 5), (31, True, 5), (31, 3, True), (30, 3, 5),
               (31, 1, 5), (31, 5, 3), (31, 3, 6), (31.0, 3, 5)]
    for args in invalid:
        try:
            compile_modular_region(*args)
        except ValueError:
            continue
        raise AssertionError(f'malformed input accepted: {args}')
    for args in ((True, 7), (5, True), (3, 11), (7, 5)):
        try:
            factor_witness(compile_modular_region(35, 3, 5), *args)
        except ValueError:
            continue
        raise AssertionError(f'invalid factor witness accepted: {args}')
    return dict(scope='modular arithmetic integration control; direct modular baseline already rejects',
                negative=dict(number=31, lower=3, upper=5,
                              y_lower=negative['y_lower'], y_upper=negative['y_upper'],
                              modulus=8, x_residues=negative['x_residues'],
                              y_residues=negative['y_residues'],
                              multiplication_rows=negative['multiplication_rows'],
                              durations=negative['durations'], target=negative['target'],
                              landings=3, cities=len(negative['durations']), columns=9,
                              direct_modular_baseline=arithmetic,
                              independent_multiset_count=120,
                              independent_distinct_sums=len(sums), exact_fill=False,
                              exact_packing_gap=negative['target']-max(
                                  value for value in sums if value < negative['target']),
                              probes=probes,
                              all_probe_item_relaxations=sum(
                                  probe['generation']['edge_relaxations'] for probe in probes)),
                positive_controls=positive, malformed_input_rejections=len(invalid),
                malformed_witness_rejections=4,
                claim='No extra exclusion power over direct modulo-8 arithmetic, no novelty or speedup.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    output = json.dumps(run_controls(), indent=2, sort_keys=True) + '\n'
    if args.output:
        args.output.write_text(output)
    print(output, end='')
