"""Exact arithmetic baselines for joint CRT factor-sum constraints.

For gcd(N,m)=1, every factor sum S=x+y of N satisfies
S mod m in {u + N/u mod m : u is a unit modulo m}. This condition is
necessary, not sufficient, for factoring. The three searches here use precisely
these modular constraints and an integer interval, without an isolation
heuristic, MZT encoding, or factor oracle. Counts are deterministic high-level
operations, not timings or bit-complexity estimates.
"""
import argparse
from dataclasses import dataclass
from itertools import product
import json
from math import gcd, isqrt, prod
from pathlib import Path


def _integer(value, name, minimum=None):
    if type(value) is not int or (minimum is not None and value < minimum):
        raise ValueError(f'{name}: invalid integer')


def _interval(lower, upper):
    _integer(lower, 'lower')
    _integer(upper, 'upper')
    if lower > upper:
        raise ValueError('empty or reversed interval')


def _ceil_div(a, b):
    return -((-a) // b)


@dataclass(frozen=True)
class CRTSystem:
    """Exactly one residue per group, represented by normalized CRT summands.

    The searched variable is Z=S-shift. For every choice j_i there is exactly
    one residue Z modulo modulus: sum(groups[i][j_i]) modulo modulus.
    ``construction_counts`` includes local support construction and CRT weights.
    """
    number: int
    moduli: tuple
    residues: tuple
    modulus: int
    weights: tuple
    groups: tuple
    shift: int
    construction_counts: tuple

    def counts(self):
        return dict(self.construction_counts)

    def statistics(self):
        return dict(number=self.number, moduli=self.moduli, modulus=self.modulus,
                    shift=self.shift, group_sizes=tuple(map(len, self.groups)),
                    combinations=prod(map(len, self.groups)),
                    modulus_bits=self.modulus.bit_length(),
                    construction_counts=self.counts())


def build_system(number, moduli, shift=0, *, max_residue_trials=100000):
    """Construct all local allowed sums; bound the residue loops before allocation.

    Moduli need only be pairwise coprime; they need not be prime. A nontrivial
    gcd(N,m) is rejected because the unit formula is then inapplicable (and the
    proper gcd strictly between 1 and N gives a factor). Construction cap overflow
    raises ValueError, before any local residue enumeration.
    """
    _integer(number, 'number', 2)
    _integer(shift, 'shift')
    _integer(max_residue_trials, 'max_residue_trials', 1)
    if not isinstance(moduli, (tuple, list)) or not moduli:
        raise ValueError('moduli must be a nonempty tuple/list')
    moduli = tuple(moduli)
    for modulus in moduli:
        _integer(modulus, 'modulus', 2)
    if sum(moduli) > max_residue_trials:
        raise ValueError('local residue construction budget exceeded')
    gcd_tests = 0
    for index, modulus in enumerate(moduli):
        gcd_tests += 1
        if gcd(number, modulus) != 1:
            raise ValueError('gcd(number, modulus) must equal one')
        for previous in moduli[:index]:
            gcd_tests += 1
            if gcd(previous, modulus) != 1:
                raise ValueError('moduli must be pairwise coprime')
    combined = prod(moduli)
    supports, weights, groups = [], [], []
    unit_tests = inverse_calls = contribution_products = 0
    for modulus in moduli:
        residues = set()
        for unit in range(modulus):
            unit_tests += 1
            if gcd(unit, modulus) != 1:
                continue
            inverse_calls += 1
            residues.add((unit + number * pow(unit, -1, modulus) - shift) % modulus)
        residues = tuple(sorted(residues))
        complement = combined // modulus
        inverse_calls += 1
        weight = complement * pow(complement, -1, modulus)
        supports.append(residues)
        weights.append(weight)
        groups.append(tuple(residue * weight % combined for residue in residues))
        contribution_products += len(residues)
    counts = dict(validation_gcd_tests=gcd_tests, local_unit_tests=unit_tests,
                  modular_inverse_calls=inverse_calls,
                  crt_contribution_products=contribution_products)
    return CRTSystem(number, moduli, tuple(supports), combined, tuple(weights),
                     tuple(groups), shift, tuple(sorted(counts.items())))


def factor_sum_interval(number, lower, upper, shift=0):
    """Return necessary inclusive bounds on S-shift for lower<=x<=upper<=sqrt(N).

    x+N/x is decreasing on this interval. Rounding the lower endpoint up and
    the upper endpoint down is sound because every actual factor sum is integer.
    This bounds all factor pairs, not only prime factors or balanced semiprimes.
    """
    _integer(number, 'number', 4)
    _integer(lower, 'lower', 2)
    _integer(upper, 'upper', 2)
    _integer(shift, 'shift')
    if not lower <= upper <= isqrt(number):
        raise ValueError('expected 2<=lower<=upper<=sqrt(number)')
    return (upper + _ceil_div(number, upper) - shift,
            lower + number // lower - shift)


def wrap_range(system, lower, upper):
    """Bounds on integer k in sum(a_i)-k*M in [lower,upper].

    These extrema are attainable independently in the multiple-choice sum;
    feasibility of an intermediate k is not asserted. An empty range is valid.
    """
    _interval(lower, upper)
    smallest = sum(min(group) for group in system.groups)
    largest = sum(max(group) for group in system.groups)
    return (_ceil_div(smallest - upper, system.modulus),
            (largest - lower) // system.modulus)


def _result(candidates, counts, complete=True, reason=None, candidates_complete=None):
    if candidates_complete is None:
        candidates_complete = complete
    counts['output_sort_comparisons'] = 0
    candidates = tuple(_sorted_counted(candidates, counts, 'output_sort_comparisons'))
    return dict(complete=complete, empty=(not candidates) if complete else
                (False if candidates else None), candidates=candidates,
                candidates_complete=candidates_complete, operations=counts, reason=reason)


def _first_only(value):
    if type(value) is not bool:
        raise ValueError('first_only must be a Boolean')


def _progression(residue, modulus, lower, upper):
    first = lower + ((residue - lower) % modulus)
    count = 0 if first > upper else (upper - first) // modulus + 1
    return first, count


def interval_sieve(system, lower, upper, *, max_points=1000000,
                   max_output=1000000, first_only=False):
    """Test each integer directly against the original local residue supports.

    Group order is input order, with short-circuit rejection. Membership tests
    and visited integer points are counted; support-set construction is reported
    separately. No CRT weights or contribution sums are used. With first_only,
    stop on the first survivor; complete then describes the existence query,
    while candidates_complete=False records that other survivors may exist.
    """
    _interval(lower, upper)
    _integer(max_points, 'max_points', 1)
    _integer(max_output, 'max_output', 1)
    counts = dict(interval_points=0, modular_membership_tests=0,
                  support_items=sum(map(len, system.residues)), output_candidates=0)
    _first_only(first_only)
    supports = [set(group) for group in system.residues]
    candidates = []
    visited_upper = min(upper, lower + max_points - 1)
    for value in range(lower, visited_upper + 1):
        counts['interval_points'] += 1
        accepted = True
        for modulus, residues in zip(system.moduli, supports):
            counts['modular_membership_tests'] += 1
            if value % modulus not in residues:
                accepted = False
                break
        if accepted:
            if len(candidates) >= max_output:
                return _result(candidates, counts, False, 'output budget exceeded')
            candidates.append(value)
            counts['output_candidates'] += 1
            if first_only:
                return _result(candidates, counts, candidates_complete=False)
    if visited_upper < upper:
        return _result(candidates, counts, False, 'interval point budget exceeded')
    return _result(candidates, counts)


def crt_combinations(system, lower, upper, *, max_combinations=1000000,
                     max_output=1000000, first_only=False):
    """Enumerate one local choice per group, then lift residues into the interval.

    CRT injectivity ensures different choice tuples have different residues.
    This baseline never visits integer points outside the modular support.
    """
    _interval(lower, upper)
    _integer(max_combinations, 'max_combinations', 1)
    _integer(max_output, 'max_output', 1)
    counts = dict(combinations=0, contribution_additions=0,
                  progression_tests=0, output_candidates=0)
    _first_only(first_only)
    candidates = []
    for choice in product(*system.groups):
        if counts['combinations'] >= max_combinations:
            return _result(candidates, counts, False, 'CRT combination budget exceeded')
        total = 0
        for contribution in choice:
            total += contribution
            counts['contribution_additions'] += 1
        counts['combinations'] += 1
        counts['progression_tests'] += 1
        first, count = _progression(total % system.modulus, system.modulus, lower, upper)
        if first_only and count:
            counts['output_candidates'] += 1
            return _result((first,), counts, candidates_complete=False)
        if count > max_output - len(candidates):
            remaining = max_output - len(candidates)
            candidates.extend(first + j * system.modulus for j in range(remaining))
            counts['output_candidates'] += remaining
            return _result(candidates, counts, False, 'output budget exceeded')
        candidates.extend(first + j * system.modulus for j in range(count))
        counts['output_candidates'] += count
    return _result(candidates, counts)


def _binary_search(values, threshold, counts):
    """First index with value>=threshold, counting value comparisons explicitly."""
    lo, hi = 0, len(values)
    while lo < hi:
        mid = (lo + hi) // 2
        counts['binary_search_comparisons'] += 1
        if values[mid] < threshold:
            lo = mid + 1
        else:
            hi = mid
    return lo


def _sorted_counted(values, counts, count_key='sort_comparisons'):
    """Bottom-up stable mergesort, with an explicit comparison count."""
    values = list(values)
    width = 1
    while width < len(values):
        output = []
        for start in range(0, len(values), 2 * width):
            mid, end = min(start + width, len(values)), min(start + 2 * width, len(values))
            left, right = start, mid
            while left < mid and right < end:
                counts[count_key] += 1
                if values[left] <= values[right]:
                    output.append(values[left])
                    left += 1
                else:
                    output.append(values[right])
                    right += 1
            output.extend(values[left:mid])
            output.extend(values[right:end])
        values = output
        width *= 2
    return values


def _half_sums(groups, modulus, counts):
    values = [0]
    for group in groups:
        output = []
        for value in values:
            for contribution in group:
                output.append((value + contribution) % modulus)
                counts['half_sum_additions'] += 1
        values = output
    return values


def _residue_windows(lower, upper, modulus):
    if upper - lower + 1 >= modulus:
        return ((0, modulus - 1),)
    start, end = lower % modulus, upper % modulus
    if start <= end:
        return ((start, end),)
    return ((0, end), (start, modulus - 1))


def mitm_interval(system, lower, upper, *, max_half_states=1000000,
                  max_output=1000000, first_only=False):
    """Meet-in-the-middle interval query with complete candidate recovery.

    Choose a contiguous split minimizing the larger Cartesian-product side.
    Store both normalized half-sum lists, sort the right one, and binary-search
    one or two wrapped residue intervals for every left value. Runtime is
    proportional to half-list construction, sorting, searches and output; it
    does not enumerate the full cross product when the interval is sparse.
    ``max_half_states`` bounds the SUM of final half-list lengths. Intermediate
    lists are no larger than their final lists. Counts omit allocation/movement
    constants but include mergesort and binary-search comparisons.
    """
    _interval(lower, upper)
    _integer(max_half_states, 'max_half_states', 2)
    _first_only(first_only)
    _integer(max_output, 'max_output', 1)
    sizes = tuple(map(len, system.groups))
    splits = [(max(prod(sizes[:i]), prod(sizes[i:])), i,
               prod(sizes[:i]), prod(sizes[i:])) for i in range(len(sizes) + 1)]
    _, split, left_count, right_count = min(splits)
    counts = dict(split_index=split, predicted_left_states=left_count,
                  predicted_right_states=right_count, half_sum_additions=0,
                  sort_comparisons=0, binary_search_comparisons=0,
                  left_queries=0, residue_range_queries=0, matched_pairs=0,
                  progression_tests=0, output_candidates=0)
    if left_count + right_count > max_half_states:
        return _result((), counts, False, 'MITM half-state budget exceeded')
    left = _half_sums(system.groups[:split], system.modulus, counts)
    right = _sorted_counted(_half_sums(system.groups[split:], system.modulus, counts), counts)
    windows = _residue_windows(lower, upper, system.modulus)
    candidates = []
    for a in left:
        counts['left_queries'] += 1
        for low, high in windows:
            for wrap in (0, 1):
                first = max(0, low - a + wrap * system.modulus)
                last = min(system.modulus - 1, high - a + wrap * system.modulus)
                if first > last:
                    continue
                counts['residue_range_queries'] += 1
                begin = _binary_search(right, first, counts)
                end = _binary_search(right, last + 1, counts)
                for index in range(begin, end):
                    counts['matched_pairs'] += 1
                    counts['progression_tests'] += 1
                    residue = (a + right[index]) % system.modulus
                    value, count = _progression(residue, system.modulus, lower, upper)
                    if first_only and count:
                        counts['output_candidates'] += 1
                        return _result((value,), counts, candidates_complete=False)
                    if count > max_output - len(candidates):
                        remaining = max_output - len(candidates)
                        candidates.extend(value + j * system.modulus for j in range(remaining))
                        counts['output_candidates'] += remaining
                        return _result(candidates, counts, False, 'output budget exceeded')
                    candidates.extend(value + j * system.modulus for j in range(count))
                    counts['output_candidates'] += count
    return _result(candidates, counts)


def recover_factor_pair(number, factor_sum):
    """Check one candidate sum with the exact quadratic formula; no search."""
    _integer(number, 'number', 2)
    _integer(factor_sum, 'factor_sum')
    if factor_sum < 0:
        return None
    discriminant = factor_sum * factor_sum - 4 * number
    if discriminant < 0:
        return None
    root = isqrt(discriminant)
    if root * root != discriminant or (factor_sum - root) % 2:
        return None
    x, y = (factor_sum - root) // 2, (factor_sum + root) // 2
    return (x, y) if 2 <= x <= y and x * y == number else None


def _require(condition, message):
    if not condition:
        raise AssertionError(message)


def run_controls():
    """Small exhaustive oracles use literal modular products, never CRT code."""
    systems = intervals = point_tests = factor_witnesses = 0
    modulus_sets = ((2,), (3,), (4, 9), (3, 5, 7), (4, 5, 9))
    for number in range(5, 60):
        for moduli in modulus_sets:
            if any(gcd(number, modulus) != 1 for modulus in moduli):
                continue
            for shift in (0, isqrt(4 * number) + 1):
                system = build_system(number, moduli, shift)
                systems += 1
                # Independently enumerate all local x,y pairs, not modular inverses.
                direct_supports = []
                for modulus, residues in zip(moduli, system.residues):
                    expected = {(x + y - shift) % modulus for x in range(modulus)
                                for y in range(modulus) if x * y % modulus == number % modulus}
                    _require(set(residues) == expected, 'local support differs from product oracle')
                    direct_supports.append(expected)
                test_intervals = ((-3, 8), (system.modulus - 3, system.modulus + 4),
                                  (-system.modulus - 4, -system.modulus + 3),
                                  (-3, 2 * system.modulus + 3))
                for lower, upper in test_intervals:
                    intervals += 1
                    expected = tuple(z for z in range(lower, upper + 1) if all(
                        z % modulus in support for modulus, support in zip(moduli, direct_supports)))
                    point_tests += upper - lower + 1
                    for method in (interval_sieve, crt_combinations, mitm_interval):
                        result = method(system, lower, upper)
                        _require(result['complete'], 'unexpected control budget overflow')
                        _require(result['candidates'] == expected, 'CRT search differs from literal oracle')
                        _require(result['empty'] == (not expected), 'wrong empty status')
                        first = method(system, lower, upper, first_only=True)
                        _require(first['complete'] and first['empty'] == (not expected),
                                 'first-only existence status differs')
                        _require(all(value in expected for value in first['candidates']) and
                                 len(first['candidates']) == min(1, len(expected)),
                                 'first-only witness differs')
                    k_low, k_high = wrap_range(system, lower, upper)
                    for choices in product(*system.groups):
                        total = sum(choices)
                        for value in expected:
                            if (total - value) % system.modulus == 0:
                                k = (total - value) // system.modulus
                                _require(k_low <= k <= k_high, 'wrap bound lost a witness')
                for x in range(2, isqrt(number) + 1):
                    if number % x:
                        continue
                    y = number // x
                    lo, hi = factor_sum_interval(number, 2, isqrt(number), shift)
                    z = x + y - shift
                    _require(lo <= z <= hi, 'factor sum outside necessary interval')
                    _require(all(z % modulus in support for modulus, support in zip(moduli, direct_supports)),
                             'factor sum lost by modular constraints')
                    _require(recover_factor_pair(number, z + shift) == (x, y), 'quadratic recovery failed')
                    factor_witnesses += 1
    invalid_builds = ((True, (3,), 0), (15, (3,), 0), (17, (3, 6), 0),
                      (17, (3, 3), 0), (17, (True,), 0), (17, (3.0,), 0),
                      (17, (), 0), (17, (3,), True))
    for args in invalid_builds:
        try:
            build_system(*args)
        except ValueError:
            continue
        raise AssertionError('malformed CRT input accepted')
    system = build_system(1009, (3, 5, 7, 11))
    capped = [interval_sieve(system, -1, 100, max_points=1),
              crt_combinations(system, -1, -1, max_combinations=1),
              mitm_interval(system, 0, 100, max_half_states=2)]
    for result in capped:
        _require(not result['complete'] and result['empty'] is None,
                 'search budget overflow claimed exclusion')
    for method in (interval_sieve, crt_combinations, mitm_interval):
        result = method(system, 0, system.modulus * 2, max_output=1)
        _require(not result['complete'] and result['empty'] is False and len(result['candidates']) == 1,
                 'output budget overflow lost witness status')
    return dict(scope='exact CRT factor-sum baselines; necessary conditions only',
                systems=systems, intervals=intervals, literal_interval_points=point_tests,
                supplied_factor_witnesses=factor_witnesses,
                malformed_build_rejections=len(invalid_builds), budget_controls=6,
                claim='No isolation heuristic, novel algorithm, or performance advantage is asserted.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    output = json.dumps(run_controls(), indent=2, sort_keys=True) + '\n'
    if args.output:
        args.output.write_text(output)
    print(output, end='')
