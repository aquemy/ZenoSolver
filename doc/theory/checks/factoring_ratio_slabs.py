#!/usr/bin/env python3
"""Exact bounded relation search through denominator slabs and rational windows.

This is a bounded collector, not a complete factoring algorithm. Every reported
candidate is checked against the original residual bound. The slab search can
inspect extra candidates, all within twice that bound; see factoring-ratio-slabs.md.
"""
from dataclasses import asdict, dataclass
from factoring_relations import Half, Problem, Relation, Work, halves


@dataclass
class RatioWork(Work):
    ratio_sort_comparisons: int = 0
    ratio_endpoint_comparisons: int = 0
    ratio_search_comparisons: int = 0
    window_groups_visited: int = 0
    window_groups_rejected: int = 0
    candidate_pairs: int = 0
    extra_candidate_pairs: int = 0
    maximum_candidate_residual: int = 0


def ratio_compare(a, b, work):
    """Compare reduced positive ratios with exact integer products."""
    work.ratio_sort_comparisons += 1
    delta = a.u*b.v-b.u*a.v
    return (delta > 0)-(delta < 0)


def ratio_sort(rows, work):
    """Merge sort exposes comparison counts rather than Python-version timings."""
    if len(rows) < 2:
        return list(rows)
    mid = len(rows)//2
    left = ratio_sort(rows[:mid], work)
    right = ratio_sort(rows[mid:], work)
    result = []
    i = j = 0
    while i < len(left) and j < len(right):
        if ratio_compare(left[i], right[j], work) <= 0:
            result.append(left[i]); i += 1
        else:
            result.append(right[j]); j += 1
    return result+left[i:]+right[j:]


def ratio_position(rows, numerator, denominator, upper, work):
    """First ratio >= bound, or > bound when upper is true."""
    low, high = 0, len(rows)
    while low < high:
        mid = (low+high)//2
        row = rows[mid]
        work.ratio_search_comparisons += 1
        delta = row.u*denominator-numerator*row.v
        if delta < 0 or (upper and delta == 0):
            low = mid+1
        else:
            high = mid
    return low


def endpoint_compare(row, numerator, denominator, work):
    work.ratio_endpoint_comparisons += 1
    delta = row.u*denominator-numerator*row.v
    return (delta > 0)-(delta < 0)


def search(problem, method='slabs'):
    """Return canonical relations and selected exact-operation counters.

    ``slabs`` groups each modular ratio by floor(log2(right denominator)).
    ``window`` uses one sorted ratio list per modular residue and its actual
    minimum denominator. This is the simple coarse-window matched comparator.
    Both retain every matching assignment, including equal parity signatures.
    """
    if type(problem) is not Problem:
        raise ValueError('Problem required')
    problem.validate()
    if method not in ('slabs', 'window'):
        raise ValueError('unknown ratio search method')
    work = RatioWork()
    split = len(problem.primes)//2
    left = halves(problem.primes[:split], problem.exponent_bound, work)
    right = halves(problem.primes[split:], problem.exponent_bound, work)
    work.stored_half_states = len(left)+len(right)
    q = problem.modulus
    limit = q*problem.cofactor_limit
    grouped = {}
    for row in right:
        if q == 1:
            residue = 0
        else:
            residue = row.u*pow(row.v, -1, q) % q
            work.modular_inversions += 1
            work.residue_products += 1
        slab = row.v.bit_length()-1 if method == 'slabs' else 0
        grouped.setdefault((residue, slab), []).append(row)
    work.right_groups = len(grouped)
    work.largest_group = max(map(len, grouped.values()), default=0)
    indexed = {}
    for (residue, slab), rows in grouped.items():
        minimum = 1 << slab if method == 'slabs' else min(row.v for row in rows)
        indexed.setdefault(residue, []).append((minimum, ratio_sort(rows, work)))
    found = []
    for a in left:
        target_numerator = problem.number*a.v
        if q == 1:
            target = 0
        else:
            target = target_numerator*pow(a.u, -1, q) % q
            work.modular_inversions += 1
            work.residue_products += 2
        for minimum, rows in indexed.get(target, ()):
            work.window_groups_visited += 1
            denominator = a.u*minimum
            centre = target_numerator*minimum
            low, high = centre-limit, centre+limit
            # These two comparisons often exclude a whole slab before a search.
            if (endpoint_compare(rows[0], high, denominator, work) > 0 or
                    endpoint_compare(rows[-1], low, denominator, work) < 0):
                work.window_groups_rejected += 1
                continue
            begin = (0 if endpoint_compare(rows[0], low, denominator, work) >= 0
                     else ratio_position(rows, low, denominator, False, work))
            end = (len(rows) if endpoint_compare(rows[-1], high, denominator, work) <= 0
                   else ratio_position(rows, high, denominator, True, work))
            for index in range(begin, end):
                b = rows[index]
                u, v = a.u*b.u, a.v*b.v
                residual = u-problem.number*v
                work.candidate_pairs += 1
                work.residual_evaluations += 1
                work.maximum_candidate_residual = max(
                    work.maximum_candidate_residual, abs(residual))
                if 0 < abs(residual) <= limit:
                    found.append(Relation(u, v, residual, a.exponents+b.exponents))
                else:
                    work.extra_candidate_pairs += 1
    found.sort(key=lambda row: row.exponents)
    work.output_relations = len(found)
    return tuple(found), asdict(work)
