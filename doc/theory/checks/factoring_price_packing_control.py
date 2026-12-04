"""Small positive control for finite-piece MZT price certificates.

This is a packing fixture, NOT a factoring-region reduction or a speedup result.
It is checked by the independent endpoint verifier in factoring_price_certificate.
All generator events advance by positive flight durations. Nonnegative zero-time
self-flights can be omitted because they cannot improve any walk weight.

For the tight-fill family H < 2(s+1) min(d), every walk has at most 2s+1
positive-duration flights. Sparse event generation therefore avoids a numeric-H
scan, but its generic bound is exponential in s: O(V * sum(Delta**k, k=0..h))
path candidates, with h=floor(H/min_positive_duration), before heap overhead.
No polynomial-time certificate-generation theorem is asserted.
"""
import argparse
from pathlib import Path
from dataclasses import asdict
from heapq import heappop, heappush
from itertools import combinations_with_replacement
from math import gcd
import json

from factoring_price_certificate import Piece, flights, verify


def sparse_walk_potential(locations, weighted_flights, horizon):
    """Finite shortest-walk potentials from I=0 and artificial expensive starts.

    Every location starts at time zero with finite value B, except I with value
    zero. Whenever a newly arriving walk improves a location's prefix minimum,
    propagate that value along every flight. Earlier cheaper arrivals dominate
    later dearer arrivals because waiting is free. The resulting functions are
    nonincreasing, piecewise constant, and satisfy every flight inequality.

    B exceeds the total possible negative weight of any bounded walk. Thus an
    artificial-start walk remains positive and cannot interfere with the
    negative complete-walk optimum of the fixture.
    """
    outgoing = [[] for _ in range(locations)]
    positive = []
    for a, b, duration, weight in weighted_flights:
        if duration < 0:
            raise ValueError('negative duration')
        if duration == 0:
            if a != b or weight < 0:
                raise ValueError('only nonnegative zero-time self-flights supported')
            continue
        positive.append(duration)
        outgoing[a].append((b, duration, weight))
    if not positive:
        raise ValueError('a positive flight is required')
    max_flights = horizon // min(positive)
    max_weight = max(abs(weight) for _, _, _, weight in weighted_flights)
    initial_bound = (max_flights + 1) * max_weight + 1
    heap = []
    for location in range(locations):
        heappush(heap, (0, location, 0 if location == 0 else initial_bound))
    best = [None] * locations
    changes = [[] for _ in range(locations)]
    pushed = locations
    popped = improvements = 0
    while heap:
        time, location, weight = heappop(heap)
        popped += 1
        if best[location] is not None and weight >= best[location]:
            continue
        best[location] = weight
        improvements += 1
        if changes[location] and changes[location][-1][0] == time:
            changes[location][-1] = (time, weight)
        else:
            changes[location].append((time, weight))
        for target, duration, flight_weight in outgoing[location]:
            arrival = time + duration
            if arrival <= horizon:
                heappush(heap, (arrival, target, weight + flight_weight))
                pushed += 1
    potentials = []
    for steps in changes:
        pieces = []
        for index, (time, value) in enumerate(steps):
            end = steps[index + 1][0] - 1 if index + 1 < len(steps) else horizon
            pieces.append(Piece(time, end, 0, value))
        potentials.append(pieces)
    return potentials, dict(initial_bound=initial_bound, max_flights=max_flights,
                            pushed_events=pushed, popped_events=popped,
                            improving_events=improvements,
                            total_pieces=sum(map(len, potentials)),
                            max_pieces=max(map(len, potentials)))


def fixture(scale=1):
    if type(scale) is not int or scale < 1:
        raise ValueError('scale must be a positive integer')
    d = [10 * scale, 13 * scale, 17 * scale]
    target = 38 * scale
    landings = 3
    passengers, planes = 2, 1
    horizon = 2 * target
    K = target + 1
    costs = [K - duration for duration in d]
    threshold = landings * K - target
    price = K + 1
    dc = [[a + b for b in d] for a in d]
    goal = len(d) + 1
    fl = flights(d, d, dc)
    prices = {(a, b): price for a, b, _ in fl if a == 0 or b == goal}
    landing_cost = [0, *costs, 0]
    weighted = [(a, b, duration, landing_cost[b] - prices.get((a, b), 0))
                for a, b, duration in fl]
    potentials, generation = sparse_walk_potential(goal + 1, weighted, horizon)
    rho = [0, *([price] * len(d)), 2 * price]
    checked = verify(d, d, costs, dc, passengers, planes, horizon, 1,
                     prices, potentials, rho)

    # Independent finite arithmetic oracle: no walk recurrence or price formula.
    exact_sums = sorted({sum(values) for values in
                         combinations_with_replacement(d, landings)})
    no_exact_fill = target not in exact_sums
    largest_below = max(value for value in exact_sums if value <= target)
    ordinary_gcd = gcd(*d)
    difference_gcd = gcd(*(duration - min(d) for duration in d))
    cheap_tests_pass = (all(value > 0 for value in d + costs)
                        and landings * min(d) <= target <= landings * max(d)
                        and target % ordinary_gcd == 0
                        and (target - landings * min(d)) % difference_gcd == 0)
    if not (target < (landings + 1) * min(d) and no_exact_fill
            and cheap_tests_pass and checked.excludes(threshold)):
        raise AssertionError('packing control failed')
    if checked.cost_bound != 77 * scale + 3:
        raise AssertionError('unexpected independently checked bound')
    return dict(scale=scale, durations=d, costs=costs, target=target,
                horizon=horizon, passengers=passengers, planes=planes,
                query_cost=threshold, price=price,
                checked=asdict(checked), strict_gap=checked.cost_bound - threshold,
                independent_exact_sums=exact_sums, no_exact_fill=no_exact_fill,
                largest_three_landing_sum_below_target=largest_below,
                positivity_cardinality_and_gcd_checks_pass=cheap_tests_pass,
                generation=generation), potentials


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    results = [fixture(scale)[0] for scale in (1, 10**30)]
    output = json.dumps(dict(scope='packing positive control; no factoring exclusion',
                             results=results), indent=2, sort_keys=True)+'\n'
    if args.output:
        args.output.write_text(output)
    print(output, end='')
