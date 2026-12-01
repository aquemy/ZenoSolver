#!/usr/bin/env python3
"""Small independent checks for factoring-consistency.md; standard library only.

python3 factoring_consistency.py [--solver /path/to/factoring_consistency_driver]
The optional adapter uses the unchanged zeno_core library. Large moment gadgets
are checked separately by factoring_chain.py, without a dense time-indexed DP.
"""
import argparse
import itertools as it
import json
import random
import subprocess


def admissible_literal(groups):
    """Definition 2.1: enumerate every possible parity matrix, row by row."""
    options = []
    for group in groups:
        support = sorted(set(group))
        row_options = []
        for size in range(len(support) + 1):
            if size % 2 == (len(group) + 1) % 2:
                row_options.extend(frozenset(x) for x in it.combinations(support, size))
        options.append(row_options)
    for rows in it.product(*options):
        odd_cities = frozenset()
        for row in rows:
            odd_cities = odd_cities.symmetric_difference(row)
        if not odd_cities:
            return True
    return False


def admissible_components(groups):
    unseen = set(range(len(groups)))
    while unseen:
        todo = [unseen.pop()]
        even_count = 0
        while todo:
            i = todo.pop()
            even_count += len(groups[i]) % 2 == 0
            neighbors = {j for j in unseen if set(groups[i]).intersection(groups[j])}
            unseen -= neighbors
            todo.extend(neighbors)
        if even_count % 2:
            return False
    return True


def front_literal(durations, costs, p, s):
    options = [g for size in range(1, s - p + 2)
               for g in it.combinations_with_replacement(range(len(durations)), size)]
    points = set()
    for groups in it.combinations_with_replacement(options, p):
        if sum(map(len, groups)) != s or not admissible_literal(groups):
            continue
        makespan = 2 * max(sum(durations[i] for i in g) for g in groups)
        cost = sum(costs[i] for g in groups for i in g)
        points.add((makespan, cost))
    front, best_cost = [], float('inf')
    for makespan, cost in sorted(points):
        if cost < best_cost:
            front.append((makespan, cost))
            best_cost = cost
    return front


def parity_checks():
    checked = 0
    # Includes zero-size groups: an isolated empty even group must be rejected.
    options = [g for size in range(4) for g in it.combinations_with_replacement(range(3), size)]
    for p in range(1, 4):
        for groups in it.combinations_with_replacement(options, p):
            assert admissible_literal(groups) == admissible_components(groups), groups
            checked += 1
    return checked


def copy_checks():
    durations = [4, 7, 5, 6]
    exact_pairs = [g for g in it.combinations_with_replacement(range(4), 2)
                   if sum(durations[i] for i in g) == 11]
    assert exact_pairs == [(0, 1), (2, 3)]
    truth = {}
    for bits in it.product(range(2), repeat=2):
        groups = [exact_pairs[b] for b in bits]
        actual = admissible_literal(groups)
        assert actual == (bits[0] == bits[1])
        truth[''.join(map(str, bits))] = actual
    mixed = [exact_pairs[b] for b in [0, 0, 1, 1]]
    assert admissible_literal(mixed)
    return {'durations': durations, 'p': 2, 't': 3, 'target_load': 11,
            'costs': [4, 1, 3, 2], 'cost_bound': 10, 'truth_table': truth,
            'four_plane_counterexample': {'bits': [0, 0, 1, 1], 'p': 4, 't': 6,
                                          'admissible': True}}


def port_collision_check():
    # A={0,3}, B={1,2}; equal sums of durations, opposite changes in arbitrary costs.
    durations, costs = [1, 2, 3, 4, 10], [7, 1, 5, 2, 3]
    intended = (0, 1, 2, 3, 4)
    substitutes = [(1, 1, 2, 2, 4), (0, 0, 3, 3, 4)]
    load = sum(durations[i] for i in intended)
    base_cost = sum(costs[i] for i in intended)
    for group in substitutes:
        assert len(group) == len(intended)
        assert sum(durations[i] for i in group) == load
        assert admissible_literal([group])
    substitute_costs = [sum(costs[i] for i in g) for g in substitutes]
    assert min(substitute_costs) <= base_cost
    return {'durations': durations, 'costs': costs, 'intended': intended,
            'substitutes': substitutes, 'load': load, 'intended_cost': base_cost,
            'substitute_costs': substitute_costs}


def solver_checks(driver):
    rng = random.Random(20261201)
    cases = [(2, 3, [4, 7, 5, 6], [4, 1, 3, 2])]
    for _ in range(40):
        p = rng.randint(1, 3)
        t = rng.randint(p, 3)
        n = rng.randint(1, 3)
        durations = [rng.randint(1, 7) for _ in range(n)]
        costs = [1 + max(durations) - x for x in durations]
        cases.append((p, t, durations, costs))
    process = subprocess.Popen([driver], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                               text=True)
    comparisons = []
    try:
        for p, t, durations, costs in cases:
            values = [p, t, len(durations), *durations, *costs]
            process.stdin.write(' '.join(map(str, values)) + '\n')
            process.stdin.flush()
            count = int(process.stdout.readline())
            actual = [tuple(map(int, process.stdout.readline().split())) for _ in range(count)]
            expected = front_literal(durations, costs, p, 2*t-p)
            assert actual == expected, (values, actual, expected)
            # Exact-fill identity checked at every tiny candidate T, including impossible ones.
            s, k = 2*t-p, max(durations)+1
            if costs == [k-d for d in durations]:
                for target in range(1, s*max(durations)+1):
                    decision = any(m <= 2*target and c <= s*k-p*target for m, c in actual)
                    possible = [g for size in range(1, s-p+2)
                                for g in it.combinations_with_replacement(range(len(durations)), size)
                                if sum(durations[i] for i in g) == target]
                    exact = any(sum(map(len, groups)) == s and admissible_literal(groups)
                                for groups in it.combinations_with_replacement(possible, p))
                    assert decision == exact, (values, target)
            comparisons.append({'p': p, 't': t, 'durations': durations, 'costs': costs,
                                'front': actual})
        process.stdin.close()
        assert process.wait(timeout=10) == 0
    finally:
        if process.poll() is None:
            process.kill()
            process.wait()
    return {'seed': 20261201, 'case_count': len(cases), 'cases': comparisons}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--solver')
    args = parser.parse_args()
    result = {'parity_partitions': parity_checks(), 'copy': copy_checks(),
              'one_plane_collision': port_collision_check()}
    result['cpp_solver'] = solver_checks(args.solver) if args.solver else {'status': 'not run'}
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
