"""Independent small partition, coverage, reach and corruption controls."""
import argparse
from copy import deepcopy
from itertools import combinations
import json
from math import gcd, isqrt
from pathlib import Path

from factoring_global_cover import (Oracle, build_context, greedy, normal_row,
                                   plan, row_cost, shortest_path, verify_plan)
from factoring_line_peeling import require


def run():
    counts = dict(inputs=0, verified_covers=0, literal_factor_pairs=0,
                  literal_lattice_points=0, truncations=0, partitions=0,
                  greedy_caps=0, frontier_budgets=0, corruptions=0)
    for n in range(7, 301):
        if gcd(n, 30) != 1:
            continue
        c, oracle = build_context(n), None
        oracle = Oracle(c)
        end = len(c['endpoints'])-1
        edges = {(i, j): oracle.edge(i, j) for i in range(end) for j in range(i+1, end+1)}
        # Independent full partition enumeration, not the DP recurrence.
        candidates = []
        for bits in range(1 << (end-1)):
            cuts = [0]+[i for i in range(1, end) if bits & (1 << (i-1))]+[end]
            candidates.append((sum(edges[i, j]['cost'] for i, j in zip(cuts, cuts[1:])), cuts))
            counts['partitions'] += 1
        optimum = min(cost for cost, unused in candidates)
        require(sum(p['cost'] for p in shortest_path(oracle)) == optimum)
        for i in range(end):
            for j in range(i+1, end+1):
                edge = edges[i, j]
                for inner in ((i+1, j), (i, j-1)):
                    if inner[0] < inner[1]:
                        require(edges[inner]['cost'] <= edge['cost'])
                        counts['truncations'] += 1
                # Literal integer points satisfying physical tangent/chord inequalities.
                left, right = edge['left'], edge['right']
                a, b, start, k = edge['row']
                for x in range(left, right+1):
                    for y in range(max(1, n//right-2), n//left+3):
                        if (x*y-n) % 4 or x % 2 == 0:
                            continue
                        if (left*right*y <= n*(left+right-x)
                            and left*left*y >= n*(2*left-x)
                            and right*right*y >= n*(2*right-x)):
                            v = a*x+b*y-start
                            require(v % 4 == 0 and 0 <= v//4 < k)
                            counts['literal_lattice_points'] += 1
        # Count-optimality of capped greedy, not sum-cost optimality.
        for q in (1, 2, 3, 4, 8):
            permitted = [len(cuts)-1 for cost, cuts in candidates
                         if all(edges[i, j]['cost'] <= q for i, j in zip(cuts, cuts[1:]))]
            chosen = greedy(oracle, q)
            require((chosen is None) == (not permitted))
            if permitted:
                require(len(chosen) == min(permitted))
            counts['greedy_caps'] += 1
        # Budget-frontier recurrence checked against literal partitions of all prefixes.
        frontier = [0]
        for budget in range(1, optimum+1):
            frontier.append(max([frontier[-1]]+[
                oracle.reach(frontier[budget-q], q) if frontier[budget-q] < end else end
                for q in range(1, budget+1)]))
            literal = 0
            for j in range(1, end+1):
                for bits in range(1 << (j-1)):
                    cuts = [0]+[i for i in range(1, j) if bits & (1 << (i-1))]+[j]
                    if sum(edges[i, k]['cost'] for i, k in zip(cuts, cuts[1:])) <= budget:
                        literal = max(literal, j)
            require(frontier[-1] == literal)
            counts['frontier_budgets'] += 1
        for method in ('coarse', 'coalesced', 'exact', 'reach'):
            result = plan(n, method)
            require(verify_plan(n, result))
            counts['verified_covers'] += 1
            for x in range(2, isqrt(n)+1):
                if n % x == 0:
                    y = n//x
                    require(any((a*x+b*y-start) % 12 == 0 and
                                0 <= (a*x+b*y-start)//12 < k
                                for a, b, start, k in result['selected']))
                    counts['literal_factor_pairs'] += 1
        counts['inputs'] += 1
    sample = plan(1009, 'exact')
    mutations = []
    for key, value in [('n', 1013), ('n', 1009.0), ('schema_version', True),
                       ('h', 0), ('proxy', sample['proxy']+1), ('panels', []),
                       ('selected', []), ('rows', [])]:
        bad = deepcopy(sample)
        bad[key] = value
        mutations.append(bad)
    for field in ('left', 'right'):
        bad = deepcopy(sample)
        bad['panels'][0][field] += 1
        mutations.append(bad)
    for index in range(4):
        bad = deepcopy(sample)
        bad['panels'][0]['row'][index] += 1
        mutations.append(bad)
    bad = deepcopy(sample)
    bad['panels'][0]['normal'] = [0, 0]
    mutations.append(bad)
    for bad in mutations:
        require(not verify_plan(1009, bad))
        counts['corruptions'] += 1
    # Actual arithmetic examples invalidate both quadrangle orientations.
    def cost(l, r):
        return row_cost(1009, normal_row(1009, l, r-1, (1, 0)), 2)
    forward = [cost(2, 8), cost(6, 12), cost(2, 12), cost(6, 8)]
    reverse = [cost(2, 12), cost(6, 18), cost(2, 18), cost(6, 12)]
    require(sum(forward[:2]) > sum(forward[2:]))
    require(sum(reverse[:2]) < sum(reverse[2:]))
    return dict(schema_version=1, counts=counts, monge_violation=forward,
                reverse_monge_violation=reverse, status='passed')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    text = json.dumps(run(), indent=2, sort_keys=True)+'\n'
    if args.output:
        args.output.write_text(text)
    else:
        print(text, end='')
