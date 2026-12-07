#!/usr/bin/env python3
"""Construct and exhaustively check the candidate MZT equality-path gadget.

This is a mathematical checker, not a replacement implementation of ZenoSolver.
It tests scalar local sums at r=2 and all unordered local-option populations r=2..6.
"""
from dataclasses import dataclass
from itertools import combinations_with_replacement
import json


@dataclass(frozen=True)
class City:
    name: str
    duration: int


def construct(r):
    assert r >= 2
    s = 2*r*r + 3*r + 2
    radix = 4*r*r*s + 1
    def small_duration(x, bit):
        return 1 + radix*x + radix**2*x*x + radix**3*bit
    small = {}
    for x in range(2, 2*r+1):
        for bit in (0, 1):
            small[(x, bit)] = City(f"small:{x}:{bit}", small_duration(x, bit))
    maximum_small = small_duration(2*r, 1)
    horizon = (2*s+1)*maximum_small
    options = []
    for i in range(1, r+1):
        m = 2 if i == 1 else 4*r+6 if i == r else 2*r+3
        for bit in (0, 1):
            items = []
            if i > 1:
                items.append(small[(2*i-1, bit)])
            if i < r:
                items.append(small[(2*i+1, bit)])
            items += [small[(2*i, bit)]]*(m-1-len(items))
            residual = sum(city.duration for city in items)
            anchor = City(f"anchor:{i}:{bit}", horizon-residual)
            options.append(dict(i=i, bit=bit, m=m, h=m-1, residual=residual,
                                anchor=anchor, items=tuple(items)+(anchor,)))
    assert len({o['anchor'].duration for o in options}) == 2*r
    assert all(o['anchor'].duration > horizon//2 for o in options)
    assert s*maximum_small < horizon
    return dict(r=r, p=r, t=(r+1)**2, s=s, radix=radix, T=horizon,
                K=horizon+1, C=s*(horizon+1)-r*horizon,
                n=len(small)+len(options), small=small, options=options)


def scalar_local_check_two(gadget):
    """All multisets of at most s small cities, without moment pruning."""
    cities = list(gadget['small'].values())
    wanted = {o['residual']: o for o in gadget['options']}
    found = {value: [] for value in wanted}
    leaves = 0
    def visit(j, remaining, total, counts):
        nonlocal leaves
        if j == len(cities):
            leaves += 1
            if total in wanted:
                found[total].append(tuple(counts))
            return
        for count in range(remaining+1):
            visit(j+1, remaining-count, total+count*cities[j].duration,
                  counts+[count])
    visit(0, gadget['s'], 0, [])
    for residual, matches in found.items():
        expected = tuple(wanted[residual]['items'].count(city) for city in cities)
        assert matches == [expected], (residual, matches, expected)
    return leaves


def moment_local_check(gadget):
    """Exhaust every integer multiset satisfying the decoded local moments."""
    r = gadget['r']
    for option in gadget['options']:
        i, h = option['i'], option['h']
        target_first = (1 if i == 1 else -1 if i == r else 0)
        target_square = (1 if i in (1, r) else 2)
        possible = [(x, (x-2*i)**2) for x in range(2, 2*r+1) if x != 2*i]
        solutions = []
        def visit(j, count, first, square, values):
            if j == len(possible):
                if count <= h and first == target_first and square == target_square:
                    solutions.append(tuple(sorted(values + [2*i]*(h-count))))
                return
            x, weight = possible[j]
            upper = min(h-count, (target_square-square)//weight)
            for copies in range(upper+1):
                visit(j+1, count+copies, first+copies*(x-2*i),
                      square+copies*weight, values+[x]*copies)
        visit(0, 0, 0, 0, [])
        expected = tuple(sorted(int(c.name.split(':')[1]) for c in option['items']
                                if c.name.startswith('small:')))
        assert solutions == [expected], (r, i, solutions, expected)
        # Digit sums have no carries for ANY <=s small items.
        assert gadget['s']*(2*r)**2 < gadget['radix']
        assert sum(c.duration for c in option['items']) == gadget['T']


def admissible_by_linear_algebra(options):
    """Direct GF(2) solution of Definition 2.1's plane/city parity equations."""
    names = sorted({c.name for o in options for c in o['items']})
    city_id = {name: len(options)+j for j, name in enumerate(names)}
    basis = {}
    for k, option in enumerate(options):
        for name in {c.name for c in option['items']}:
            vector = (1 << k) ^ (1 << city_id[name])
            while vector:
                pivot = vector.bit_length()-1
                if pivot in basis:
                    vector ^= basis[pivot]
                else:
                    basis[pivot] = vector
                    break
    target = sum(1 << k for k, o in enumerate(options) if o['m'] % 2 == 0)
    while target:
        pivot = target.bit_length()-1
        if pivot not in basis:
            return False
        target ^= basis[pivot]
    return True


def global_check(gadget):
    feasible = []
    populations = 0
    cardinality_matches = 0
    for indexes in combinations_with_replacement(range(2*gadget['r']), gadget['r']):
        populations += 1
        options = [gadget['options'][j] for j in indexes]
        if sum(o['m'] for o in options) != gadget['s']:
            continue
        cardinality_matches += 1
        if admissible_by_linear_algebra(options):
            feasible.append(tuple((o['i'], o['bit']) for o in options))
    expected = [tuple((i, bit) for i in range(1, gadget['r']+1)) for bit in (0, 1)]
    assert sorted(feasible) == sorted(expected), (gadget['r'], feasible)
    return dict(populations=populations, cardinality_matches=cardinality_matches,
                feasible_partitions=feasible)


def main():
    records = []
    for r in range(2, 7):
        gadget = construct(r)
        moment_local_check(gadget)
        record = {key: gadget[key] for key in ('r','n','p','t','s','radix','T','K','C')}
        record['local_options'] = 2*r
        if r == 2:
            record['raw_scalar_multisets_checked'] = scalar_local_check_two(gadget)
        record.update(global_check(gadget))
        records.append(record)
    print(json.dumps(records, indent=2))


if __name__ == '__main__':
    main()
