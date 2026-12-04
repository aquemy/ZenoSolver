"""Deterministic integer-query equivalence and complete-cover controls.

No timers and no fresh experimental cohort are used. The original Fraction
query is an independent arithmetic oracle for the new integer formula.
"""
import argparse
from copy import deepcopy
import hashlib
import json
from math import gcd, isqrt
from pathlib import Path
from random import Random

from factoring_global_cover import (Oracle, build_context, greedy, normal_row,
                                   plan, row_cost, verify_plan)
from factoring_global_cover_fast import (FastOracle, _adaptive_caps,
                                        fast_normal_row, fast_plan)
from factoring_line_peeling import require


def run():
    rng, digest = Random(202612041701), hashlib.sha256()
    counts = dict(integer_rows=0, singleton_rows=0, signed_rows=0,
                  large_rows=0, edge_pairs=0, repeated_edges=0,
                  fixed_plans=0, adaptive_plans=0, adaptive_reconstructions=0,
                  literal_factor_pairs=0, corruptions=0, malformed=0)

    def record(value):
        digest.update(json.dumps(value, separators=(',', ':')).encode())
        digest.update(b'\n')

    # Old control numbers plus deliberately large preparation-only integers.
    numbers = (7, 11, 49, 77, 101, 1009, 10007, 65537, 1000003,
               (1 << 64)+13, (1 << 128)+51)
    normals = ((1, 0), (-1, 0), (0, 1), (0, -1), (1, -2), (-2, 1),
               (7, -11), (-17, -29), (1 << 65, -(1 << 64)+1))
    for n in numbers:
        xmax = isqrt(n)
        intervals = [(1, 1), (2, 2), (2, xmax), (xmax, xmax)]
        for unused in range(35):
            left = rng.randrange(1, xmax+1)
            right = rng.randrange(left, xmax+1)
            intervals.append((left, right))
        local_normals = list(normals)
        for unused in range(15):
            a, b = rng.randrange(-1000, 1001), rng.randrange(-1000, 1001)
            if a or b:
                local_normals.append((a, b))
        for left, right in intervals:
            for normal in local_normals:
                expected = normal_row(n, left, right, normal)
                actual = fast_normal_row(n, left, right, normal)
                require(actual == expected, 'integer projection mismatch')
                counts['integer_rows'] += 1
                counts['singleton_rows'] += left == right
                counts['signed_rows'] += min(normal) < 0
                counts['large_rows'] += n.bit_length() > 64
                record((n, left, right, normal, actual))

    small = [n for n in range(7, 301) if gcd(n, 30) == 1]
    targets = [1009, 10007, 10403, 65537, 1000003, 1000033,
               (1 << 64)+13, (1 << 128)+51]
    for n in small+targets:
        context = build_context(n)
        old, new = Oracle(context), FastOracle(context)
        end = len(context['endpoints'])-1
        if n <= 1009:
            pairs = [(i, j) for i in range(end) for j in range(i+1, end+1)]
        else:
            pairs = [(0, end), (0, 1), (end-1, end)]
            for unused in range(24):
                i = rng.randrange(end)
                pairs.append((i, rng.randrange(i+1, end+1)))
        for i, j in pairs:
            require(new.edge(i, j) == old.edge(i, j), 'selected edge mismatch')
            counts['edge_pairs'] += 1
        for i, j in pairs[:3]:
            require(new.edge(i, j) == old.edge(i, j))
            counts['repeated_edges'] += 1
        require(new.work == old.work, 'original edge counters changed')
        require(new.fast_work['integer_projection_queries'] == new.work['direction_evaluations'])
        require(new.fast_work['interval_setups'] == new.work['interval_evaluations'])
        original, fixed = plan(n, 'reach'), fast_plan(n, adaptive=False)
        normalized = deepcopy(fixed)
        del normalized['work']['fast']
        require(normalized == original, 'fixed-policy record changed')
        require(verify_plan(n, fixed))
        counts['fixed_plans'] += 1
        adaptive = fast_plan(n, adaptive=True)
        require(verify_plan(n, adaptive))
        require(adaptive['proxy'] <= plan(n, 'coarse')['proxy'])
        counts['adaptive_plans'] += 1
        # Reconstruct adaptive policy with the old rational Oracle, including
        # the paid initial whole-edge request and identical cache behavior.
        reference = Oracle(context)
        whole = reference.edge(0, end)['cost']
        caps = [1 << j for j in range(whole.bit_length())]
        if caps[-1] != whole:
            caps.append(whole)
        require(caps == _adaptive_caps(whole))
        choices, trials = [context['coarse']], []
        for cap in caps:
            candidate = greedy(reference, cap)
            trials.append(dict(budget=cap, feasible=candidate is not None))
            if candidate is not None:
                choices.append(candidate)
        expected = min(choices, key=lambda ps: sum(row_cost(n, p['row'], context['h']) for p in ps))
        require(adaptive['panels'] == expected and adaptive['trials'] == trials)
        require(adaptive['work']['oracle'] == dict(reference.work))
        counts['adaptive_reconstructions'] += 1
        if n <= 1009:
            for x in range(2, isqrt(n)+1):
                if n % x == 0:
                    y = n//x
                    for result in (fixed, adaptive):
                        require(any((a*x+b*y-c) % 12 == 0 and
                                    0 <= (a*x+b*y-c)//12 < k
                                    for a, b, c, k in result['selected']))
                        counts['literal_factor_pairs'] += 1
        record((n, fixed, adaptive))

    sample = fast_plan(1009, adaptive=True)
    for field in ('h', 'proxy', 'giants'):
        broken = deepcopy(sample)
        broken[field] += 1
        require(not verify_plan(1009, broken))
        counts['corruptions'] += 1
    broken = deepcopy(sample)
    broken['panels'][0]['row'][2] += 4
    require(not verify_plan(1009, broken))
    counts['corruptions'] += 1
    malformed = [lambda: fast_plan(1009, adaptive=1),
                 lambda: fast_plan(9), lambda: fast_plan(True),
                 lambda: fast_normal_row(1009, 0, 2, (1, 0)),
                 lambda: fast_normal_row(1009, 3, 2, (1, 0)),
                 lambda: fast_normal_row(1009, 2, 3, (0, 0)),
                 lambda: fast_normal_row(1009, 2, 3, (True, 1)),
                 lambda: fast_normal_row(1010, 2, 3, (1, 0))]
    for attempt in malformed:
        try:
            attempt()
        except ValueError:
            counts['malformed'] += 1
        else:
            require(False, 'malformed input accepted')
    return dict(schema_version=1, status='passed', counts=counts,
                evidence_sha256=digest.hexdigest(),
                fixed_policy='exact records equal after removing only work.fast',
                large_input_bits=max(n.bit_length() for n in numbers))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = json.dumps(run(), indent=2, sort_keys=True)+'\n'
    if args.output:
        args.output.write_text(result)
    else:
        print(result, end='')
