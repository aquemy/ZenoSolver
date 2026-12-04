"""Exact multiplication-prefix relations and their distinguishability.

No claim of a lower bound for arbitrary factoring algorithms is made.
This audits a particular exact interface for sequential product constraints.
"""
from random import Random
import json


def relation(n, k, a):
    m = 1 << k
    inv_a = pow(a, -1, m)
    b = (n*inv_a) % m
    c = (a*b) // m
    slope = (-b*inv_a) % m
    intercept = (((n//m) - c)*inv_a) % m
    return b, slope, intercept


def carry_at_boundary(a, b, k):
    low_convolution = sum(((a >> i)&1)*((b >> j)&1)*(1 << (i+j))
                          for i in range(k) for j in range(k) if i+j < k)
    return low_convolution >> k


def verify_relations(n, k, exhaustive=False):
    m = 1 << k
    states = [(a, *relation(n, k, a)) for a in range(1, m, 2)]
    slopes = {slope for _, _, slope, _ in states}
    relations = {(slope, intercept) for _, _, slope, intercept in states}
    assert len(states) == (1 << (k-1))
    assert len(slopes) == (1 << max(0, k-3))
    assert len(relations) >= len(slopes)
    checked = 0
    rng = Random(20261202 + n + k)
    for a, b, slope, intercept in states:
        assert (a*b-n) % m == 0
        assert 0 <= carry_at_boundary(a, b, k) < k
        choices = range(m) if exhaustive else {0, 1, m-1, rng.randrange(m)}
        for upper_a in choices:
            upper_b = (slope*upper_a+intercept) % m
            assert ((a+m*upper_a)*(b+m*upper_b)-n) % (m*m) == 0
            # All other upper_b choices are invalid; test them all on small k.
            if exhaustive:
                good = [candidate for candidate in range(m)
                        if ((a+m*upper_a)*(b+m*candidate)-n) % (m*m) == 0]
                assert good == [upper_b]
            checked += 1
    return {'n': n, 'k': k, 'valid_prefix_pairs': len(states),
            'distinct_slopes': len(slopes), 'distinct_relations': len(relations),
            'checked_extensions': checked, 'all_upper_b_checked': exhaustive}


def carry_collision():
    n, k = 31, 3
    examples = [(1, 7), (3, 5)]
    result = []
    for a, b in examples:
        assert a*b % (1 << k) == n % (1 << k)
        carry = carry_at_boundary(a, b, k)
        assert carry == 0
        result.append({'a': a, 'b': b, 'carry': carry,
                       'next_zero_zero_valid': a*b % (1 << (k+1)) == n % (1 << (k+1)),
                       'relation': relation(n, k, a)[1:]})
    assert [x['next_zero_zero_valid'] for x in result] == [False, True]
    return result


def main():
    records = []
    for k in range(1, 5):
        for n in (1, 3, 15, 31, 101909):
            records.append(verify_relations(n, k, exhaustive=True))
    rng = Random(20261202)
    for k in range(5, 13):
        for n in (31, 101909, rng.randrange(1 << (4*k)) | 1):
            records.append(verify_relations(n, k))
    output = {'records': records, 'carry_collision': carry_collision(),
              'summary': {'instances': len(records),
                          'checked_extensions': sum(r['checked_extensions'] for r in records),
                          'max_prefix_bits': max(r['k'] for r in records)}}
    print(json.dumps(output, indent=2))


if __name__ == '__main__':
    main()
