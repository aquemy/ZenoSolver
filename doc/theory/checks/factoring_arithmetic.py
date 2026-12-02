"""Exhaustive checks for arithmetic-local exact-load gadgets.

These checks deliberately do not claim global MZT composition.
"""
from itertools import combinations_with_replacement, product
import json


def exact_multisets(durations, cardinality, target):
    return [a for a in combinations_with_replacement(range(len(durations)), cardinality)
            if sum(durations[i] for i in a) == target]


def check_and():
    options = [('u', 0, 11), ('u', 1, 12),
               ('v', 0, 22), ('v', 1, 23),
               ('z', 0, 46), ('z', 1, 44),
               ('w', 0, 89), ('w', 1, 88), ('dummy', 0, 176)]
    witnesses = exact_multisets([a[2] for a in options], 5, 344)
    decoded = []
    for witness in witnesses:
        choices = [options[i][:2] for i in witness]
        assert len(set(g for g, _ in choices)) == 5
        a = dict(choices)
        assert a['z'] == (a['u'] & a['v'])
        assert a['w'] == (a['u'] ^ a['v'])
        decoded.append({k: a[k] for k in ('u', 'v', 'z', 'w')})
    assert len(decoded) == 4
    return {'durations': [a[2] for a in options], 'landings': 5,
            'load': 344, 'accepted': decoded}


def check_fanout(r):
    # r even makes r+1 landings odd, hence admissible for a single plane.
    assert r > 0 and r % 2 == 0
    durations = [1, 2, 2*r+2, r+2]  # output0, output1, selector0, selector1
    witnesses = exact_multisets(durations, r+1, 3*r+2)
    expected = [tuple([0]*r + [2]), tuple([1]*r + [3])]
    assert sorted(witnesses) == sorted(expected), (r, witnesses)
    return {'copies': r, 'durations': durations, 'landings': r+1,
            'load': 3*r+2, 'accepted_multiplicities':
            [[w.count(i) for i in range(4)] for w in witnesses]}


def check_full_adder(n):
    options = [('a', 0, 11), ('a', 1, 12),
               ('b', 0, 22), ('b', 1, 23),
               ('q', 0, 44), ('q', 1, 45),
               ('r', 0, 90), ('r', 1, 88), ('dummy', 0, 176)]
    witnesses = exact_multisets([a[2] for a in options], 5, 343+n)
    decoded = []
    for witness in witnesses:
        choices = [options[i][:2] for i in witness]
        assert len(set(g for g, _ in choices)) == 5
        a = dict(choices)
        assert a['a'] + a['b'] + a['q'] == n + 2*a['r']
        decoded.append({k: a[k] for k in ('a', 'b', 'q', 'r')})
    assert len(decoded) == 4
    return {'result_bit': n, 'durations': [a[2] for a in options],
            'landings': 5, 'load': 343+n, 'accepted': decoded}


def check_false_prime():
    # Both putative factors are odd, have exactly three bits, and hence are 5 or 7.
    # Interior bits are independently copied into each local AND occurrence.
    z = [[1, 1, 1], [0, 1, 0], [1, 0, 1]]
    local_inputs = {
        (0, 0): (1, 1), (0, 1): (1, 1), (0, 2): (1, 1),
        (1, 0): (0, 1), (1, 1): (1, 1), (1, 2): (0, 1),
        (2, 0): (1, 1), (2, 1): (1, 0), (2, 2): (1, 1),
    }
    for (i, j), (u, v) in local_inputs.items():
        assert z[i][j] == (u & v)
        assert i not in (0, 2) or u == 1
        assert j not in (0, 2) or v == 1
    n = sum(z[i][j] << (i+j) for i in range(3) for j in range(3))
    assert n == 31
    carry = 0
    carries = [carry]
    for k in range(6):
        lhs = carry + sum(z[i][j] for i in range(3) for j in range(3) if i+j == k)
        bit = (n >> k) & 1
        assert (lhs - bit) % 2 == 0
        carry = (lhs - bit) // 2
        carries.append(carry)
    assert carry == 0
    possible_products = sorted({a*b for a, b in product((5, 7), repeat=2)})
    assert n not in possible_products
    return {'number': n, 'product_bits': z, 'local_inputs': {
        str(key): value for key, value in local_inputs.items()},
        'carries': carries, 'true_products': possible_products}


def check_path_attachment():
    """Exact-load witness: correct AND gates bypass two inconsistent copy paths.

    The support-level failure persists even if another mechanism perfectly
    enforces every selected plane's local option and its placement.
    """
    r, fanout_s = 2, 16
    base = 4*r*r*fanout_s + 1
    def small(x, bit):
        return 1 + base*x + base*base*x*x + base**3*bit
    target = (2*fanout_s+1)*small(2*r, 1)
    durations = {}
    groups, eta = {}, {}
    for family in ('A', 'B'):
        for bit in (0, 1):
            durations[f'{family}{bit}'] = small(3, bit)
            durations[f'{family}f{bit}'] = small(4, bit)
        durations[f'{family}leftanchor'] = target - small(3, 0)
        durations[f'{family}rightanchor'] = target - small(3, 1) - 12*small(4, 1)
        groups[f'{family}left'] = [f'{family}0', f'{family}leftanchor']
        groups[f'{family}right'] = [f'{family}1'] + [f'{family}f1']*12 + [f'{family}rightanchor']
        eta[f'{family}left'] = {f'{family}0'}
        eta[f'{family}right'] = {f'{family}1'}
    durations['z0'], durations['z1'], durations['w0'] = 1, 2, 1
    for bit in (0, 1):
        name = f'G{bit}'
        local = [f'A{bit}', f'B{bit}', f'z{bit}', 'w0']
        anchor = name + 'anchor'
        durations[anchor] = target - sum(durations[x] for x in local)
        groups[name] = local + [anchor]
        eta[name] = {f'A{bit}', f'B{bit}'}
        assert (bit & bit) == bit and (bit ^ bit) == 0
    for name, group in groups.items():
        assert sum(durations[x] for x in group) == target
        assert eta[name] <= set(group)
        assert (len(eta[name]) - len(group) - 1) % 2 == 0
    for city in durations:
        assert sum(city in h for h in eta.values()) % 2 == 0
    assert min(durations.values()) > 0
    s, p = sum(map(len, groups.values())), len(groups)
    k = target+1
    costs = {city: k-d for city, d in durations.items()}
    assert min(costs.values()) > 0
    cost = sum(costs[city] for group in groups.values() for city in group)
    assert s == 42 and p == 6 and cost == s*k-p*target
    return {'planes': p, 'landings': s, 'passengers': (s+p)//2,
            'base': base, 'target_load': target, 'makespan': 2*target,
            'cost': cost, 'durations': durations, 'groups': groups,
            'parity_witness': {name: sorted(h) for name, h in eta.items()},
            'both_paths_inconsistent': True,
            'scope': 'Explicit feasible partition invalidates generic fanout attachment, not every modified encoding.'}


if __name__ == '__main__':
    result = {'and': check_and(), 'full_adder': [check_full_adder(n) for n in (0, 1)],
              'fanout': [check_fanout(r) for r in range(2, 42, 2)],
              'spurious_prime': check_false_prime(), 'path_attachment': check_path_attachment()}
    print(json.dumps(result, indent=2))
