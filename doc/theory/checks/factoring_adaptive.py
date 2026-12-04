"""Complete factoring by an adaptive, moment-certified lattice-panel cover.

Every internal node either bisects an x interval or doubles its suffix modulus.
Exact floor moments close empty and collinear candidate sets, even in thick
panels. The complete binary cover has a deterministic N^(1/3) depth budget.
This is a research implementation, with novelty and speedup unestablished.
"""
from pathlib import Path
import sys
from factoring_moments import panel_moments
from factoring_symbolic import (Panel, ResidueLattice, ceil_cuberoot, intersect_line,
                             factor as fixed_factor, oracle, is_integer, require)
from math import gcd, isqrt
from time import perf_counter
from copy import deepcopy
import json


def suffix_lattice(n, modulus, residue):
    assert modulus >= 2 and modulus & (modulus-1) == 0
    assert 0 <= residue < modulus and residue % 2 == 1 and n % 2 == 1
    inverse = pow(residue, -1, modulus)
    other = n*inverse % modulus
    carry = (n-residue*other)//modulus
    return ResidueLattice(modulus, residue, other, -other*inverse % modulus,
                          carry*inverse % modulus)


def make_cell(left, right, modulus=2, residue=1, splits=0, lifts=0):
    return dict(left=left, right=right, modulus=modulus, residue=residue,
                splits=splits, lifts=lifts)


def children(cell, refinement):
    a, b, m, r, d, k = (cell[x] for x in
                        ('left', 'right', 'modulus', 'residue', 'splits', 'lifts'))
    if refinement == 'interval':
        mid = (a+b)//2
        assert a <= mid < b
        return [make_cell(a, mid, m, r, d+1, k),
                make_cell(mid+1, b, m, r, d+1, k)]
    assert refinement == 'modulus'
    return [make_cell(a, b, 2*m, r, d, k+1),
            make_cell(a, b, 2*m, r+m, d, k+1)]


def cell_panel(n, cell):
    return Panel(n, cell['left'], cell['right'],
                 suffix_lattice(n, cell['modulus'], cell['residue']))


def analyze_cell(n, cell):
    """Reusable exact cell solver; rank-2 results ask the caller to refine."""
    node = {'cell': cell}
    if cell['left'] == cell['right']:
        x = cell['left']
        eligible = x % cell['modulus'] == cell['residue']
        found = x if eligible and 1 < x < n and n % x == 0 else None
        node.update(kind='abscissa', factor=found, thin=True, moments=None,
                    candidates=[x] if eligible else [])
        return node
    panel = cell_panel(n, cell)
    moments = panel_moments(panel)
    assert not panel.thin() or moments['rank'] < 2
    node.update(thin=panel.thin(), moments=moments)
    count = moments['count']
    if not count:
        node.update(kind='empty', factor=None, candidates=[])
        return node
    if count == 1:
        point = (moments['Sx'], moments['Sy'])
        assert panel.contains(point)
        candidates = [point[0]] if point[0]*point[1] == n else []
        node.update(kind='singleton', point=point, candidates=candidates)
    elif moments['rank'] == 1:
        node.update(kind='line', candidates=intersect_line(n, moments['line']))
    else:
        assert moments['rank'] == 2
        node.update(kind='unresolved', factor=None, candidates=[])
        return node
    valid = [x for x in node['candidates'] if 1 < x < n and n % x == 0
             and panel.contains((x, n//x))]
    node['factor'] = min(valid) if valid else None
    return node


def factor(n, policy='adaptive', closure='rank', trace=False):
    """Return a factor or a complete negative cover. No factor-pair oracle.

    policy: interval, modulus, alternate, adaptive. The adaptive policy examines
    both refinements and minimizes unresolved-child count, then their total
    latticepoint count. Four preview moment calls per split are a constant
    overhead, and selected children reuse their computed summaries.
    closure='area' is an ablation: it suppresses valid thick rank certificates.
    """
    if not isinstance(n, int) or n < 2:
        raise ValueError('n must be an integer at least two')
    if policy not in ('interval', 'modulus', 'alternate', 'adaptive'):
        raise ValueError('unknown policy')
    if closure not in ('rank', 'area'):
        raise ValueError('unknown closure rule')
    begin = perf_counter()
    radius = ceil_cuberoot(n)
    depth_bound = (radius-1).bit_length()
    stats = dict(n=n, policy=policy, closure=closure, radius=radius,
                 depth_bound=depth_bound, slabs=0, nodes=0, analyses=0,
                 moment_calls=0, interval_splits=0, modulus_lifts=0,
                 empty_leaves=0, singleton_leaves=0, line_leaves=0,
                 abscissa_leaves=0, thick_closed=0, max_depth=0,
                 max_modulus=2, max_count=0, quadratic_candidates=0)
    roots = []
    def done(found, reason):
        assert found is None or 1 < found < n and n % found == 0
        stats['seconds'] = perf_counter()-begin
        return dict(factor=found, cofactor=n//found if found else None,
                    reason=reason, stats=stats, roots=roots if trace else [])
    if n % 2 == 0:
        return done(2 if n > 2 else None, 'even')
    limit = isqrt(n)
    if limit*limit == n:
        return done(limit, 'square')

    def analyze(cell):
        node = analyze_cell(n, cell)
        stats['analyses'] += 1
        if node['moments'] is not None:
            stats['moment_calls'] += 1
            stats['max_count'] = max(stats['max_count'], node['moments']['count'])
        return node

    def closed(node):
        return node['kind'] != 'unresolved' and (closure == 'rank' or node['thin'])

    def score(items):
        remaining = [item for item in items if not closed(item)]
        return len(remaining), sum(item['moments']['count'] for item in remaining)

    def visit(node):
        cell = node['cell']
        depth = cell['splits']+cell['lifts']
        stats['nodes'] += 1
        stats['max_depth'] = max(stats['max_depth'], depth)
        stats['max_modulus'] = max(stats['max_modulus'], cell['modulus'])
        assert depth <= depth_bound
        if closed(node):
            stats[node['kind']+'_leaves'] += 1
            stats['thick_closed'] += not node['thin']
            stats['quadratic_candidates'] += len(node['candidates'])
            return node['factor']
        assert depth < depth_bound
        if policy == 'adaptive':
            int_nodes = [analyze(c) for c in children(cell, 'interval')]
            mod_nodes = [analyze(c) for c in children(cell, 'modulus')]
            if score(mod_nodes) < score(int_nodes):
                refinement, selected = 'modulus', mod_nodes
            else:
                refinement, selected = 'interval', int_nodes
        else:
            refinement = policy if policy != 'alternate' else ('interval' if depth % 2 == 0 else 'modulus')
            selected = [analyze(c) for c in children(cell, refinement)]
        stats['interval_splits' if refinement == 'interval' else 'modulus_lifts'] += 1
        node.update(kind='branch', refinement=refinement)
        if trace:
            node['children'] = selected
        for child in selected:
            found = visit(child)
            if found is not None:
                return found
        return None

    left = 2
    while left <= limit:
        stats['slabs'] += 1
        node = analyze(make_cell(left, min(2*left-1, limit)))
        if trace:
            roots.append(node)
        found = visit(node)
        if found is not None:
            return done(found, 'certified_cover_cell')
        left *= 2
    return done(None, 'exhausted_complete_cover')


def verify_result(n, result):
    """Check factors directly, or recompute all leaf claims and binary coverage.

    Internal-node moments are irrelevant to validity and need not be trusted.
    The checker accepts any finite well-formed choice of the two refinements.
    """
    try:
        require(is_integer(n) and n >= 2 and result['stats']['n'] == n)
        divisor = result['factor']
        if divisor is not None:
            return (is_integer(divisor) and 1 < divisor < n and n % divisor == 0
                    and is_integer(result['cofactor']) and result['cofactor'] == n//divisor)
        require(result['cofactor'] is None)
        if n == 2:
            return result['reason'] == 'even'
        require(n >= 3 and n % 2 and isqrt(n)**2 != n)
        require(result['reason'] == 'exhausted_complete_cover')
        def check_node(node, cell):
            require(node['cell'] == cell)
            if node['kind'] == 'branch':
                require(node['refinement'] in ('interval', 'modulus'))
                require(cell['splits']+cell['lifts'] < (ceil_cuberoot(n)-1).bit_length())
                require(cell['left'] < cell['right'])
                expected = children(cell, node['refinement'])
                require(len(node['children']) == 2)
                return all(check_node(child, c) for child, c in zip(node['children'], expected))
            computed = analyze_cell(n, cell)
            require(computed['kind'] == node['kind'] and computed['factor'] is None)
            if computed['moments'] is not None:
                recorded = dict(node['moments'])
                if recorded['line'] is not None:
                    recorded['line'] = tuple(recorded['line'])
                require(computed['moments'] == recorded)
            require(computed['kind'] != 'unresolved')
            return True
        index, left, limit = 0, 2, isqrt(n)
        while left <= limit:
            require(check_node(result['roots'][index], make_cell(left, min(2*left-1, limit))))
            index += 1
            left *= 2
        return index == len(result['roots'])
    except (AssertionError, KeyError, IndexError, TypeError, ValueError, ZeroDivisionError, RecursionError):
        return False


def factor_all(n, policy='adaptive', trace=False):
    """Complete prime factorization through repeated certified divisor searches.

    A conservative bound is O(log n) times the single-divisor-search bound.
    Prime leaves are backed by complete negative covers when trace=True.
    """
    if not isinstance(n, int) or n < 2:
        raise ValueError('n must be an integer at least two')
    begin, pending, primes, searches = perf_counter(), [n], [], []
    totals = dict(nodes=0, analyses=0, moment_calls=0, searches=0)
    while pending:
        value = pending.pop()
        result = factor(value, policy=policy, trace=trace)
        for key in ('nodes', 'analyses', 'moment_calls'):
            totals[key] += result['stats'][key]
        totals['searches'] += 1
        if trace:
            searches.append(dict(n=value, result=result))
        divisor = result['factor']
        if divisor is None:
            primes.append(value)
        else:
            pending.extend((divisor, value//divisor))
    primes.sort()
    totals.update(seconds=perf_counter()-begin)
    return dict(n=n, prime_factors=primes, stats=totals,
                searches=searches if trace else [])


def verify_factorization(result):
    """Check the recursive split coverage, primality covers, and factor product."""
    try:
        n = result['n']
        require(is_integer(n) and n >= 2)
        pending, primes, index = [n], [], 0
        while pending:
            value = pending.pop()
            search = result['searches'][index]
            index += 1
            require(search['n'] == value and verify_result(value, search['result']))
            divisor = search['result']['factor']
            if divisor is None:
                primes.append(value)
            else:
                pending.extend((divisor, value//divisor))
        return index == len(result['searches']) and sorted(primes) == result['prime_factors']
    except (AssertionError, KeyError, IndexError, TypeError, ValueError, ZeroDivisionError):
        return False


def validate():
    runs = 0
    for n in range(2, 1001):
        expected = oracle(n)
        for policy in ('interval', 'modulus', 'alternate', 'adaptive'):
            result = factor(n, policy, trace=True)
            assert (result['factor'] is None) == (expected is None), (n, policy, result)
            assert verify_result(n, result), (n, policy)
            runs += 1
    # The verifier rejects missing and modified coverage and moment witnesses.
    original = factor(1009, trace=True)
    assert original['factor'] is None and verify_result(1009, original)
    assert verify_result(1009, json.loads(json.dumps(original)))
    bad = deepcopy(original)
    bad['roots'].pop()
    assert not verify_result(1009, bad)
    factorizations = []
    for n in (2, 3, 2**16, 3**9, 101**3, 360360, 101*1009, 1009033297, 4623071, 1009):
        result = factor_all(n, trace=True)
        assert verify_factorization(result)
        assert verify_factorization(json.loads(json.dumps(result)))
        product = 1
        for prime in result['prime_factors']:
            assert oracle(prime) is None
            product *= prime
        assert product == n
        factorizations.append({k: result[k] for k in ('n', 'prime_factors', 'stats')})
    bad = deepcopy(original)
    bad['roots'][0]['cell']['left'] += 1
    assert not verify_result(1009, bad)
    bad = deepcopy(original)
    leaves = list(bad['roots'])
    while leaves:
        node = leaves.pop()
        if node['kind'] == 'branch':
            leaves += node['children']
        elif node['moments'] is not None:
            node['moments']['count'] += 1
            break
    assert not verify_result(1009, bad)
    examples = []
    for n in (1009, 10007, 1000003, 101909, 1009033297, 4623071, 1000000007):
        expected = oracle(n)
        for policy, closure in (('interval', 'rank'), ('modulus', 'rank'),
                                ('adaptive', 'rank'), ('adaptive', 'area')):
            result = factor(n, policy, closure)
            assert (result['factor'] is None) == (expected is None)
            examples.append({k: result[k] for k in ('factor', 'cofactor', 'reason', 'stats')})
    return dict(validation=dict(consecutive_targets='2..1000', policies=4,
                                full_search_and_certificate_controls=runs,
                                certificate_tamper_controls=3,
                                complete_factorization_controls=len(factorizations)),
                examples=examples, factorizations=factorizations)


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int, nargs='?', help='integer to factor completely')
    parser.add_argument('--policy', choices=('adaptive', 'interval', 'modulus', 'alternate'),
                        default='adaptive')
    parser.add_argument('--certificate', type=Path, help='write a complete factorization proof trace')
    parser.add_argument('--verify', type=Path, help='verify a saved factorization trace')
    args = parser.parse_args()
    if args.verify:
        proof = json.loads(args.verify.read_text())
        valid = verify_factorization(proof)
        print(json.dumps({'valid': valid}))
        raise SystemExit(0 if valid else 1)
    if args.n is None:
        parser.error('provide n, or --verify FILE')
    result = factor_all(args.n, policy=args.policy, trace=args.certificate is not None)
    if args.certificate:
        if not verify_factorization(result):
            raise RuntimeError('the generated factorization proof did not verify')
        args.certificate.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: v for k,v in result.items() if k != 'searches'}, indent=2))
