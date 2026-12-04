#!/usr/bin/env python3
"""Reproduce the symbolic factoring milestone and search-independent controls."""
import argparse
from copy import deepcopy
import json
from math import prod, isqrt
from pathlib import Path
from random import Random
import subprocess
import sys

import factoring_adaptive as adaptive
import factoring_symbolic as fixed
import factoring_moment_controls as moments
import factoring_independent_controls as physical
from factoring_moments import panel_moments


def stable(value):
    """Remove observations that vary across machines, retaining operation counts."""
    if isinstance(value, dict):
        return {k: stable(v) for k, v in value.items()
                if k not in ('seconds', 'huge_seconds')}
    if isinstance(value, (list, tuple)):
        return [stable(v) for v in value]
    return value


def negative_mutations():
    good = adaptive.factor(1009, trace=True)
    leaves = []
    def walk(node, path):
        if node['kind'] == 'branch':
            for i, child in enumerate(node['children']):
                walk(child, path+['children', i])
        elif node['moments'] is not None:
            leaves.append(path)
    for i, node in enumerate(good['roots']):
        walk(node, ['roots', i])
    def at(value, path):
        for key in path:
            value = value[key]
        return value
    mutations = []
    bad = deepcopy(good); bad['roots'].pop(); mutations.append(bad)
    bad = deepcopy(good); bad['roots'][0]['cell']['residue'] += 2; mutations.append(bad)
    bad = deepcopy(good); bad['roots'].append(deepcopy(bad['roots'][0])); mutations.append(bad)
    for key in ('count', 'Sx', 'Sxy', 'covariance_det'):
        bad = deepcopy(good); at(bad, leaves[0])['moments'][key] += 1; mutations.append(bad)
    bad = deepcopy(good); at(bad, leaves[0])['kind'] = 'unresolved'; mutations.append(bad)
    bad = deepcopy(good); bad['cofactor'] = 7; mutations.append(bad)
    return good, mutations


def independent_controls():
    rng = Random(20261202)
    searches = 0
    for _ in range(120):
        n = rng.randrange(2, 100001)
        # Literal independent divisor loop is used only as a test oracle.
        composite = any(n % d == 0 for d in range(2, isqrt(n)+1))
        result = adaptive.factor(n, policy=rng.choice(('adaptive', 'alternate', 'modulus', 'interval')), trace=True)
        assert (result['factor'] is not None) == composite
        assert adaptive.verify_result(n, json.loads(json.dumps(result)))
        stats = result['stats']
        assert stats['nodes'] <= stats['slabs']*((1 << (stats['depth_bound']+1))-1)
        assert stats['analyses'] <= 4*stats['nodes']+stats['slabs']
        searches += 1
    complete = 0
    for _ in range(30):
        expected = sorted(rng.choices((2,3,5,7,11,13,17,19), k=rng.randrange(1,6)))
        result = adaptive.factor_all(prod(expected), trace=True)
        assert result['prime_factors'] == expected
        assert adaptive.verify_factorization(json.loads(json.dumps(result)))
        complete += 1
    good, mutations = negative_mutations()
    assert adaptive.verify_result(1009, good)
    assert all(not adaptive.verify_result(1009, bad) for bad in mutations)
    factor_result = adaptive.factor(21, trace=True)
    bad = deepcopy(factor_result); bad['cofactor'] += 1
    assert not adaptive.verify_result(21, bad)
    full = adaptive.factor_all(4623071, trace=True)
    assert full['prime_factors'] == [1291, 3581]
    assert adaptive.verify_factorization(full)
    bad = deepcopy(full); bad['prime_factors'][0] = 1293
    assert not adaptive.verify_factorization(bad)
    # Verifier rejection must survive Python's removal of assert statements.
    probe = '''import json,sys
import factoring_adaptive as a
from factoring_search_check import negative_mutations
good,bad=negative_mutations()
if not a.verify_result(1009,good) or any(a.verify_result(1009,b) for b in bad):
    raise SystemExit(1)
r=a.factor(21,trace=True);r['cofactor']+=1
if a.verify_result(21,r):raise SystemExit(2)
print(json.dumps({'negative_mutations':len(bad),'wrong_cofactor':1}))
'''
    process = subprocess.run([sys.executable, '-O', '-c', probe], cwd=Path(__file__).parent,
                             text=True, capture_output=True, check=True)
    optimized = json.loads(process.stdout)
    return dict(seeded_search_controls=searches, seeded_full_factorizations=complete,
                negative_certificate_mutations=len(mutations), other_mutations=2,
                optimized_interpreter_rejections=optimized)


def witnesses():
    records = []
    for n, left, right, modulus, residue in ((347,8,15,2,1), (4623071,1024,2047,64,11)):
        cell = adaptive.make_cell(left, right, modulus, residue)
        panel = adaptive.cell_panel(n, cell)
        result = adaptive.analyze_cell(n, cell)
        points = [panel.lattice.point(u,v) for u in range(panel.lo, panel.hi+1)
                  for v in range(panel.vertical(u)[0], panel.vertical(u)[1]+1)]
        assert not panel.thin() and result['moments']['rank'] == 1 and len(points) >= 3
        assert result['moments'] == panel_moments(panel)
        A,B,C = result['moments']['line']
        assert all(A*x+B*y == C for x,y in points)
        records.append(dict(n=n, cell=cell, points=points, moments=result['moments'],
                            factor=result['factor'], candidates=result['candidates'],
                            area_to_half_determinant=[n*(right-left)**3,
                                                     modulus**3*left*right*(left+right)]))
    assert records[0]['factor'] is None and records[1]['factor'] == 1291
    return records


def larger_factorization():
    n = 1000036000099
    result = adaptive.factor_all(n)
    assert prod(result['prime_factors']) == n
    assert all(not any(p % d == 0 for d in range(2, isqrt(p)+1))
               for p in result['prime_factors'])
    baseline = fixed.factor(n)
    assert baseline['factor'] and n % baseline['factor'] == 0
    return dict(adaptive=result, fixed_baseline=baseline)


def run():
    baseline = fixed.validate()
    for example in baseline['examples']:
        example.pop('panels', None)
    return stable(dict(floor_moments=moments.main(), fixed_baseline=baseline,
                       adaptive=adaptive.validate(), independent=independent_controls(),
                       physical_coordinate_oracle=physical.main(),
                       witnesses=witnesses(), larger_factorization=larger_factorization()))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path,
                        default=Path(__file__).with_name('factoring_search_results.json'))
    args = parser.parse_args()
    result = run()
    args.output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: result[k] for k in ('independent','witnesses')}, indent=2))
