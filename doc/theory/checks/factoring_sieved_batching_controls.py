"""Independent trial, literal-mask, coverage, accounting and corruption controls.

No timing measurements. The full union kernel's existing controls additionally
exercise signed lines, prime powers, exact-collision removal and padding.
"""
import argparse
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
from math import gcd, isqrt
from pathlib import Path

import factoring_global_batching as shared
import factoring_sieved_batching as sieved
from factoring_symbolic import lattice_for_residue

EXTRA_INPUTS = (27, 45, 81, 105, 225, 315, 385, 1001, 65537, 131071,
                1000003, 1009 * 1013, 1009 * 1511, 7 ** 7, 11 ** 5, 3 * 1000003)


def ensure(condition, message):
    if not condition:
        raise RuntimeError(message)


def oracle(n):
    return next((d for d in range(2, isqrt(n) + 1) if n % d == 0), None)


def literal_indices(n, layer, q):
    a, b, c0, count = layer
    # Test squares modulo Q itself. This differs from the generator's CRT masks.
    squares = {x * x % q for x in range(q)}
    return [k for k in range(count) if ((c0 + 4 * k) ** 2 - 4 * a * b * n) % q in squares]


def check_accounting(n, result):
    work, q = result['work'], result['q']
    ensure(work['small_prime_checks'] == (0 if n % 2 == 0 else 1 if n % 3 == 0 else 2),
           'small-prime accounting differs')
    if result['reason'] in ('even', 'small_prime', 'square'):
        ensure(not result['panels'] and not work['kernel'], 'early path built geometry')
        return
    lattice = lattice_for_residue(n, 2, 1)
    originals, selected = [], []
    admitted = 0
    for row in result['panels']:
        if row['kind'] == 'singleton':
            continue
        a, b = row['normal']
        physical_a = 2 * a - b * lattice.slope
        c0 = 4 * row['lower'] + physical_a + b * lattice.ybase
        layer = (physical_a, b, c0, max(0, row['upper'] - row['lower'] + 1))
        originals.append(layer)
        squares = {x * x % q for x in range(q)}
        for residue in range(q):
            if ((c0 + 4 * residue) ** 2 - 4 * physical_a * b * n) % q in squares:
                admitted += 1
                if residue < layer[3]:
                    selected.append((physical_a, b, c0 + 4 * residue,
                                     len(range(residue, layer[3], q))))
    total = sum(row[3] for row in selected)
    size = isqrt(total - 1) + 1 if total else 0
    wanted = dict(prepared_panels=len(originals), singleton_checks=len(result['panels'])-len(originals),
                  original_layer_groups=len(originals), original_layer_total=sum(r[3] for r in originals),
                  mask_residue_trials=q*len(originals),
                  mask_prime_tests=q*len(originals)*(0 if q == 1 else 1 if q == 3 else 2),
                  admitted_residues=admitted, sieved_groups=len(selected), layer_total=total,
                  baby_length=size, giant_bound=sum((r[3]+size-1)//size for r in selected) if size else 0)
    for key, value in wanted.items():
        ensure(work[key] == value, 'work differs: '+key)
    ensure(work['kernel']['layer_total'] == total and work['kernel']['layer_groups'] == len(selected),
           'kernel input accounting differs')
    ensure(work['used_width_fallback'] == (result['reason'] == 'width_fallback'), 'fallback flag differs')
    if q == 1:
        ensure(selected == [row for row in originals if row[3]], 'Q1 changed nonempty rows')


def run():
    counts, digest = Counter(), sha256()
    negatives, fallbacks, positives, extra_records = {}, {}, {}, []
    inputs = list(range(2, 1025)) + list(EXTRA_INPUTS)
    for n in inputs:
        expected = oracle(n)
        for q in sieved.MODULI:
            result = sieved.factor(n, q)
            ensure(sieved.verify_result(n, result), 'checker rejected result')
            ensure((result['factor'] is None) == (expected is None), 'literal trial oracle disagrees')
            check_accounting(n, result)
            counts['complete_queries'] += 1
            counts['negative_results' if result['factor'] is None else 'positive_results'] += 1
            if result['reason'] == 'complete_prime_exclusion':
                literal = [x for row in result['panels'] for x in range(row['left'], row['right']+1)]
                ensure(literal == list(range(2, isqrt(n)+1)), 'negative cover has a gap')
                counts['literal_negative_covers'] += 1
                if n == 1000003:
                    negatives[q] = result
            if result['reason'] == 'width_fallback':
                counts['actual_width_fallbacks'] += 1
                if n == 65537:
                    fallbacks[q] = result
            if n == 1009*1013:
                positives[q] = result
            if n in EXTRA_INPUTS:
                extra_records.append(dict(n=n, q=q, factor=result['factor'], reason=result['reason'], work=result['work']))
            digest.update(json.dumps([n,q,result],sort_keys=True,separators=(',',':')).encode())
    ensure(len(negatives) == len(fallbacks) == len(positives) == 3, 'missing real negative/fallback/positive case')

    # Completely literal modulo-Q masks, signed/zero coefficients, short rows,
    # composite N divisible by sieve primes, and every retained integer index.
    for n in (7, 11, 35, 49, 77, 105):
        for a in range(-2,3):
            for b in range(-2,3):
                if not (a or b):
                    continue
                for c0 in (-7,0,5):
                    for length in (0,1,2,5,17):
                        layer=(a,b,c0,length)
                        for q in sieved.MODULI:
                            work=Counter()
                            selected=sieved._sieved_layers(n,[layer],q,work)
                            reconstructed=[]
                            for aa,bb,cc,size in selected:
                                ensure((aa,bb)==(a,b) and (cc-c0)%4==0, 'subrow coefficients differ')
                                reconstructed.extend((cc-c0)//4+q*j for j in range(size))
                            ensure(sorted(reconstructed)==literal_indices(n,layer,q), 'literal mask differs')
                            ensure(len(reconstructed)==len(set(reconstructed)), 'duplicate retained level')
                            counts['literal_mask_cases'] += 1
                            digest.update(json.dumps([n,layer,q,selected],separators=(',',':')).encode())

    # Actual factor lines can never be removed, including singular discriminants.
    for n in range(7,256,2):
        for p in range(3,isqrt(n)+1,2):
            if n%p:
                continue
            for a,b in ((-2,1),(0,1),(1,0),(1,1),(3,5)):
                for k in (0,1,4,16):
                    c0=a*p+b*(n//p)-4*k
                    for q in sieved.MODULI:
                        ensure(k in literal_indices(n,(a,b,c0,k+1),q), 'true factor line removed')
                        counts['factor_line_survival_checks'] += 1

    for q in sieved.MODULI:
        good, n = negatives[q], 1000003
        corruptions=[]
        for key,value in (('n',n+2),('schema_version',True),('policy','bad'),('q',True),('q',1.0),('q',5),
                          ('factor',True),('cofactor',1),('cofactor',False),('reason','small_prime'),
                          ('fallback',{}),('panels',())):
            bad=deepcopy(good); bad[key]=value; corruptions.append(bad)
        for action in (lambda x:x['panels'].pop(),lambda x:x['panels'].pop(0),
                       lambda x:x['panels'].reverse(),
                       lambda x:x['panels'].__setitem__(1,x['panels'][0]),
                       lambda x:x['panels'].append(x['panels'][-1])):
            bad=deepcopy(good); action(bad); corruptions.append(bad)
        for key,value in (('left',True),('left',2.0),('right',-1),('right',7.0),('kind','bad'),
                          ('normal',[0,0]),('normal',[2,0]),('normal',[-1,0]),('normal',[True,0]),
                          ('normal',(1,0)),('normal',[1]),('lower',True),('upper',1.0)):
            bad=deepcopy(good);bad['panels'][1][key]=value;corruptions.append(bad)
        for key in ('lower','upper'):
            for delta in (-1,1):
                bad=deepcopy(good);bad['panels'][1][key]+=delta;corruptions.append(bad)
        for bad in corruptions+[None,{},[],dict(n=n,factor=True,cofactor=n)]:
            ensure(not sieved.verify_result(n,bad),'corrupt negative result accepted')
            counts['rejected_negative_corruptions']+=1
        for key,value in (('roots',[]),('n',65539),('factor',2),('closure','peel_two')):
            bad=deepcopy(fallbacks[q]);bad['fallback'][key]=value
            ensure(not sieved.verify_result(65537,bad),'corrupt fallback accepted')
            counts['rejected_fallback_corruptions']+=1
        for key,value in (('factor',1),('factor',1009*1013),('factor',1009.0),('factor',True),
                          ('cofactor',1013.0),('cofactor',1),('cofactor',False)):
            bad=deepcopy(positives[q]);bad[key]=value
            ensure(not sieved.verify_result(1009*1013,bad),'corrupt factor accepted')
            counts['rejected_factor_corruptions']+=1
        small=sieved.factor(17,q)
        bad=deepcopy(small);bad['panels'][-1]['kind']='prime_exclusion'
        ensure(not sieved.verify_result(17,bad),'corrupt singleton accepted')
        counts['rejected_negative_corruptions']+=1
        for nsmall in (2,3,5):
            bad=sieved.factor(nsmall,q);bad['factor']=nsmall;bad['cofactor']=1
            ensure(not sieved.verify_result(nsmall,bad),'N accepted as proper factor')
            counts['rejected_factor_corruptions']+=1
    for value in (None,True,False,-1,0,1,2.0,'2',[],{}):
        try:sieved.factor(value)
        except ValueError:counts['rejected_malformed_inputs']+=1
        else:raise RuntimeError('invalid N accepted')
        ensure(not sieved.verify_result(value,negatives[1]),'checker accepted invalid N')
    for value in (None,True,False,-1,0,2,5,1.0,'3',[],{}):
        try:sieved.factor(101,value)
        except ValueError:counts['rejected_malformed_inputs']+=1
        else:raise RuntimeError('invalid Q accepted')

    def forbidden(*args,**kwargs):raise RuntimeError('checker invoked generation')
    targets=[(sieved,name) for name in ('factor','_sieved_layers','prepare_panel','partition_intervals',
                                      'batch_layer_union','Panel','width_factor')]
    targets += [(shared,name) for name in ('factor','prepare_panel','minimum_width','batch_layer_union')]
    originals=[(module,name,getattr(module,name)) for module,name in targets]
    try:
        for module,name in targets:setattr(module,name,forbidden)
        for q in sieved.MODULI:
            ensure(sieved.verify_result(1000003,negatives[q]),'checker depends on generator')
            ensure(sieved.verify_result(65537,fallbacks[q]),'fallback checker depends on generator')
            ignored=deepcopy(negatives[q]);ignored['work']={'untrusted':True}
            ensure(sieved.verify_result(1000003,ignored),'checker trusts work diagnostics')
            counts['generator_independence_controls']+=3
    finally:
        for module,name,value in originals:setattr(module,name,value)
    return dict(schema_version=1,status='passed',policy=sieved.POLICY,moduli=list(sieved.MODULI),
                small_range=[2,1024],controls=dict(counts),real_fallback_n=65537,
                extra_records=extra_records,evidence_sha256=digest.hexdigest(),timing_claim=False)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--output',type=Path)
    options=parser.parse_args()
    encoded=json.dumps(run(),indent=2,sort_keys=True)+'\n'
    if options.output:options.output.write_text(encoded)
    else:print(encoded,end='')
