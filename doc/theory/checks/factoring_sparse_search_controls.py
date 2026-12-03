"""Focused complete-search controls, literal mask coverage and negative-proof checks.

Deterministic and untimed. Kernel/layout controls separately cover their larger
signed coefficient grids. All checks remain active under python -O.
"""
import argparse
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path

import factoring_sparse_search as search
from factoring_symbolic import lattice_for_residue


def ensure(ok, message):
    if not ok:
        raise RuntimeError(message)


def oracle(n):
    return next((d for d in range(2, isqrt(n)+1) if n % d == 0), None)


def literal_layout(n, result, counts):
    if result['layout'] is None:
        return
    lattice = lattice_for_residue(n, 2, 1)
    layers = []
    for row in result['panels']:
        if row['kind'] == 'singleton':
            continue
        a, b = row['normal']
        aa = 2*a-b*lattice.slope
        layers.append((aa, b, 4*row['lower']+aa+b*lattice.ybase,
                       max(0, row['upper']-row['lower']+1)))
    rows, exponents = search._checked_layout(n, layers, result['layout'], result['policy'])
    work = result['work']
    ensure(sum(r[3] for r in layers) == work['layer_total'], 'original level accounting')
    ensure(len(layers) == work['prepared_panels'], 'panel accounting')
    if result['policy'] == 'split_hyperbola':
        wanted = []
        for a,b,c,k in layers:
            for residue in range(3):
                admissible = any((x*y-n)%3 == 0 and (a*x+b*y-c-4*residue)%3 == 0
                                 for x in (1,2) for y in (1,2))
                if admissible and residue < k:
                    wanted.append((a,b,c+4*residue,len(range(residue,k,3))))
        ensure(rows == wanted, 'split literal residue coverage')
        total = sum(r[3] for r in rows)
        babies = isqrt(total-1)+1 if total else 0
        giants = sum((r[3]+babies-1)//babies for r in rows) if babies else 0
        ensure(total == work['retained_layer_total'], 'retained accounting')
        counts['literal_split_levels'] += total
    else:
        babies, giants = len(exponents), 0
        for a,b,c,k,t,shift in rows:
            giant_count = (k+shift+t-1)//t
            giants += giant_count
            represented = {j*t+e-shift for j in range(giant_count) for e in exponents
                           if e<t and 0<=j*t+e-shift<k}
            required = {level for level in range(k)
                        if result['layout']['kind'] == 'dense' or
                        any((x*y-n)%3 == 0 and (a*x+b*y-c-4*level)%3 == 0
                            for x in (1,2) for y in (1,2))}
            ensure(required <= represented, 'missing literal masked level')
            counts['literal_retained_levels'] += len(required)
            counts['literal_represented_levels'] += len(represented)
        ensure(len(set(exponents)) == babies, 'repeated exponent')
    ensure((babies,giants,babies+giants) ==
           (work['baby_length'],work['giant_bound'],work['list_size']), 'list accounting')
    ensure(work['used_width_fallback'] == (result['reason']=='width_fallback'), 'fallback flag')
    counts['literal_layout_checks'] += 1


def run():
    counts, digest = Counter(), sha256()
    records, negatives, positives, actual_fallbacks = [], {}, {}, []
    inputs = list(range(2,130)) + [257,1009,4093,65537,1000003,1009*1013,1001]
    for n in inputs:
        for policy in search.POLICIES:
            result = search.factor(n,policy)
            ensure(search.verify_result(n,result), 'valid result rejected')
            ensure((result['factor'] is None) == (oracle(n) is None), 'trial oracle differs')
            literal_layout(n,result,counts)
            counts['complete_queries'] += 1
            counts['negative_results' if result['factor'] is None else 'positive_results'] += 1
            if n == 1000003:
                ensure(result['reason']=='complete_prime_exclusion','negative fixture unresolved')
                negatives[policy]=result
            if n == 1009*1013:
                positives[policy]=result
            if result['reason']=='width_fallback':
                actual_fallbacks.append((n,result))
                counts['actual_width_fallbacks'] += 1
            if n >= 257:
                records.append(dict(n=n,policy=policy,reason=result['reason'],factor=result['factor'],
                                    layout=result['layout'],work=result['work']))
            digest.update(json.dumps([n,policy,result],sort_keys=True,separators=(',',':')).encode())
    ensure(len(actual_fallbacks)>=2,'missing real unresolved fallback')

    def reject(n,bad,category='rejected_negative_corruptions'):
        ensure(not search.verify_result(n,bad),'malformed certificate accepted: '+repr(bad)[:200])
        counts[category] += 1

    for policy,good in negatives.items():
        for key,value in [('schema_version',True),('schema_version',2),('n',1000005),('kind','bad'),
                          ('policy','unknown'),('cofactor',1),('factor',True),('reason','square'),
                          ('panels',()),('fallback',{}),('work',None)]:
            bad=deepcopy(good);bad[key]=value;reject(1000003,bad)
        for key in good:
            bad=deepcopy(good);del bad[key];reject(1000003,bad)
        for action in (lambda x:x['panels'].pop(),lambda x:x['panels'].reverse(),
                       lambda x:x['panels'].__setitem__(1,x['panels'][0])):
            bad=deepcopy(good);action(bad);reject(1000003,bad)
        for key,value in [('left',True),('right',0),('kind','bad'),('normal',[0,0]),
                          ('normal',[2,0]),('normal',[True,0]),('normal',(1,0)),
                          ('lower',True),('upper',1.0)]:
            bad=deepcopy(good);bad['panels'][1][key]=value;reject(1000003,bad)
        for key in ('lower','upper'):
            bad=deepcopy(good);bad['panels'][1][key]+=1;reject(1000003,bad)
        for metadata in (None,{},dict(kind='unknown',block=None,thresholds=None),
                         dict(good['layout'],extra=0)):
            bad=deepcopy(good);bad['layout']=metadata;reject(1000003,bad)
        if policy=='dense':
            for block in (0,-1,True,1.0,10**20):
                bad=deepcopy(good);bad['layout']['block']=block;reject(1000003,bad)
            bad=deepcopy(good);bad['layout']['thresholds']=[3,3,3];reject(1000003,bad)
        if policy=='hyperbola':
            ensure(good['layout']['kind']=='sparse','sparse negative fixture missing')
            for thresholds in ((3,24,24),[],[3,24],[True,24,24],[-3,24,24],[3,25,27],
                               [24,3,24],[3,24,10**20]):
                bad=deepcopy(good);bad['layout']['thresholds']=thresholds;reject(1000003,bad)
            bad=deepcopy(good);bad['layout']['block']=3;reject(1000003,bad)
        if policy=='split_hyperbola':
            bad=deepcopy(good);bad['layout']['block']=3;reject(1000003,bad)
        for key,value in [('factor',1),('factor',1009*1013),('factor',True),('factor',1009.0),
                          ('cofactor',1),('cofactor',False),('cofactor',1013.0)]:
            bad=deepcopy(positives[policy]);bad[key]=value
            reject(1009*1013,bad,'rejected_factor_corruptions')
        bad=deepcopy(positives[policy]);bad['factor']=None;bad['cofactor']=None
        bad['reason']='complete_prime_exclusion';reject(1009*1013,bad)
    for bad in (None,{},[],True):
        reject(1000003,bad)
    for n,result in actual_fallbacks:
        for key,value in [('roots',[]),('n',n+2),('factor',2),('closure','peel_two')]:
            bad=deepcopy(result);bad['fallback'][key]=value
            reject(n,bad,'rejected_fallback_corruptions')
        bad=deepcopy(result);bad['fallback']=None;reject(n,bad,'rejected_fallback_corruptions')

    for value in (None,True,False,-1,0,1,2.0,'2',[],{}):
        try:search.factor(value)
        except ValueError:counts['rejected_malformed_inputs'] += 1
        else:raise RuntimeError('invalid N accepted')
        ensure(not search.verify_result(value,negatives['dense']),'checker accepted invalid N')
    for value in (None,True,False,1,1.0,'unknown',[],{}):
        try:search.factor(101,value)
        except ValueError:counts['rejected_malformed_inputs'] += 1
        else:raise RuntimeError('invalid policy accepted')

    # Checker must not call generation, candidate optimization, or kernel search.
    disabled=('choose_layout','normalize_masks','partition_intervals','prepare_panel',
              'batch_sparse_rows','batch_layer_union')
    saved={name:getattr(search,name) for name in disabled}
    def forbidden(*args,**kwargs):
        raise RuntimeError('generator called during negative verification')
    try:
        for name in disabled:setattr(search,name,forbidden)
        for good in negatives.values():
            ensure(search.verify_result(1000003,good),'generator-independent checker failed')
            counts['generator_independent_negatives'] += 1
        for n,good in actual_fallbacks:
            ensure(search.verify_result(n,good),'independent fallback verification failed')
            counts['generator_independent_negatives'] += 1
    finally:
        for name,method in saved.items():setattr(search,name,method)

    # Force unresolved outcomes without altering geometry or the width52 solver.
    saved={name:getattr(search,name) for name in ('batch_sparse_rows','batch_layer_union')}
    def unresolved(*args,**kwargs):
        return dict(status='unresolved',factor=None,reason='control',work={'control_unresolved':1})
    try:
        for name in saved:setattr(search,name,unresolved)
        for n in (1009,1009*1013):
            for policy in search.POLICIES:
                result=search.factor(n,policy)
                ensure(result['reason']=='width_fallback' and result['work']['used_width_fallback'],
                       'unresolved did not invoke complete fallback')
                ensure(search.verify_result(n,result),'forced fallback rejected')
                ensure((result['factor'] is None)==(oracle(n) is None),'fallback trial differs')
                ensure(result['work']['kernel']=={'control_unresolved':1} and result['work']['fallback'],
                       'fallback dropped attempted or completed work')
                counts['forced_width_fallbacks'] += 1
    finally:
        for name,method in saved.items():setattr(search,name,method)
    return dict(schema_version=1,status='pass',scope='untimed sparse complete-search controls',
                counts=dict(sorted(counts.items())),evidence_sha256=digest.hexdigest(),
                selected_records=records)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    result=run()
    text=json.dumps(result,sort_keys=True,indent=2)+'\n'
    if args.output:args.output.write_text(text)
    else:print(text,end='')
