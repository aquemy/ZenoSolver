"""Independent exact controls for coordinate-screen preparation and completion."""
import argparse
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path

import factoring_screened_search as search
import factoring_sparse_search as original
from factoring_global_batching import partition_intervals, prepare_panel
from factoring_progressive_batching import _checked_layer
from factoring_symbolic import Panel, lattice_for_residue


def ensure(condition, message):
    if not condition:
        raise RuntimeError(message)


def oracle(n):
    return next((d for d in range(2, isqrt(n)+1) if n % d == 0), None)


def without_geometry(result):
    answer=deepcopy(result)
    del answer['work']['geometry']
    return answer


def geometry():
    return dict(width_gauss_steps=0,width_direction_tests=0,screen_tests=0,screen_passes=0)


def literal_preparation(n, prepared, counts):
    if prepared['terminal']:
        ensure(prepared['selected']==[] and prepared['layout'] is None, 'terminal arithmetic prepared')
        return
    intervals=list(partition_intervals(n,'dyadic'))
    ensure(len(prepared['panels'])==len(intervals), 'preparation omitted a panel')
    lattice=lattice_for_residue(n,2,1)
    layers=[]
    for row,(left,right) in zip(prepared['panels'],intervals):
        layer=_checked_layer(n,lattice,row,left,right)
        if layer is not None:
            layers.append(layer)
            counts['independently_checked_rows']+=1
    ensure(layers==prepared['layers'], 'physical layers differ from independent reconstruction')
    selected=[]
    for a,b,c0,count in layers:
        for residue in range(3):
            allowed=any((x*y-n)%3==0 and (a*x+b*y-c0-4*residue)%3==0
                        for x in (1,2) for y in (1,2))
            if allowed and residue<count:
                selected.append((a,b,c0+4*residue,1+(count-1-residue)//3))
    ensure(selected==prepared['selected'], 'literal split row order or length differs')
    counts['literal_mask_preparations']+=1


def run():
    counts,digest=Counter(),sha256()
    # Arbitrary physical intervals near the exact screen threshold, not only
    # panels reached after the factorer's prechecks.
    for left in range(2,17):
        for width in range(1,9):
            right=left+width
            threshold=Fraction(2*left*right*(left+right),width)
            middle=threshold.numerator//threshold.denominator
            for n in sorted({max(3,middle+delta)|1 for delta in (-3,-1,0,1,3)}):
                lattice=lattice_for_residue(n,2,1)
                expected=prepare_panel(Panel(n,left,right,lattice),'width',geometry())
                for screen in (False,True):
                    work=geometry()
                    observed=search._prepare_interval(n,left,right,lattice,work,screen)
                    ensure(observed==expected, 'screen changed exact descriptor or physical layer')
                    passes=screen and n*width>2*left*right*(left+right)
                    ensure(work['screen_tests']==int(screen) and work['screen_passes']==int(passes),
                           'screen accounting differs')
                    if passes:
                        ensure(not work['width_gauss_steps'] and not work['width_direction_tests'],
                               'screen did not bypass exact geometry')
                    else:
                        ensure(work['width_gauss_steps']>0 and work['width_direction_tests']>0,
                               'unscreened interval skipped original geometry')
                    counts['threshold_interval_comparisons']+=1
                    digest.update(repr((n,left,right,screen,observed,work)).encode())

    # Equality does not prove uniqueness and must call the original routine.
    for n,expected_pass in ((313,False),(315,False),(317,True)):
        lattice=lattice_for_residue(n,2,1)
        work=geometry()
        row,layer=search._prepare_interval(n,5,9,lattice,work,True)
        ensure(bool(work['screen_passes'])==expected_pass, 'strict boundary changed')
        ensure(bool(work['width_gauss_steps'])!=expected_pass, 'equality used direct shortcut')
        counts['strict_equality_boundaries']+=1

    negatives,positives,fallbacks,records={},{},[],[]
    inputs=list(range(2,1025))+[1009,4093,65537,1000003,1009*1013,101*1009,127*1009,2147483647]
    for n in inputs:
        incumbent=original.factor(n,'split_hyperbola')
        expected=oracle(n)
        for screen in (False,True):
            prepared=search.prepare(n,screen)
            literal_preparation(n,prepared,counts)
            result=search.factor(n,screen)
            ensure(search.verify_result(n,result),'valid complete outcome rejected')
            ensure((result['factor'] is None)==(expected is None),'trial factor oracle differs')
            ensure(without_geometry(result)==without_geometry(incumbent),
                   'screen changed a non-geometry result field or counter')
            work=result['work']['geometry']
            if screen:
                ensure(work['screen_tests']==result['work']['prepared_panels'], 'missing panel screen')
                ensure(result['work']['prepared_panels']-work['screen_passes']<=2,
                       'more than two ordinary width preparations remain')
                for key in ('width_gauss_steps','width_direction_tests'):
                    ensure(work[key]<=incumbent['work']['geometry'][key], 'geometry work increased')
            else:
                ensure(work['screen_tests']==work['screen_passes']==0,'disabled screen ran')
                ensure({k:work[k] for k in ('width_gauss_steps','width_direction_tests')}
                       ==incumbent['work']['geometry'],'unscreened geometry differs')
            counts['complete_queries']+=1
            counts['negative_results' if result['factor'] is None else 'positive_results']+=1
            counts['screen_passes']+=work['screen_passes']
            if result['reason']=='width_fallback':
                fallbacks.append((n,result))
                counts['actual_width_fallbacks']+=1
            if n==1000003:negatives[screen]=result
            if n==1009*1013:positives[screen]=result
            if n>1024:
                records.append(dict(n=n,screen=screen,reason=result['reason'],factor=result['factor'],work=result['work']))
            digest.update(json.dumps([n,screen,result],sort_keys=True,separators=(',',':')).encode())
    ensure(len(fallbacks)==2,'missing real order-failure width52 fallback')

    # Large coordinates exercise integer-only preparation without executing a
    # large arithmetic search or using a performance cohort.
    for exponent in (12,16,24,32,64,128):
        n=2**exponent+1
        plain=search.prepare(n,False)
        screened=search.prepare(n,True)
        ensure(without_geometry(plain)==without_geometry(screened),'large exact preparation changed')
        literal_preparation(n,screened,counts)
        if not screened['terminal']:
            ensure(screened['work']['prepared_panels']-screened['work']['geometry']['screen_passes']<=2,
                   'large panel count bound failed')
        counts['large_preparation_pairs']+=1
        digest.update(json.dumps([n,screened],sort_keys=True,separators=(',',':')).encode())

    def reject(n,bad,category='rejected_negative_corruptions'):
        ensure(not search.verify_result(n,bad),'corrupt outcome accepted')
        counts[category]+=1

    for screen,good in negatives.items():
        for key,value in [('schema_version',True),('schema_version',2),('n',1000003.0),('kind','bad'),
                          ('policy','dense'),('cofactor',1),('factor',True),('reason','square'),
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
        for value in (None,{},dict(kind='bad',block=None,thresholds=None),
                      dict(kind='split',block=1,thresholds=None)):
            bad=deepcopy(good);bad['layout']=value;reject(1000003,bad)
        for key,value in [('factor',1),('factor',1009*1013),('factor',True),('factor',1009.0),
                          ('cofactor',1),('cofactor',False),('cofactor',1013.0)]:
            bad=deepcopy(positives[screen]);bad[key]=value
            reject(1009*1013,bad,'rejected_factor_corruptions')
        bad=deepcopy(positives[screen]);bad['factor']=None;bad['cofactor']=None
        bad['reason']='complete_prime_exclusion';reject(1009*1013,bad)
    for n,good in fallbacks:
        for key,value in [('roots',[]),('n',n+2),('factor',2),('closure','peel_two')]:
            bad=deepcopy(good);bad['fallback'][key]=value
            reject(n,bad,'rejected_fallback_corruptions')
        bad=deepcopy(good);bad['fallback']=None;reject(n,bad,'rejected_fallback_corruptions')
    for bad in (None,{},[],True):reject(1000003,bad)
    for bad in (None,True,False,-1,0,1,2.0,'2',[],{}):
        for method in (search.factor,search.prepare):
            try:method(bad)
            except ValueError:counts['rejected_malformed_inputs']+=1
            else:raise RuntimeError('invalid N accepted')
        ensure(not search.verify_result(bad,negatives[True]),'invalid checker N accepted')
    for bad in (None,0,1,1.0,'true',[],{}):
        for method in (search.factor,search.prepare):
            try:method(101,bad)
            except ValueError:counts['rejected_malformed_inputs']+=1
            else:raise RuntimeError('invalid screen flag accepted')
    for key in ('preparation','kernel'):
        for value in (0,True,False,[],{}):
            try:search.factor(101,**{key:value})
            except ValueError:counts['rejected_malformed_inputs']+=1
            else:raise RuntimeError('noncallable backend accepted')

    def forbidden(*args,**kwargs):
        raise RuntimeError('forbidden generation invoked')
    # A successful screen must bypass both the Panel constructor and exact
    # original preparation, not just discard their answers.
    saved={name:getattr(search,name) for name in ('Panel','prepare_panel')}
    try:
        for name in saved:setattr(search,name,forbidden)
        work=geometry()
        row,layer=search._prepare_interval(77,2,3,lattice_for_residue(77,2,1),work,True)
        ensure(row['normal']==[1,0] and layer==(2,0,6,1),'direct screen row wrong')
        counts['construction_bypass_checks']+=1
    finally:
        for name,method in saved.items():setattr(search,name,method)
    # Callback interfaces preserve the exact orchestration and canonical arguments.
    for screen in (False,True):
        calls=[]
        def preparation(n,flag):
            calls.append(('prepare',n,flag))
            return search.prepare(n,flag)
        def kernel(n,rows,step,alpha):
            calls.append(('kernel',n,step,alpha))
            return search.batch_layer_union(n,rows,step=step,alpha=alpha)
        result=search.factor(1009*1013,screen,preparation=preparation,kernel=kernel)
        ensure(result==positives[screen] and calls==[('prepare',1009*1013,screen),
               ('kernel',1009*1013,12,2)],'callback contract differs')
        terminal=search.factor(15,screen,preparation=preparation,kernel=forbidden)
        ensure(terminal['factor']==3,'terminal preparation called kernel')
        counts['backend_injection_checks']+=2
        def unresolved(*args,**kwargs):
            return dict(status='unresolved',factor=None,reason='control',work={'control_unresolved':1})
        for n in (1009,1009*1013):
            forced=search.factor(n,screen,kernel=unresolved)
            ensure(forced['reason']=='width_fallback' and search.verify_result(n,forced),
                   'unresolved backend did not preserve complete fallback')
            ensure(forced['work']['kernel']=={'control_unresolved':1} and forced['work']['fallback'],
                   'forced fallback discarded attempted work')
            counts['forced_width_fallbacks']+=1

    disabled=('factor','prepare','_prepare_interval','prepare_panel','Panel','_split_layers',
              'batch_layer_union','width_factor')
    saved={name:getattr(search,name) for name in disabled}
    try:
        for name in disabled:setattr(search,name,forbidden)
        for good in list(negatives.values())+list(positives.values()):
            ensure(search.verify_result(good['n'],good),'generator-independent verification failed')
            counts['generator_independent_checks']+=1
        for n,good in fallbacks:
            ensure(search.verify_result(n,good),'generator-independent fallback check failed')
            counts['generator_independent_checks']+=1
    finally:
        for name,method in saved.items():setattr(search,name,method)
    return dict(schema_version=1,status='pass',scope='untimed exact screened-preparation and complete-search controls',
                counts=dict(sorted(counts.items())),evidence_sha256=digest.hexdigest(),selected_records=records)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    result=run()
    text=json.dumps(result,sort_keys=True,indent=2)+'\n'
    if args.output:args.output.write_text(text)
    else:print(text,end='')
