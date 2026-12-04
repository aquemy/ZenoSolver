"""Independent literal controls, not timings or a complete factoring experiment."""
import argparse
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
from math import gcd
from pathlib import Path
from random import Random

import factoring_modular_product as method


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def naive_multiply(a,b,n):
    out = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j] = (out[i+j]+x*y) % n
    return out


def naive_remainder(a,b,n):
    a = list(a)
    while len(a) >= len(b):
        v, shift = a[-1], len(a)-len(b)
        for i,c in enumerate(b):
            a[i+shift] = (a[i+shift]-v*c) % n
        a.pop()
    while len(a)>1 and a[-1] == 0:
        a.pop()
    return a or [0]


def literal(p):
    n,m,c,t,r,z,d,clip = (p[k] for k in ('n','m','c','t','r','z','d','clip'))
    value, kept = 1, []
    # Deliberately enumerate physical leaves with no helper or transformed clip.
    for j in range(r):
        x = z+d*((c*j+t) % m)
        if clip is None or clip[0] <= x <= clip[1]:
            value = value*x % n
            kept.append((j,x))
    return value,kept


def run(backend):
    rng = Random(0x4D4F4450524F44)
    counts, statuses, reasons, digest = Counter(),Counter(),Counter(),sha256()
    maxima = Counter()
    def evidence(value):
        digest.update((json.dumps(value,sort_keys=True,separators=(',',':'))+'\n').encode())
    for index in range(240):
        n = (2,4,9,15,35,97)[index % 6]
        a = [rng.randrange(n) for _ in range(1+rng.randrange(20))]
        b = [rng.randrange(n) for _ in range(rng.randrange(1,13))]+[1]
        arithmetic = method._Arithmetic(n,backend,Counter())
        need(arithmetic.multiply(a,b)==naive_multiply(a,b,n),'literal polynomial multiply')
        need(arithmetic.remainder(a,b)==naive_remainder(a,b,n),'literal monic remainder')
        points = [rng.randrange(n) for _ in range(rng.randrange(17))]
        values = [sum(c*pow(x,i,n) for i,c in enumerate(a)) % n for x in points]
        need(arithmetic.evaluate(a,points)==values,'literal multipoint evaluation')
        counts['polynomial_multiplications'] += 1
        counts['monic_remainders'] += 1
        counts['multipoint_problems'] += 1
        counts['evaluation_points'] += len(points)
        evidence((n,a,b,points,values))
    cases=[]
    for m in range(1,13):
        for c in (-m,-1,0,1,m):
            for t in (-m-1,0,m+1):
                for r in (0,1,2,7,16):
                    index=len(cases)
                    n=(2,9,15,35,101)[index%5]
                    z,d=((-8,3),(20,-2),(0,0),(3,0),(2,1))[index%5]
                    clip=(None,[-3,11],[2,max(2,n-1)],[100,101])[index%4]
                    cases.append(dict(n=n,m=m,c=c,t=t,r=r,z=z,d=d,clip=clip))
    for _ in range(700):
        n=rng.choice((2,4,8,9,15,21,35,77,101,221,2**67-1))
        a,b=sorted((rng.randrange(-40,100),rng.randrange(-40,100)))
        cases.append(dict(n=n,m=rng.randrange(1,100),c=rng.randrange(-300,301),
            t=rng.randrange(-500,501),r=rng.randrange(81),z=rng.randrange(-25,40),
            d=rng.randrange(-9,10),clip=None if rng.randrange(3)==0 else [a,b]))
    # Fixed edge cases include prime powers and an actual within-block full-GCD localization.
    cases += [dict(n=9,m=1,c=7,t=-8,r=2,z=3,d=0,clip=[2,8]),
              dict(n=15,m=1,c=0,t=0,r=1,z=0,d=1,clip=None),
              dict(n=35,m=7,c=3,t=-5,r=0,z=2,d=1,clip=None),
              dict(n=2**127-1,m=2**80+7,c=-(2**100+3),t=2**160+1,
                   r=97,z=2**90,d=-1,clip=[2,2**127-2])]
    growing=set(range(len(cases),len(cases)+3))
    cases += [dict(n=1000000007,m=10007,c=1234,t=-789,r=r,z=2,d=1,clip=[5,9000])
              for r in (256,1024,4096)]
    saved=[]
    for index,p in enumerate(cases):
        value,kept=literal(p)
        # Several deliberately unbalanced block sizes exercise exact tails and shapes.
        block_size=None if index in growing else (None,1,3,11,p['r']+1)[index%5]
        result=method.modular_product(**p,block_size=block_size,backend=backend)
        need(result['product']==value and result['retained']==len(kept),'literal selected product')
        need(result['gcd']==gcd(value,p['n']),'literal product GCD')
        need(method.verify_result(result,backend=backend),'alternate-block semantic verifier')
        factor=result['factor']
        if factor is not None:
            need(1<factor<p['n'] and p['n']%factor==0 and gcd(value,factor)==factor,'proper factor')
        if kept and result['localization_domain']:
            need(all(1<x<p['n'] for j,x in kept),'certified physical domain')
            need(result['gcd']==1 or factor is not None,'nonunit proper-domain recovery')
        h=result['block_size']
        if p['r'] and result['coordinate_clip'][0]<=result['coordinate_clip'][1]:
            q=p['r']//h
            need(result['work']['base_residues']==h,'base list size')
            need(result['work']['stored_tree_degree']<=h*(1+(h-1).bit_length()),'tree degree bound')
            need(result['work'].get('canonical_requests',0)<=4*q*(1+h.bit_length()),'request bound')
            need(result['work'].get('localization_indices',0)<=h,'one-block localization bound')
            maxima['base_residues']=max(maxima['base_residues'],h)
            maxima['canonical_requests']=max(maxima['canonical_requests'],result['work'].get('canonical_requests',0))
        counts['modular_product_cases']+=1
        counts['literal_indices']+=p['r']
        counts['retained_literal_leaves']+=len(kept)
        counts['semantic_verifications']+=1
        counts['growing_default_block_cases']+=index in growing
        counts['empty_selected_products']+=not kept
        counts['repeated_selected_leaves']+=len(kept)-len({x for j,x in kept})
        statuses[result['status']]+=1; reasons[result['reason']]+=1
        evidence((p,value,len(kept),result['gcd'],result['status'],factor))
        if index%31==0 or result['reason']=='leaf_gcd':
            saved.append(result)
    need(reasons['leaf_gcd']>0 and reasons['block_gcd']>0 and statuses['unresolved']>0,'branch coverage')
    # Independent checking does not invoke the public generation entry point.
    original=method.modular_product
    method.modular_product=lambda *a,**k: (_ for _ in ()).throw(RuntimeError('generator disabled'))
    try:
        for result in saved:
            need(method.verify_result(result,backend=backend),'generator-disabled checker')
            counts['generator_disabled_checks']+=1
    finally:
        method.modular_product=original
    for original in saved:
        for field,value in (('product',(original['product']+1)%original['inputs']['n']),
            ('gcd',0),('retained',original['retained']+1),('factor',True),
            ('status','prime'),('reason','unverified'),('coordinate_clip',[False,1]),
            ('localization_domain',not original['localization_domain']),('block_size',False),
            ('schema','other'),('work',{'bad':False}),('backend','unknown')):
            changed=deepcopy(original); changed[field]=value
            need(not method.verify_result(changed,backend=backend),'corrupted result accepted: '+field)
            counts['corrupted_results_rejected']+=1
    p=dict(n=35,m=11,c=-7,t=13,r=27,z=2,d=1)
    for field in p:
        for bad in (True,1.0,'1',None):
            args=dict(p);args[field]=bad
            try: method.modular_product(**args,backend=backend)
            except (ValueError,TypeError): counts['malformed_inputs_rejected']+=1
            else: raise RuntimeError('malformed scalar accepted')
    for changes in ({'n':1},{'m':0},{'r':-1},{'block_size':0},{'block_size':True},
                    {'clip':[2,1]},{'clip':[True,3]},{'clip':[1]},{'backend':'unknown'}):
        args=dict(p,backend=backend);args.update(changes)
        try: method.modular_product(**args)
        except (ValueError,TypeError): counts['malformed_inputs_rejected']+=1
        else: raise RuntimeError('malformed parameter accepted')
    return dict(schema='modular_product_controls_v1',status='passed',backend=backend,
        scope='literal arithmetic, clipping, localization and malformed-result controls; no timings or complete factorer',
        seed='0x4D4F4450524F44',counts=dict(sorted(counts.items())),statuses=dict(statuses),
        recovery_reasons=dict(reasons),structural_maxima=dict(maxima),evidence_sha256=digest.hexdigest(),
        source_sha256=sha256(Path(method.__file__).read_bytes()).hexdigest())


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--backend',choices=('python','flint'),default='python')
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    result=run(args.backend)
    text=json.dumps(result,indent=2,sort_keys=True)+'\n'
    if args.output:
        args.output.write_text(text)
    else:
        print(text,end='')


if __name__=='__main__':
    main()
