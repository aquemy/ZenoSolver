"""Literal arithmetic and represented-row controls for the sparse baby kernel.

Fixed seed, no timings. Independent long division, Horner evaluation, trial
prime factors and explicit index sets serve as the bounded reference oracles.
"""
import argparse
from collections import Counter
from hashlib import sha256
import itertools
import json
from math import gcd, isqrt
from pathlib import Path
import random
import sys

import factoring_sparse_babies as sparse

SEED = 202612035


def ensure(condition, message):
    if not condition:
        raise RuntimeError(message)


def long_remainder(first, second, n):
    result = list(first)
    while len(result) >= len(second):
        factor, offset = result[-1], len(result)-len(second)
        for index, coefficient in enumerate(second):
            result[offset+index] = (result[offset+index]-factor*coefficient) % n
        result.pop()
    while len(result)>1 and result[-1]==0:
        result.pop()
    return result or [0]


def horner(coefficients, point, n):
    value = 0
    for coefficient in reversed(coefficients):
        value = (value*point+coefficient) % n
    return value


def prime_divisors(n):
    return [p for p in range(2,n) if n%p==0 and all(p%d for d in range(2,isqrt(p)+1))]


def represented(row, exponents):
    unused_a,unused_b,unused_c,count,block,shift = row
    return {q*block+e-shift for q in range((count+shift+block-1)//block) for e in exponents
            if e<block and 0<=q*block+e-shift<count} if count else set()


def literal_prime_hit(n, rows, exponents):
    for p in prime_divisors(n):
        for row in rows:
            a,b,c0,unused_k,unused_t,unused_shift = row
            if any(a*p+b*(n//p)==c0+4*k for k in represented(row,exponents)):
                return True
    return False


WITNESSES = (
    ('duplicate_baby_residue',75,[(-1,-1,-7,7,6,0)],[0,3,4,5]),
    ('separation_gcd',329,[(-1,0,5,8,4,1),(-2,1,-5,0,1,2),(2,0,-4,10,9,1)],[0,3,8]),
    ('separation_difference_gcd',287,[(2,2,-3,10,8,2),(2,-1,1,2,2,2),(-2,1,-2,4,7,2)],[1,3,4,5,6,7]),
    ('separation_localized_gcd',243,[(2,0,6,2,9,2)],[1,4,5,8]),
    ('polynomial_gcd',55,[(-2,1,-9,11,9,0)],[8]),
    ('localized_gcd',35,[(2,0,1,5,2,2),(-1,-2,5,2,2,0)],[1]),
    ('exact_line',133,[(-1,1,4,8,3,0),(1,-1,4,5,2,1),(-1,2,-5,8,3,2)],[0,1]),
    ('padding_collisions',211,[(1,-1,0,2,6,0),(-2,2,8,6,4,2),(1,1,1,6,8,1)],list(range(8))),
    ('wrong_family_collisions',345,[(1,-2,-9,10,1,1),(1,0,-1,9,4,2)],[1]),
)


def run():
    rng, counts, digest = random.Random(SEED), Counter(), sha256()
    def record(value):
        digest.update(json.dumps(value,sort_keys=True,separators=(',',':')).encode())
    for unused in range(2500):
        n=rng.randrange(3,101)
        first=[rng.randrange(n) for _ in range(rng.randrange(1,25))]
        divisor=[rng.randrange(n) for _ in range(rng.randrange(13))]+[1]
        points=[rng.randrange(n) for _ in range(rng.randrange(20))]
        remainder=sparse.monic_remainder(first,divisor,n)
        values=sparse.multipoint_evaluate(first,points,n)
        ensure(remainder==long_remainder(first,divisor,n),'literal long division differs')
        ensure(values==[horner(first,x,n) for x in points],'literal evaluation differs')
        counts['literal_polynomial_remainders']+=1
        counts['literal_multipoint_evaluations']+=1
        counts['literal_evaluation_points']+=len(points)
        record([n,first,divisor,points,remainder,values])

    witnesses=[]
    reason_counts=Counter()
    def check_kernel(n,rows,exponents,alpha=2):
        outcome=sparse.batch_sparse_rows(n,rows,exponents,alpha)
        verified=sparse.verify_sparse_exclusion(n,rows,exponents,alpha)
        ensure(verified==(outcome['status']=='no_prime_factor'),'generator/checker outcome differs')
        if outcome['status']=='factor':
            d=outcome['factor']
            ensure(type(d) is int and 1<d<n and n%d==0,'invalid recovered factor')
        if outcome['status']=='no_prime_factor':
            ensure(not literal_prime_hit(n,rows,exponents),'negative result missed represented prime row')
        work=outcome['work']
        ensure(work['row_groups']==len(rows) and work['baby_exponent_count']==len(exponents),'input accounting differs')
        ensure(work['giant_bound']==sum((row[3]+row[5]+row[4]-1)//row[4] for row in rows if row[3]),
               'giant bound differs')
        ensure(work.get('giant_steps',0)<=work['giant_bound'],'more giants than prescribed')
        ensure(all(type(v) is int and v>=0 for v in work.values()),'malformed work counter')
        counts['literal_kernel_cases']+=1
        reason_counts[outcome['reason'] or outcome['status']]+=1
        record([n,rows,exponents,alpha,outcome])
        return outcome

    # Independent literal prime-row oracle, arbitrary positive block sizes,
    # signed and zero coefficients, prime powers, empty and singleton baby sets.
    for unused in range(2000):
        n=rng.randrange(3,350,2)
        blocks=[rng.randrange(1,10) for _ in range(rng.randrange(1,4))]
        exponents=sorted(rng.sample(range(max(blocks)),rng.randrange(max(blocks)+1)))
        rows=[(rng.choice([-2,-1,1,2]),rng.randrange(-2,3),rng.randrange(-10,11),
               rng.randrange(12),block,rng.randrange(3)) for block in blocks]
        check_kernel(n,rows,exponents)
    for name,n,rows,exponents in WITNESSES:
        outcome=check_kernel(n,rows,exponents)
        ensure(outcome['reason']==name or outcome['work'].get(name,0)>0,'target mechanism not exercised')
        witnesses.append(dict(mechanism=name,n=n,rows=rows,exponents=exponents,outcome=outcome))
        counts['explicit_mechanism_witnesses']+=1
    for n,rows,exponents,alpha in ((21,[(1,1,0,10,3,0)],[0,1],3),
                                  (21,[(1,1,0,10,3,0)],[0,1],0),
                                  (21,[],[],2),(21,[(1,1,0,0,3,2)],[0,1],2),
                                  (21,[(1,1,0,10,3,0)],[],2)):
        check_kernel(n,rows,exponents,alpha)

    # Plant an actual prime-factor row; singleton E prevents a separation
    # obstruction, so the kernel must return some proper factor.
    for p,q in itertools.product((3,5,7,11,13),(3,5,7,11,13)):
        n=p*q
        for a,b in ((-2,1),(0,1),(1,0),(1,1)):
            for block in (1,2,3,7):
                for shift in range(3):
                    k=3
                    e=(k+shift)%block
                    row=(a,b,a*p+b*q-4*k,8,block,shift)
                    ensure(k in represented(row,[e]),'planted coordinate unrepresented')
                    outcome=check_kernel(n,[row],[e])
                    ensure(outcome['status']=='factor','represented prime factor not recovered')
                    counts['planted_prime_row_checks']+=1

    # Finite-mask containment is separate from the kernel's own contract.
    masks=[set(r for r in range(3) if bits>>r&1) for bits in range(1,8)]
    for t3 in (3,6,9):
        for t2 in range(t3,10,3):
            for t1 in range(t2,10,3):
                exponents=sorted([e for e in range(t1) if e%3==1]
                                 +[e for e in range(t2) if e%3==2]
                                 +[e for e in range(t3) if e%3==0])
                ensure(len(exponents)==(t1+t2+t3)//3,'normalized baby size differs')
                for mask in masks:
                    target={1} if len(mask)==1 else {1,2} if len(mask)==2 else {0,1,2}
                    shift=next(c for c in range(3) if {(r+c)%3 for r in mask}==target)
                    block={1:t1,2:t2,3:t3}[len(mask)]
                    for length in range(18):
                        row=(1,1,0,length,block,shift)
                        required={k for k in range(length) if k%3 in mask}
                        actual=represented(row,exponents)
                        ensure(required<=actual,'normalized mixed-family cover omits an allowed residue')
                        counts['normalized_mask_covers']+=1
                        counts['safe_extra_indices']+=len(actual-required)
    for length in range(24):
        for block in range(1,12):
            ensure(represented((1,1,0,length,block,0),list(range(block)))==set(range(length)),
                   'ordinary dense layout differs')
            counts['dense_layout_covers']+=1

    # Verify derivative-based separation against the literal pairwise identity,
    # including composite moduli, repeated values, and noninvertible factors.
    for n in (9,15,21,25,27,35,49,77,101):
        for unused in range(40):
            points=[rng.randrange(n) for _ in range(rng.randrange(1,10))]
            polynomial=[1]
            for point in points:
                product=[0]*(len(polynomial)+1)
                for i,c in enumerate(polynomial):
                    product[i]=(product[i]-point*c)%n
                    product[i+1]=(product[i+1]+c)%n
                polynomial=product
            derivative=[i*polynomial[i]%n for i in range(1,len(polynomial))]
            got=sparse.multipoint_evaluate(derivative,points,n)
            expected=[]
            for i,point in enumerate(points):
                value=1
                for j,other in enumerate(points):
                    if i!=j:value=value*(point-other)%n
                expected.append(value)
            ensure(got==expected,'derivative separation identity differs')
            ensure(all(gcd(v,n)==1 for v in got)==all(gcd(points[i]-points[j],n)==1
                   for i in range(len(points)) for j in range(i)),'separation unit condition differs')
            counts['literal_separation_identities']+=1

    valid=(101,[(1,1,0,7,3,0)],[0,1],2)
    invalid=[]
    for n in (None,True,False,0,1,2,3.0,'3'):
        invalid.append((n,valid[1],valid[2],2))
    for rows in (None,{},'x',[(0,0,0,1,3,0)],[(1,1,0,-1,3,0)],[(1,1,0,1,0,0)],
                 [(1,1,0,1,3,-1)],[(1,1,0,1,3,3)],[(True,1,0,1,3,0)],
                 [(1,1,0,1,3.0,0)],[(1,1,0,1,3,0,0)],[(1,1,0,1)]):
        invalid.append((101,rows,[0,1],2))
    for exponents in (None,{},'x',[0,0],[True],[1.0],[-1],[3]):
        invalid.append((101,valid[1],exponents,2))
    for alpha in (None,True,2.0,-1,101):
        invalid.append((101,valid[1],valid[2],alpha))
    for args in invalid:
        try:sparse.batch_sparse_rows(*args)
        except ValueError:counts['rejected_kernel_inputs']+=1
        else:raise RuntimeError('malformed kernel input accepted')
        ensure(not sparse.verify_sparse_exclusion(*args),'malformed exclusion input accepted')
    arithmetic_invalid=(([],[1],9),([1],[],9),([1],[0],9),([1],[1,0],9),
                        ([1.0],[1],9),([True],[1],9),([9],[1],9),([1],[1],True))
    for args in arithmetic_invalid:
        try:sparse.monic_remainder(*args)
        except ValueError:counts['rejected_arithmetic_inputs']+=1
        else:raise RuntimeError('malformed polynomial input accepted')
    for args in (([1],[True],9),([1],[9],9),([1],None,9),([True],[1],9),([1],[1],True)):
        try:sparse.multipoint_evaluate(*args)
        except ValueError:counts['rejected_arithmetic_inputs']+=1
        else:raise RuntimeError('malformed multipoint input accepted')

    # Deterministic sorting and binary lookup must tolerate adversarial Python
    # integer hashes. These are structural controls, not timing assertions.
    period=sys.hash_info.modulus
    colliding_exponents=[j*period for j in range(8)]
    ensure(len({hash(e) for e in colliding_exponents})==1,'exponent hash construction failed')
    check_kernel(101,[(1,1,0,1,9*period,0)],colliding_exponents)
    counts['adversarial_hash_controls']+=1
    alpha=period+1
    large_n=alpha**12+1
    babies=[alpha**(4*j) for j in range(4)]
    ensure(len({hash(b) for b in babies})==1,'baby-value hash construction failed')
    large=sparse.batch_sparse_rows(large_n,[(1,1,0,1,4,0)],list(range(4)),alpha)
    ensure(large['status']=='factor' and 1<large['factor']<large_n and large_n%large['factor']==0,
           'large colliding-hash separation did not recover factor')
    ensure(not sparse.verify_sparse_exclusion(large_n,[(1,1,0,1,4,0)],list(range(4)),alpha),
           'large colliding-hash separation was accepted as unit')
    counts['adversarial_hash_controls']+=1
    record(['large_hash_collision',large_n,alpha,large])

    negative=(211,WITNESSES[-2][2],WITNESSES[-2][3])
    def forbidden(*args,**kwargs):raise RuntimeError('checker invoked generator flow')
    names=('batch_sparse_rows','_recover','_power','_gcd','_derivative')
    originals={name:getattr(sparse,name) for name in names}
    try:
        for name in names:setattr(sparse,name,forbidden)
        ensure(sparse.verify_sparse_exclusion(*negative),'checker depends on generator flow')
        counts['checker_flow_independence_controls']+=1
    finally:
        for name,value in originals.items():setattr(sparse,name,value)
    return dict(schema_version=1,status='passed',seed=SEED,controls=dict(counts),
                outcome_counts=dict(reason_counts),mechanism_witnesses=witnesses,
                evidence_sha256=digest.hexdigest(),timing_claim=False,
                scope='represented prime-divisor rows only; caller mask coverage is separate')


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--output',type=Path)
    options=parser.parse_args()
    encoded=json.dumps(run(),sort_keys=True,indent=2)+'\n'
    if options.output:options.output.write_text(encoded)
    else:print(encoded,end='')
