#!/usr/bin/env python3
"""Fixed bounded relation protocol, literal controls, and optional local timings."""
import argparse
from dataclasses import asdict, replace
from hashlib import sha256
from itertools import product
import json
from math import gcd, isqrt, prod
from pathlib import Path
import platform
from random import Random
from statistics import median
from time import perf_counter

from factoring_relations import Problem, Relation, search, recover, verify_relation, check_square_witness

METHODS = ('cartesian', 'residue', 'range')
DEVELOPMENT = (899, 1517, 3127, 10403)
EVALUATION = (1333, 2501, 4891, 11663)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def reject(call):
    try:
        call()
    except ValueError:
        return
    raise RuntimeError('malformed object accepted')


def literal(problem):
    """Full vectors, no split, inverse, hashing, sorting, or endpoint formulas."""
    result = []
    for exponents in product(range(-problem.exponent_bound, problem.exponent_bound+1),
                             repeat=len(problem.primes)):
        u = prod(p**e for p, e in zip(problem.primes, exponents) if e > 0)
        v = prod(p**(-e) for p, e in zip(problem.primes, exponents) if e < 0)
        r = u-problem.number*v
        if r and r % problem.modulus == 0 and abs(r)//problem.modulus <= problem.cofactor_limit:
            result.append(Relation(u, v, r, exponents))
    return tuple(result)


def exhaustive_controls():
    rng = Random(20261203)
    cases = comparisons = assignments = 0
    for _ in range(100):
        primes = tuple((2,3,7,11)[:rng.randrange(5)])
        candidates = [n for n in (13,17,19,23,29,31,49,77,91,143,187,209)
                      if all(gcd(n,p)==1 for p in (*primes,5))]
        problem = Problem(rng.choice(candidates), primes, rng.randrange(3),
                          ((5,rng.randrange(1,3)),) if rng.randrange(2) else (),
                          rng.randrange(51))
        oracle = literal(problem)
        assignments += (2*problem.exponent_bound+1)**len(primes)
        for method in METHODS:
            observed, _ = search(problem, method)
            require(observed == oracle, f'{method}: literal mismatch')
            for row in observed:
                verify_relation(problem,row)
            recovered = recover(problem, observed)
            for witness in recovered['witnesses']:
                check_square_witness(problem.number,witness['x'],witness['y'],witness['factor'])
            comparisons += 1
        cases += 1
    return dict(seed=20261203,problems=cases,method_comparisons=comparisons,
                full_exponent_assignments=assignments)


def corruption_controls():
    problem = Problem(15,(7,11,19),2,((2,4),),16)
    row = Relation(361,7,256,(-1,0,2))
    verify_relation(problem,row)
    bad = [replace(row,u=True),replace(row,v=8),replace(row,residual=0),
           replace(row,residual=255),replace(row,exponents=(-1,0,True)),
           replace(row,exponents=(-1,0,3)),replace(row,exponents=[-1,0,2]),
           replace(row,exponents=(0,2))]
    for item in bad:
        reject(lambda item=item:verify_relation(problem,item))
    malformed = [replace(problem,number=True),replace(problem,primes=(7,7)),
                 replace(problem,primes=(7,9)),replace(problem,primes=(3,7)),
                 replace(problem,modulus_factors=((7,1),)),
                 replace(problem,modulus_factors=((2,False),)),
                 replace(problem,exponent_bound=-1),replace(problem,cofactor_limit=True),
                 replace(problem,modulus_factors=((2,1),(2,2)))]
    for item in malformed:
        reject(lambda item=item:search(item))
    bad_squares = [(15,4,1,True),(15,4,2,3),(15,4,1,15),(15,-1,1,3)]
    for item in bad_squares:
        reject(lambda item=item:check_square_witness(*item))
    return dict(corrupt_relations_rejected=len(bad),malformed_problems_rejected=len(malformed),
                corrupt_square_witnesses_rejected=len(bad_squares))


def dominance_controls():
    first = Problem(143,(2,3,7),2,((5,1),),256)
    a,b = Relation(7,4,-565,(-2,0,1)),Relation(7,9,-1280,(0,-2,1))
    for row in (a,b): verify_relation(first,row)
    ra,rb = recover(first,(a,)),recover(first,(b,))
    require(ra['work']['smooth_relations']==0 and rb['work']['smooth_relations']==1,
            'smooth completion counterexample changed')
    second = Problem(209,(2,3,7),4,((5,1),),125)
    c,d = Relation(49,1,-160,(0,0,2)),Relation(3969,16,625,(-4,4,2))
    rc,rd = recover(second,(c,)),recover(second,(d,))
    require(rc['factors']==[] and rd['factors']==[11,19], 'prefix factor counterexample changed')
    third = Problem(15,(7,11,19),2,((2,4),),16)
    e,f = Relation(121,7,16,(-1,2,0)),Relation(361,7,256,(-1,0,2))
    re,rf = recover(third,(e,)),recover(third,(f,))
    require(re['factors']==[] and rf['factors']==[3,5], 'same parity counterexample changed')
    # Two negative residuals cancel their signs. Neither product is a square;
    # even exponent differences suffice, and provenance indexes the input rows.
    fourth = Problem(15,(2,7,13),1,(),104)
    rows = (Relation(13,7,-92,(0,-1,1)), Relation(1,7,-104,(0,-1,0)),
            Relation(13,1,-2,(0,0,1)))
    signed = recover(fourth,rows)
    require(signed['factors']==[3,5] and all(
        w['relation_indices']==(1,2) and (w['x'],w['y'])==(1,4)
        for w in signed['witnesses']), 'signed-difference provenance changed')
    # A fixed ratio radius either admits an invalid point or loses valid ones.
    pairs=((32,1),(67,2),(131,4))
    exact=[abs(u-35*v)<=3 for u,v in pairs]
    broad=[abs(u-35*v)<=3*v for u,v in pairs]
    narrow=[4*abs(u-35*v)<=3*v for u,v in pairs]
    require(exact==[True,True,False] and broad==[True,True,True] and narrow==[False,False,False],
            'varying-denominator control changed')
    return dict(smoothness=dict(number=143,q=5,prefix_a=(1,4),prefix_b=(1,9),
                    common_future=(7,1),a=asdict(a),b=asdict(b)),
                prefix_factor=dict(number=209,q=5,prefix_a=(1,1),prefix_b=(81,16),
                    common_future=(49,1),a=asdict(c),b=asdict(d),b_factors=rd['factors']),
                same_parity=dict(number=15,q=16,a=asdict(e),b=asdict(f),
                    a_factors=re['factors'],b_factors=rf['factors']),
                signed_differences=dict(number=15,relations=[asdict(r) for r in rows],
                    factors=signed['factors'],witnesses=signed['witnesses']),
                ratio_window=dict(number=35,q=3,limit=3,right_pairs=pairs,
                    exact_accepts=exact,broad_accepts=broad,narrow_accepts=narrow))


def dependency_controls():
    """Literal products/square roots over every subset; no parity elimination."""
    rng = Random(20261204)
    cases = subsets = positive = 0
    for n in (15,21,35,77,143,209):
        active = tuple(p for p in (2,3,5,7,11,13,17,19) if n % p)[:4]
        problem = Problem(n,active,1,(),300)
        smooth = []
        for row in literal(problem):
            remaining = abs(row.residual)
            for p in problem.factor_base:
                while remaining % p == 0:
                    remaining //= p
            if remaining == 1:
                smooth.append(row)
        for _ in range(10):
            chosen = tuple(rng.sample(smooth,min(len(smooth),8)))
            possible = False
            for mask in range(1,1 << len(chosen)):
                selected = [row for i,row in enumerate(chosen) if mask >> i & 1]
                u = prod(row.u for row in selected)
                r = prod(row.residual for row in selected)
                value = u*r
                subsets += 1
                if value < 0:
                    continue
                root = isqrt(value)
                if root*root != value:
                    continue
                possible |= any(1 < gcd(u+sign*root,n) < n for sign in (-1,1))
            observed = bool(recover(problem,chosen)['factors'])
            require(observed==possible,'kernel basis missed available factor')
            cases += 1
            positive += possible
    return dict(seed=20261204,collections=cases,subsets_checked=subsets,
                factor_producing_collections=positive)


def cohort():
    for split,numbers in (('development',DEVELOPMENT),('evaluation',EVALUATION)):
        for n,q_power,k in product(numbers,(1,2),(16,64,256)):
            yield split,'primary',Problem(n,(2,3,7,11,13,17),2,((5,q_power),),k)
    for n,q_power in product((899,3127,1333,4891),(1,2)):
        split = 'development' if n in DEVELOPMENT else 'evaluation'
        yield split,'scaling',Problem(n,(2,3,7,11,13,17,19,23),2,((5,q_power),),64)


def evaluate(problem,method):
    rows, work = search(problem,method)
    recovery = recover(problem,rows)
    return rows,work,recovery


def records():
    result = []
    for split,kind,problem in cohort():
        methods = {}
        expected = recovery = None
        for method in METHODS:
            rows,work,checked = evaluate(problem,method)
            if expected is None:
                expected,recovery = rows,checked
            require(rows==expected and checked==recovery,'matched method disagreement')
            methods[method] = work
        representative = {}
        for w in recovery['witnesses']:
            representative.setdefault(w['factor'],w)
        digest = sha256(json.dumps([asdict(r) for r in expected],sort_keys=True).encode()).hexdigest()
        result.append(dict(split=split,kind=kind,problem=asdict(problem),q=problem.modulus,
                           relations_sha256=digest,methods=methods,recovery_work=recovery['work'],
                           factors=recovery['factors'],representative_witnesses=list(representative.values())))
    return result


def summary(rows):
    result = {}
    for split in ('development','evaluation'):
        subset=[r for r in rows if r['split']==split]
        result[split]=dict(queries=len(subset),factor_producing_queries=sum(bool(r['factors']) for r in subset),
            bounded_relations=sum(r['recovery_work']['relations_checked'] for r in subset),
            smooth_relations=sum(r['recovery_work']['smooth_relations'] for r in subset),
            residual_evaluations={m:sum(r['methods'][m]['residual_evaluations'] for r in subset) for m in METHODS},
            range_denominator_groups=sum(r['methods']['range']['denominator_groups_visited'] for r in subset),
            range_search_comparisons=sum(r['methods']['range']['search_comparisons'] for r in subset),
            range_sort_comparisons=sum(r['methods']['range']['sorting_comparisons'] for r in subset))
    return result


def timings():
    specs=list(cohort())
    runs=[]
    for rep in range(3):
        for offset in range(len(METHODS)):
            method=METHODS[(offset+rep)%len(METHODS)]
            start=perf_counter()
            fingerprints=[]
            for split,kind,problem in specs:
                rows,work,recovered=evaluate(problem,method)
                fingerprints.append((len(rows),recovered['factors']))
            elapsed=perf_counter()-start
            runs.append(dict(repetition=rep,method=method,seconds=elapsed,fingerprints=fingerprints))
    reference=runs[0]['fingerprints']
    require(all(r.pop('fingerprints')==reference for r in runs),'timed run mismatch')
    return dict(scope='All 56 frozen queries; construction, generation, verification, smoothness, recovery included. '
                      'Local Python comparison only; no lattice/SSS/SIQS/NFS comparator.',
                platform=platform.platform(),python=platform.python_version(),repetitions=3,
                runs=runs,median_seconds={m:median(r['seconds'] for r in runs if r['method']==m) for m in METHODS})


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--output',type=Path)
    parser.add_argument('--timings',action='store_true')
    args=parser.parse_args()
    if args.timings:
        result=timings()
    else:
        data=records()
        result=dict(protocol='doc/theory/factoring-relations-protocol.md',
                    protocol_deviations=[],exhaustive=exhaustive_controls(),corruption=corruption_controls(),
                    counterexamples=dominance_controls(),dependency_controls=dependency_controls(),
                    summary=summary(data),queries=data)
    encoded=json.dumps(result,indent=2,sort_keys=True)+'\n'
    if args.output:
        args.output.write_text(encoded)
    else:
        print(encoded,end='')


if __name__=='__main__':
    main()
