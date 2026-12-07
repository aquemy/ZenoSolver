#!/usr/bin/env python3
"""Fresh confirmation for the fixed lazy-window index; no threshold tuning."""
import argparse
from dataclasses import asdict, replace
from hashlib import sha256
from itertools import product
import json
from math import gcd
from pathlib import Path
import platform
from random import Random
from statistics import median
from time import perf_counter

from factoring_relations import Problem, recover, verify_relation, check_square_witness
from factoring_relation_controls import literal, require, reject
from factoring_geometry_controls import collect as original_collect, PRIMES
from factoring_ratio_hybrid import search as hybrid_search

METHODS=('residue','window','tree','hybrid')
NUMBERS=(19043,23707,1065023,100761443)
PROTOCOL='doc/theory/factoring-hybrid-protocol.md'


def collect(problem,method):
    return hybrid_search(problem) if method=='hybrid' else original_collect(problem,method)


def check_budget(work):
    require(sum(b['consumed'] for b in work['buckets'])==work['hybrid_window_candidates_scanned'],
            'scan accounting mismatch')
    require(all(0<=b['consumed']<=b['budget'] for b in work['buckets']),'scan budget exceeded')
    require(sum(b['activated'] for b in work['buckets'])==work['hybrid_activated_buckets'],
            'activation accounting mismatch')
    require(all(b['budget']==b['size']*max(1,(b['size']-1).bit_length()) for b in work['buckets']),
            'wrong fixed budget')


def controls():
    rng=Random(20261207)
    assignments=activated=0
    for _ in range(200):
        base=tuple((2,3,7,11,13)[:rng.randrange(6)])
        numbers=[n for n in (17,19,23,29,31,49,77,91,143,187,209) if all(gcd(n,p)==1 for p in (*base,5))]
        p=Problem(rng.choice(numbers),base,rng.randrange(3),
                  ((5,rng.randrange(1,3)),) if rng.randrange(2) else (),rng.randrange(101))
        expected=literal(p)
        observed,work=hybrid_search(p)
        require(observed==expected,'hybrid full-vector oracle mismatch')
        check_budget(work)
        activated+=work['hybrid_activated_buckets']
        assignments+=(2*p.exponent_bound+1)**len(base)
    p=Problem(15,(7,11,19),2,((2,4),),16)
    for broken in (replace(p,number=True),replace(p,primes=(7,7)),replace(p,cofactor_limit=-1)):
        reject(lambda:hybrid_search(broken))
    reject(lambda:hybrid_search(p,method='unknown'))
    return dict(seed=20261207,problems=200,full_exponent_assignments=assignments,
                activated_buckets=activated,malformed_inputs_rejected=4)


def cohort():
    for n,m,k in product(NUMBERS,(10,12),(64,256)):
        yield Problem(n,PRIMES[:m],2,((5,2),),k)


def evaluate(problem,method):
    rows,work=collect(problem,method)
    recovered=recover(problem,rows)
    return rows,work,recovered


def records():
    result=[]
    for index,p in enumerate(cohort()):
        expected=reference=None
        methods={}
        for method in METHODS:
            rows,work,recovered=evaluate(p,method)
            if expected is None:
                expected,reference=rows,recovered
            require(rows==expected and recovered==reference,'confirmation mismatch')
            if method=='hybrid': check_budget(work)
            methods[method]=work
        for row in expected: verify_relation(p,row)
        witnesses={}
        for w in reference['witnesses']:
            check_square_witness(p.number,w['x'],w['y'],w['factor'])
            witnesses.setdefault(w['factor'],w)
        result.append(dict(query=index,problem=asdict(p),methods=methods,recovery_work=reference['work'],
                      factors=reference['factors'],representative_witnesses=list(witnesses.values()),
                      relations_sha256=sha256(json.dumps([asdict(r) for r in expected],sort_keys=True).encode()).hexdigest()))
    return result


def summary(rows):
    return dict(queries=len(rows),bounded_relations=sum(r['recovery_work']['relations_checked'] for r in rows),
                smooth_relations=sum(r['recovery_work']['smooth_relations'] for r in rows),
                factor_producing_queries=sum(bool(r['factors']) for r in rows),
                factored_numbers=sorted({r['problem']['number'] for r in rows if r['factors']}),
                activated_buckets=sum(r['methods']['hybrid']['hybrid_activated_buckets'] for r in rows),
                total_buckets=sum(len(r['methods']['hybrid']['buckets']) for r in rows),
                residual_evaluations={m:sum(r['methods'][m]['residual_evaluations'] for r in rows) for m in METHODS})


def timings():
    runs=[]
    reference={}
    for rep in range(3):
        for offset in range(len(METHODS)):
            method=METHODS[(rep+offset)%len(METHODS)]
            for index,p in enumerate(cohort()):
                start=perf_counter()
                rows,work,recovered=evaluate(p,method)
                elapsed=perf_counter()-start
                fingerprint=rows,recovered
                if index not in reference: reference[index]=fingerprint
                require(fingerprint==reference[index],'timed confirmation mismatch')
                runs.append(dict(repetition=rep,method=method,query=index,active_primes=len(p.primes),seconds=elapsed))
    return dict(protocol=PROTOCOL,platform=platform.platform(),python=platform.python_version(),
                scope='16 fresh queries; construction, collection, checking, smoothness, recovery; local Python.',
                repetitions=3,runs=runs,
                median_cohort_seconds={m:median(sum(r['seconds'] for r in runs if r['method']==m and r['repetition']==rep)
                    for rep in range(3)) for m in METHODS},
                median_size_stratum_seconds={str(size):{m:median(sum(r['seconds'] for r in runs if r['method']==m
                    and r['repetition']==rep and r['active_primes']==size) for rep in range(3)) for m in METHODS}
                    for size in (10,12)})


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--output',type=Path)
    parser.add_argument('--timings',action='store_true')
    parser.add_argument('--controls-only',action='store_true')
    args=parser.parse_args()
    if args.timings:
        result=timings()
    else:
        result=dict(protocol=PROTOCOL,literal_controls=controls())
        if not args.controls_only:
            from factoring_hybrid_stress import controls as stress_controls
            data=records()
            result.update(stress_controls=stress_controls(),summary=summary(data),records=data)
    output=json.dumps(result,sort_keys=True,indent=2)+'\n'
    if args.output: args.output.write_text(output)
    else: print(output,end='')


if __name__=='__main__': main()
