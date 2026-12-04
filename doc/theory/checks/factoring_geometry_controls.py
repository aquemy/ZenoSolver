#!/usr/bin/env python3
"""Independent controls and the frozen exact geometric relation cohort."""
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

from factoring_relations import Half, Problem, search as residue_search, recover, verify_relation, check_square_witness
from factoring_relation_controls import literal, require, reject
from factoring_ratio_slabs import search as slab_search
from factoring_ratio_tree import search as tree_search, TreeWork, coordinate_sort, hull_chains, support

METHODS = ('residue', 'window', 'slabs', 'tree')
NUMBERS = (17947, 27221, 1022117, 100160063)
PRIMES = (2,3,7,11,13,17,19,23,29,31,37,41)


def collect(problem, method):
    if method == 'residue':
        return residue_search(problem, method)
    if method in ('window', 'slabs'):
        return slab_search(problem, method)
    if method == 'tree':
        return tree_search(problem)
    raise ValueError('unknown collector')


def support_controls():
    """Arbitrary points, independently scan all points for each extremum."""
    rng = Random(20261205)
    sets = [ [(1,1)], [(7,1),(3,1),(9,1)],
             [(i,2*i+3) for i in range(1,25)],
             [(i,i*i) for i in range(1,25)],
             [(i,625-i*i) for i in range(1,25)] ]
    sets += [[(rng.randrange(1,41),rng.randrange(1,401))
              for _ in range(rng.randrange(1,151))] for _ in range(200)]
    queries = 0
    for points in sets:
        rows = [Half(c,d,()) for d,c in points]
        work = TreeWork()
        lower,upper = hull_chains(coordinate_sort(rows,work),work)
        directions = [(1,1),(1,0),(1,10**40),(10**40,1)]
        directions += [(rng.randrange(1,10000),rng.randrange(10000)) for _ in range(20)]
        for u,nv in directions:
            values = [u*r.u-nv*r.v for r in rows]
            require(support(lower,u,nv,True,work)==min(values),'lower hull support mismatch')
            require(support(upper,u,nv,False,work)==max(values),'upper hull support mismatch')
            queries += 2
    return dict(seed=20261205,point_sets=len(sets),extrema_checked=queries)


def exhaustive_controls():
    rng = Random(20261206)
    cases = [Problem(15,(7,11,19),2,((2,4),),16),
             Problem(143,(2,3,7),2,((5,1),),256),
             Problem(17,(),0,(),0),Problem(17,(),1,(),16)]
    for _ in range(150):
        active = tuple((2,3,7,11,13)[:rng.randrange(6)])
        choices = [n for n in (17,19,23,29,31,49,77,91,143,187,209)
                   if all(gcd(n,p)==1 for p in (*active,5))]
        cases.append(Problem(rng.choice(choices),active,rng.randrange(3),
                     ((5,rng.randrange(1,3)),) if rng.randrange(2) else (),rng.randrange(100)))
    assignments = comparisons = witnesses = 0
    for problem in cases:
        expected = literal(problem)
        assignments += (2*problem.exponent_bound+1)**len(problem.primes)
        for method in METHODS:
            observed,work = collect(problem,method)
            require(observed==expected,method+': full-vector oracle mismatch')
            if method=='slabs' and work['candidate_pairs']:
                require(work['maximum_candidate_residual'] < 2*problem.modulus*problem.cofactor_limit,
                        'slab residual inflation guarantee failed')
            for row in observed:
                verify_relation(problem,row)
            for witness in recover(problem,observed)['witnesses']:
                check_square_witness(problem.number,witness['x'],witness['y'],witness['factor'])
                witnesses += 1
            comparisons += 1
        for leaf_size in (1,10000):
            observed,_ = tree_search(problem,leaf_size=leaf_size)
            require(observed==expected,'tree leaf policy changed exact output')
            comparisons += 1
    malformed = [replace(cases[0],number=True),replace(cases[0],cofactor_limit=-1),
                 replace(cases[0],primes=(7,7)),replace(cases[0],modulus_factors=((7,1),))]
    for problem in malformed:
        for method in METHODS:
            reject(lambda:collect(problem,method))
    for leaf in (0,-1,True,1.5):
        reject(lambda:tree_search(cases[0],leaf_size=leaf))
    reject(lambda:tree_search(cases[0],method='unknown'))
    reject(lambda:slab_search(cases[0],method='unknown'))
    return dict(seed=20261206,problems=len(cases),method_comparisons=comparisons,
                full_exponent_assignments=assignments,square_witnesses_checked=witnesses,
                malformed_inputs_rejected=len(malformed)*len(METHODS)+6)


def cohort():
    for n,m,q_power,k in product(NUMBERS,(6,8,10),(1,2),(64,256)):
        yield 'primary',Problem(n,PRIMES[:m],2,((5,q_power),),k)
    for n,k in product(NUMBERS,(64,256)):
        yield 'scaling',Problem(n,PRIMES,2,((5,2),),k)


def evaluate(problem,method):
    rows,work = collect(problem,method)
    recovered = recover(problem,rows)
    return rows,work,recovered


def records():
    result=[]
    for index,(kind,problem) in enumerate(cohort()):
        methods={}
        expected=reference=None
        for method in METHODS:
            rows,work,recovered = evaluate(problem,method)
            if expected is None:
                expected,reference = rows,recovered
            require(rows==expected and recovered==reference,'cohort collector disagreement')
            if method=='slabs' and work['candidate_pairs']:
                require(work['maximum_candidate_residual'] < 2*problem.modulus*problem.cofactor_limit,
                        'cohort slab inflation mismatch')
            methods[method]=work
        for row in expected:
            verify_relation(problem,row)
        representative={}
        for w in reference['witnesses']:
            check_square_witness(problem.number,w['x'],w['y'],w['factor'])
            representative.setdefault(w['factor'],w)
        digest=sha256(json.dumps([asdict(r) for r in expected],sort_keys=True).encode()).hexdigest()
        result.append(dict(query=index,kind=kind,problem=asdict(problem),q=problem.modulus,
                           relations_sha256=digest,methods=methods,recovery_work=reference['work'],
                           factors=reference['factors'],representative_witnesses=list(representative.values())))
    return result


def summarize(rows):
    return {str(m):dict(queries=len(subset),bounded_relations=sum(r['recovery_work']['relations_checked'] for r in subset),
                       smooth_relations=sum(r['recovery_work']['smooth_relations'] for r in subset),
                       factor_producing_queries=sum(bool(r['factors']) for r in subset),
                       factored_numbers=sorted({r['problem']['number'] for r in subset if r['factors']}),
                       residual_evaluations={method:sum(r['methods'][method]['residual_evaluations'] for r in subset)
                                             for method in METHODS},
                       tree_nodes_visited=sum(r['methods']['tree']['query_nodes_visited'] for r in subset),
                       hull_vertices_stored=sum(r['methods']['tree']['hull_vertices_stored'] for r in subset))
            for m in (6,8,10,12)
            for subset in ([r for r in rows if len(r['problem']['primes'])==m],)}


def timings():
    specs=list(cohort())
    runs=[]
    reference={}
    for rep in range(3):
        for offset in range(len(METHODS)):
            method=METHODS[(offset+rep)%len(METHODS)]
            for index,(kind,problem) in enumerate(specs):
                start=perf_counter()
                rows,work,recovered=evaluate(problem,method)
                elapsed=perf_counter()-start
                fingerprint=(rows,recovered)
                if index not in reference:
                    reference[index]=fingerprint
                require(fingerprint==reference[index],'timed method disagreement')
                runs.append(dict(repetition=rep,method=method,query=index,active_primes=len(problem.primes),seconds=elapsed))
    totals={method:median(sum(r['seconds'] for r in runs if r['method']==method and r['repetition']==rep)
                          for rep in range(3)) for method in METHODS}
    strata={str(m):{method:median(sum(r['seconds'] for r in runs if r['method']==method
                    and r['repetition']==rep and r['active_primes']==m) for rep in range(3))
                   for method in METHODS} for m in (6,8,10,12)}
    return dict(protocol='doc/theory/factoring-geometry-protocol.md',
                scope='56 fixed queries; half/index construction, exact search, verification, smoothness and recovery; local Python only.',
                platform=platform.platform(),python=platform.python_version(),repetitions=3,
                runs=runs,median_cohort_seconds=totals,median_size_stratum_seconds=strata)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--output',type=Path)
    parser.add_argument('--timings',action='store_true')
    parser.add_argument('--controls-only',action='store_true')
    args=parser.parse_args()
    if args.timings:
        result=timings()
    else:
        result=dict(protocol='doc/theory/factoring-geometry-protocol.md',
                    hull_controls=support_controls(),literal_controls=exhaustive_controls())
        if not args.controls_only:
            data=records()
            result.update(summary=summarize(data),records=data)
    output=json.dumps(result,indent=2,sort_keys=True)+'\n'
    if args.output:
        args.output.write_text(output)
    else:
        print(output,end='')


if __name__=='__main__':
    main()
