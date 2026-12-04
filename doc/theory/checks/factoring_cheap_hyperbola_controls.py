"""Exact controls for inexpensive coefficient candidates and their enclosures."""
import argparse
from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from math import isqrt
from random import Random

from factoring_cheap_hyperbola import (DENOMINATORS, bernstein_enclosure,
    screened_candidates, close_panel_cheap_hyperbola)
from factoring_hyperbola_closure import (hyperbola_range, recover_hyperbola_factors,
    verify_hyperbola_cover)
from factoring_cheap_hyperbola_search import factor, verify_result
from factoring_confirmation_controls import oracle, ensure
from factoring_symbolic import Panel, lattice_for_residue


def digest(value):
    return sha256(json.dumps(value,sort_keys=True,separators=(",",":")).encode()).hexdigest()


def run_controls():
    enclosures = 0
    # Rational samples exercise the continuous enclosure, not only integers.
    for poly in product(range(-2,3),repeat=4):
        for offset,slope,lo,hi in ((13,1,-5,9),(20,-1,-8,12),(3,0,-3,7),(1,2,0,0)):
            low,high = bernstein_enclosure(poly,offset,slope,lo,hi)
            for k in range(17):
                u=Fraction(16*lo+k*(hi-lo),16)
                value=sum(c*u**i for i,c in enumerate(poly))/(offset+slope*u)
                ensure(low<=value<=high,"Bernstein enclosure missed a rational point")
            enclosures+=1
    rng=Random(202612033)
    cases=set()
    for n in range(3,301,2):
        for m in (2,4,8,16):
            for r in (1,m-1):
                cases.add((n,m,r,1,max(2,isqrt(n))))
    for _ in range(400):
        n=2*rng.randrange(2,10**7)+1
        m=2**rng.randrange(1,7)
        r=2*rng.randrange(m//2)+1
        left=rng.randrange(1,isqrt(n)+1)
        right=left+rng.randrange(1,80)
        cases.add((n,m,r,left,right))
    closed=nonlinear=recovered=screens=corruptions=0
    evidence=[]
    for n,m,r,left,right in sorted(cases):
        panel=Panel(n,left,right,lattice_for_residue(n,m,r))
        panel.count=lambda *a,**k: (_ for _ in ()).throw(ValueError("count oracle used"))
        if panel.lo<panel.hi:
            candidates=list(screened_candidates(panel))
            ensure(len(candidates)==len(DENOMINATORS),"candidate policy changed")
            for coeff,bounds,taylor,bernstein in candidates:
                actual=hyperbola_range(panel,coeff)
                ensure(all(low<=actual[0]<=actual[1]<=high for low,high in (bounds,taylor,bernstein)),
                       "enclosure excludes exact extrema")
                screens+=1
        outcome=close_panel_cheap_hyperbola(panel)
        work=outcome["work"]
        ensure(work["coefficient_candidates"]==(0 if panel.hi<=panel.lo else 4),"wrong fixed candidate count")
        ensure(work["exact_ranges"] in (0,1) and work["lll_swaps"]==work["lll_size_reductions"]==0,
               "unexpected expensive operation")
        if outcome["certificate"] is None:
            ensure(work["enclosure_passes"]==work["exact_ranges"]==0,"screen triggered an unjustified range")
            evidence.append((n,m,r,left,right,"unresolved"))
            continue
        certificate=outcome["certificate"]
        ensure(verify_hyperbola_cover(panel,certificate),"independent checker rejected screened cover")
        actual=recover_hyperbola_factors(panel,certificate)
        expected=[x for x in range(left,right+1) if 1<x<n and x%m==r and n%x==0]
        ensure(actual==expected,"lost a proper divisor")
        closed+=1; nonlinear+=certificate["coefficients"][2]!=0; recovered+=len(actual)
        evidence.append((n,m,r,left,right,certificate,actual))
        for key in ("levels","coefficients","panel","level_budget"):
            bad=deepcopy(certificate)
            if key=="levels": bad[key]=bad[key]+[10**20]
            elif key=="coefficients": bad[key]=[0,0,0,0]
            elif key=="panel": bad[key][0]+=2
            else: bad[key]=True
            ensure(not verify_hyperbola_cover(panel,bad),"corrupted certificate accepted")
            corruptions+=1
    searches=[]
    for n in list(range(2,513))+[27,45,81,105,225,315,385,1001,1009*2003,1000003,2000003]:
        result=factor(n)
        ensure(verify_result(n,result),"complete result rejected")
        ensure((result["factor"] is None)==(oracle(n) is None),"complete oracle mismatch")
        searches.append((n,digest(result)))
        if result["factor"] is None and n>3:
            for change in ("roots","n","policy"):
                bad=deepcopy(result)
                bad[change]=[] if change=="roots" else n+2 if change=="n" else "wrong"
                ensure(not verify_result(n,bad),"damaged complete proof accepted")
                corruptions+=1
    # Exercise the nonlinear checker through an actual complete prime proof.
    prime=2000003
    negative=factor(prime)
    ensure(negative["factor"] is None and negative["work"]["hyperbola_closures"]>0,
           "negative integration control never closes a curve")
    def curve_leaf(result):
        pending=list(result["roots"])
        while pending:
            node=pending.pop()
            if node["kind"]=="hyperbola": return node["certificate"]
            pending.extend(node.get("children",[]))
        raise ValueError("no nonlinear leaf")
    for field in ("coefficients","levels","panel","level_budget"):
        bad=deepcopy(negative)
        cert=curve_leaf(bad)
        if field=="coefficients": cert[field]=[0,0,0,0]
        elif field=="levels": cert[field]=cert[field]+[10**20]
        elif field=="panel": cert[field][0]+=2
        else: cert[field]=51
        ensure(not verify_result(prime,bad),"complete checker ignored damaged nonlinear leaf")
        corruptions+=1
    large=[]
    for bits in (18,30,60,120,240):
        p=2**bits+1
        n=p*(p*p+8)
        radius=2**(bits//3)//4
        panel=Panel(n,p-2*radius,p+2*radius,lattice_for_residue(n,2,1))
        outcome=close_panel_cheap_hyperbola(panel)
        ensure(outcome["certificate"] is not None,"direct generator misses its growing resonance control")
        ensure(recover_hyperbola_factors(panel,outcome["certificate"])==[p],"large resonance recovery failed")
        ensure(outcome["work"]["exact_ranges"]==1,"more than one exact range")
        large.append(dict(n_bits=n.bit_length(),result_sha256=digest(outcome),
                          baseline="floor(cuberoot(N)) also recovers this easy factor"))
    rejected=0
    for n in (True,False,None,0,1,-5,2.0,"3",[],{}):
        try: factor(n)
        except ValueError: rejected+=1
        else: raise ValueError("invalid input accepted")
    panel=Panel(143,2,11,lattice_for_residue(143,2,1))
    for cap in (True,0,-1,1.5):
        try: close_panel_cheap_hyperbola(panel,cap)
        except ValueError: rejected+=1
        else: raise ValueError("invalid cap accepted")
    return dict(schema_version=1,continuous_enclosure_cases=enclosures,physical_panels=len(cases),
                candidate_enclosure_checks=screens,closed_panels=closed,nonlinear_closures=nonlinear,
                recovered_proper_divisors=recovered,complete_searches=len(searches),
                rejected_corruptions=corruptions,rejected_invalid_inputs=rejected,
                panel_evidence_sha256=digest(evidence),complete_evidence_sha256=digest(searches),
                denominator_policy=list(DENOMINATORS),large_coordinate_controls=large)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output")
    args=parser.parse_args()
    encoded=json.dumps(run_controls(),indent=2,sort_keys=True)+"\n"
    if args.output:
        with open(args.output,"w") as stream: stream.write(encoded)
    else: print(encoded,end="")
