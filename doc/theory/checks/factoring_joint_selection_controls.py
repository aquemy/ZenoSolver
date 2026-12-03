"""Exact finite controls for the joint width/modulo-three selection note.

This is a mathematical control program, not a complete factoring policy and not
an empirical runtime comparison. Its oracle exhausts original integer directions
inside a provably sufficient inverse-edge bound independently of Gauss reduction.
"""
from collections import Counter
from fractions import Fraction as F
from math import gcd, isqrt, lcm
from pathlib import Path
import argparse
import json
import random
import sys

parser = argparse.ArgumentParser()
parser.add_argument('--checks-dir', type=Path, default=Path(__file__).resolve().parent)
args = parser.parse_args()
sys.path.insert(0, str(args.checks_dir))
from factoring_width_closure import Work, gauss_reduce, minimum_width, primitive
from factoring_global_batching import partition_intervals
from factoring_line_peeling import triangle_vertices
from factoring_symbolic import Panel, lattice_for_residue


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def project(vertices, d):
    values = [d[0]*u+d[1]*v for u,v in vertices]
    return min(values), max(values)


def image_size(d, functional):
    return 1 if (d[0]*functional[0]+d[1]*functional[1]) % 3 == 0 else 2


def score(vertices, d, functional):
    low, high = project(vertices, d)
    return image_size(d, functional)*(high-low)


def reduced(vertices):
    p = vertices[0]
    edges = [(v[0]-p[0], v[1]-p[1]) for v in vertices[1:]]
    scale = lcm(*(v.denominator for row in edges for v in row))
    first = tuple(int(scale*row[0]) for row in edges)
    second = tuple(int(scale*row[1]) for row in edges)
    b1,b2,d1,d2 = gauss_reduce(first,second,Work())
    require(abs(d1[0]*d2[1]-d1[1]*d2[0]) == 1, 'preimages not unimodular')
    return d1,d2


def portfolio(vertices, functional):
    baseline, _, _ = minimum_width(vertices)
    d1,d2 = reduced(vertices)
    candidates = {baseline}
    raw = 0
    extra = 0
    for i in range(-6,7):
        for j in range(-4,5):
            if gcd(i,j) != 1 or not (i > 0 or i == 0 and j > 0):
                continue
            d = (i*d1[0]+j*d2[0], i*d1[1]+j*d2[1])
            if image_size(d,functional) != 1:
                continue
            raw += 1
            extra += abs(i) > 3 or abs(j) > 3
            candidates.add(primitive(d))
    require(raw <= 9 and extra <= 5, 'candidate count exceeded')
    best = min(candidates, key=lambda d: (score(vertices,d,functional),d))
    return baseline, sorted(candidates), best, raw, extra


def original_oracle(vertices, functional, threshold):
    """Every improving direction has |Gd|_infinity <= threshold.

    Apply G^-1 coordinatewise to get a complete original-coordinate box.
    This bound knows neither the Gauss basis nor the reduced search window.
    """
    origin = vertices[0]
    e = [(v[0]-origin[0],v[1]-origin[1]) for v in vertices[1:]]
    det = e[0][0]*e[1][1]-e[0][1]*e[1][0]
    require(det != 0, 'degenerate test triangle')
    bound_a = int(threshold*(abs(e[1][1])+abs(e[0][1]))/abs(det))
    bound_b = int(threshold*(abs(e[1][0])+abs(e[0][0]))/abs(det))
    best = None
    tested = 0
    for a in range(-bound_a,bound_a+1):
        for b in range(-bound_b,bound_b+1):
            if gcd(a,b) != 1 or not (a > 0 or a == 0 and b > 0):
                continue
            tested += 1
            candidate = (score(vertices,(a,b),functional),(a,b))
            if best is None or candidate < best:
                best = candidate
    require(best is not None, 'empty independent oracle')
    return best, tested


def split_lengths(vertices, d, n, lattice):
    low,high = project(vertices,d)
    lower = -((-low.numerator)//low.denominator)
    upper = high.numerator//high.denominator
    count = max(0,upper-lower+1)
    a,b = d
    A,B = 2*a-b,b
    c0 = 4*lower+A+B*lattice.ybase
    # Literal unit-pair image, independent of the closed singleton criterion.
    allowed = set()
    for x in (1,2):
        for y in (1,2):
            if (x*y-n)%3 == 0:
                allowed.add((A*x+B*y-c0)%3)
    lengths = [1+(count-1-r)//3 for r in sorted(allowed) if r < count]
    require(len(allowed) == image_size(d,(2,n-1)), 'closed image formula differs')
    return lengths, (A,B,c0,count,allowed)


def run():
    rng = random.Random(20261203)
    out = Counter()
    table = {}
    for f in ((1,0),(0,1),(1,1),(1,2)):
        entries = [(i,j) for i in range(-6,7) for j in range(-4,5)
                   if gcd(i,j)==1 and (i>0 or i==0 and j>0) and (f[0]*i+f[1]*j)%3==0]
        table[str(f)] = dict(singletons=len(entries),additional=sum(abs(i)>3 or abs(j)>3 for i,j in entries))
    require(sorted((v['singletons'],v['additional']) for v in table.values())==[(8,5),(8,5),(9,4),(9,4)], 'candidate table differs')
    for _ in range(160):
        while True:
            vertices = tuple((F(rng.randint(-7,7),rng.randint(1,4)),F(rng.randint(-7,7),rng.randint(1,4))) for _ in range(3))
            e1 = (vertices[1][0]-vertices[0][0],vertices[1][1]-vertices[0][1])
            e2 = (vertices[2][0]-vertices[0][0],vertices[2][1]-vertices[0][1])
            if e1[0]*e2[1] != e1[1]*e2[0]:
                break
        for f in ((1,0),(0,1),(1,1),(1,2)):
            baseline,candidates,best,raw,extra = portfolio(vertices,f)
            selected_score = score(vertices,best,f)
            oracle, tested = original_oracle(vertices,f,selected_score)
            require(oracle[0] == selected_score, 'weighted optimum differs from complete oracle')
            out['weighted_oracle_cases'] += 1
            out['original_directions_enumerated'] += tested
            out['singleton_candidates'] += raw
            out['extra_direction_tests'] += extra
            out['strict_weighted_improvements'] += selected_score < score(vertices,baseline,f)
    examples = []
    nonempty_examples = []
    inputs = list(range(7,360,2))+[931,3631,8111,14371,22531,65537,104729,1000003]
    for n in inputs:
        if n%3==0 or isqrt(n)**2==n:
            continue
        lattice = lattice_for_residue(n,2,1)
        for left,right in partition_intervals(n,'dyadic'):
            if left==right:
                continue
            vertices = triangle_vertices(Panel(n,left,right,lattice))
            baseline,candidates,best,raw,extra = portfolio(vertices,(2,n-1))
            base_lengths, _ = split_lengths(vertices,baseline,n,lattice)
            base_total = sum(base_lengths)
            selected = baseline
            selected_lengths = base_lengths
            for d in candidates:
                lengths, _ = split_lengths(vertices,d,n,lattice)
                if sum(lengths) < sum(selected_lengths):
                    selected,selected_lengths = d,lengths
            require(sum(selected_lengths)<=base_total, 'retained level count increased')
            require(len(selected_lengths)<=len(base_lengths), 'group count increased')
            for s in range(1,65):
                old = sum((length+s-1)//s for length in base_lengths)
                new = sum((length+s-1)//s for length in selected_lengths)
                require(new<=old, 'giant count increased')
                out['giant_dominance_checks'] += 1
            # Independently exercise physical factor-row coverage on every
            # candidate, including cases the selector does not choose.
            for d in candidates:
                lengths,(A,B,c0,count,allowed) = split_lengths(vertices,d,n,lattice)
                for x in range(left,right+1):
                    if n%x or not lattice.contains(x,n//x):
                        continue
                    numerator = A*x+B*(n//x)-c0
                    require(numerator%4==0, 'factor line index nonintegral')
                    k=numerator//4
                    require(0<=k<count and k%3 in allowed, 'true factor omitted by mask')
                    out['factor_row_coverage_checks'] += 1
            out['panel_cases'] += 1
            if 0 < sum(selected_lengths) < base_total and len(nonempty_examples) < 8:
                nonempty_examples.append(dict(n=n,panel=[left,right],baseline=list(baseline),selected=list(selected),old_lengths=base_lengths,new_lengths=selected_lengths))
            if sum(selected_lengths)<base_total:
                out['strict_exact_count_improvements'] += 1
                if len(examples)<8:
                    examples.append(dict(n=n,panel=[left,right],baseline=list(baseline),selected=list(selected),old_lengths=base_lengths,new_lengths=selected_lengths))
    for t in (1,2,10,100,10**6):
        n=900*t*t+30*t+1
        require(n%2 and n%3 and n%5 and isqrt(n)**2!=n, 'counterexample precheck')
        lattice=lattice_for_residue(n,2,1)
        vertices=triangle_vertices(Panel(n,4,7,lattice))
        baseline,candidates,best,raw,extra=portfolio(vertices,(2,n-1))
        require(baseline==(1,0), 'counterexample minimum direction')
        require(project(vertices,baseline)[1]-project(vertices,baseline)[0]==F(3,2), 'counterexample width')
        for a in range(-18,19):
            for b in range(-18,19):
                if gcd(a,b)!=1 or (2*a+(n-1)*b)%3:
                    continue
                low,high=project(vertices,(a,b))
                require(high-low>=F(9*n,1232), 'counterexample aligned lower bound')
                out['counterexample_aligned_directions'] += 1
        out['counterexample_family_members'] += 1
    old_lengths,new_lengths = [5,5,3,4],[5,5,6]
    old_s,new_s = isqrt(sum(old_lengths)-1)+1,isqrt(sum(new_lengths)-1)+1
    old_cost = old_s+sum((v+old_s-1)//old_s for v in old_lengths)
    new_cost = new_s+sum((v+new_s-1)//new_s for v in new_lengths)
    require((old_s,new_s,old_cost,new_cost)==(5,4,9,10), 'square-root budget counterexample')
    for s in range(1,33):
        require(sum((v+s-1)//s for v in new_lengths)<=sum((v+s-1)//s for v in old_lengths), 'fixed-budget counterexample dominance')
    return dict(status='passed',scope='exact finite mathematical controls; no timing or factoring performance claim',counts=dict(out),candidate_table=table,strict_count_examples=examples,nonempty_count_examples=nonempty_examples,sqrt_budget_counterexample=dict(old_lengths=old_lengths,new_lengths=new_lengths,old_s=old_s,new_s=new_s,old_cost=old_cost,new_cost=new_cost))


if __name__=='__main__':
    print(json.dumps(run(),sort_keys=True,indent=2))
