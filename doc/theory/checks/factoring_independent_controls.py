"""Independent physical-coordinate controls for the candidate moment algorithm.

The oracle enumerates integer x,y using original geometric inequalities and
product congruences, never Panel.vertical or the moment recursion.
"""
from pathlib import Path
from fractions import Fraction
from random import Random
from math import gcd, isqrt
from copy import deepcopy
import json
import sys

import factoring_symbolic as sf
import factoring_adaptive as af
from factoring_moments import floor_moments, panel_moments, KEYS


def ceil_fraction(value):
    return -((-value.numerator)//value.denominator)


def original_points(n, a, b, m, r):
    other = n*pow(r, -1, m) % m if m > 1 else 0
    points = []
    for x in range(a, b+1):
        if x % m != r:
            continue
        lo = max(ceil_fraction(Fraction(n*(2*a-x), a*a)),
                 ceil_fraction(Fraction(n*(2*b-x), b*b)))
        hi = (n*(a+b-x))//(a*b)
        for y in range(lo, hi+1):
            if y % m == other and (x*y-n) % (m*m) == 0:
                points.append((x,y))
    return points


def check_panel(n, a, b, m, r):
    lat = next(t for t in sf.lattices(n,m) if t.a0 == r)
    panel = sf.Panel(n,a,b,lat)
    actual = panel_moments(panel)
    points = original_points(n,a,b,m,r)
    expected = dict(count=len(points), Sx=sum(x for x,y in points),
                    Sy=sum(y for x,y in points), Sxx=sum(x*x for x,y in points),
                    Sxy=sum(x*y for x,y in points), Syy=sum(y*y for x,y in points))
    assert all(actual[k] == v for k,v in expected.items()), (n,a,b,m,r,actual,expected)
    if len(points) <= 1:
        rank = 0
    else:
        x0,y0 = points[0]
        x1,y1 = points[1]
        rank = 1 if all((x1-x0)*(y-y0)==(y1-y0)*(x-x0) for x,y in points) else 2
    assert actual['rank'] == rank
    if actual['line'] is not None:
        A,B,C = actual['line']
        assert all(A*x+B*y==C for x,y in points)
    return dict(n=n,a=a,b=b,modulus=m,residue=r,thin=panel.thin(),
                rank=rank,count=len(points),line=actual['line'],points=points)


def main():
    rng = Random(2026120201)
    floor_cases = 0
    for _ in range(2000):
        n,m,a,b = rng.randrange(100),rng.randrange(1,1000),rng.randrange(-5000,5000),rng.randrange(-5000,5000)
        actual = floor_moments(n,m,a,b)
        expected = {(p,q):sum(i**p*((a*i+b)//m)**q for i in range(n)) for p,q in KEYS}
        assert actual == expected
        floor_cases += 1
    # Huge signed coefficients with short sums and a long Fibonacci denominator.
    a,b = 1,1
    for _ in range(1600):
        a,b = b,a+b
    actual = floor_moments(113,b,a,-10**400)
    expected = {(p,q):sum(i**p*((a*i-10**400)//b)**q for i in range(113)) for p,q in KEYS}
    assert actual == expected
    floor_cases += 1
    panels = 0
    while panels < 600:
        n = rng.randrange(20,20000)
        m = rng.choice((1,2,3,4,5,6,8,11,16,32))
        if gcd(n,m) != 1:
            continue
        unit = [r for r in range(m) if gcd(r,m)==1]
        r = rng.choice(unit)
        a = rng.randrange(2,isqrt(n)+1)
        b = a+rng.randrange(1,40)
        check_panel(n,a,b,m,r)
        panels += 1
    witnesses = [check_panel(*args) for args in
                 ((2678,11,51,11,7), (900,1,9,7,4),
                  (152087,128,255,16,9), (371149,512,609,4,3),
                  (4623071,1024,2047,64,11))]
    final = witnesses[-1]
    assert final['line'] == (5,3,17198) and not final['thin']
    roots = sf.intersect_line(4623071, final['line'])
    assert 1291 in roots and 1291*3581 == 4623071
    assert all(af.analyze_cell(4623071,af.make_cell(1024,2047,m,11%m))['kind']=='unresolved'
               for m in (2,4,8,16,32))
    searches = 0
    for _ in range(60):
        n = rng.randrange(1001,50001)
        expected = sf.oracle(n)
        for policy in ('interval','modulus','alternate','adaptive'):
            result = af.factor(n,policy,trace=True)
            assert (result['factor'] is None)==(expected is None)
            assert af.verify_result(n,json.loads(json.dumps(result)))
            searches += 1
    # Check that missing, duplicate and malformed cover branches are rejected.
    base = af.factor(1009,trace=True)
    assert base['factor'] is None
    broken = deepcopy(base); broken['roots'].pop()
    assert not af.verify_result(1009,broken)
    broken = deepcopy(base); broken['roots'].append(deepcopy(broken['roots'][0]))
    assert not af.verify_result(1009,broken)
    broken = deepcopy(base); broken['roots'][0]['cell']['modulus'] *= 2
    assert not af.verify_result(1009,broken)
    summary = dict(signed_floor_moment_cases=floor_cases,
                   physical_coordinate_random_panels=panels,
                   exact_witness_panels=witnesses,
                   random_complete_search_and_roundtrip_controls=searches,
                   negative_cover_mutations=3)
    return summary


if __name__ == '__main__':
    print(json.dumps(main(), indent=2))
