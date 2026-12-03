"""Exact controls for the coordinate-width screen; no solver/timing changes."""
from collections import Counter
from fractions import Fraction as F
from math import gcd,isqrt
from pathlib import Path
import json
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from factoring_global_batching import partition_intervals
from factoring_line_peeling import triangle_vertices
from factoring_symbolic import Panel,lattice_for_residue
from factoring_width_closure import minimum_width


def need(condition,message):
    if not condition:
        raise RuntimeError(message)


def projection(vertices,a,b):
    vals=[a*u+b*v for u,v in vertices]
    return max(vals)-min(vals)


def weighted_oracle(vertices,n,upper):
    """Enumerate every possible improvement using the inverse edge map."""
    p=vertices[0]
    e=[(v[0]-p[0],v[1]-p[1]) for v in vertices[1:]]
    det=e[0][0]*e[1][1]-e[0][1]*e[1][0]
    aa=int(upper*(abs(e[1][1])+abs(e[0][1]))/abs(det))
    bb=int(upper*(abs(e[1][0])+abs(e[0][0]))/abs(det))
    best=None
    count=0
    for a in range(-aa,aa+1):
        for b in range(-bb,bb+1):
            if gcd(a,b)!=1 or not (a>0 or a==0 and b>0):
                continue
            weight=1 if (2*a+(n-1)*b)%3==0 else 2
            value=weight*projection(vertices,a,b)
            if best is None or value<best:
                best=value
            count+=1
    need(best is not None,'empty independent oracle')
    return best,count


def main():
    counts=Counter()
    maximums=dict(ordinary=0,weighted=0)
    examples={}
    inputs=list(range(3,1026,2))+[2**e+1 for e in (12,16,24,32,64,128)]
    for n in inputs:
        if isqrt(n)**2==n:
            continue
        lat=lattice_for_residue(n,2,1)
        ordinary_pending=weighted_pending=0
        for left,right in partition_intervals(n,'dyadic'):
            if left==right:
                counts['singleton_intervals']+=1
                continue
            w=right-left
            vertices=triangle_vertices(Panel(n,left,right,lat))
            height=F(n*w*w,4*left*right*(left+right))
            coord=F(w,2)
            need(projection(vertices,1,0)==coord,'coordinate width')
            # Independent physical secant minus tangent at harmonic x.
            x=F(2*left*right,left+right)
            secant=F(n,left*right)*(left+right-x)
            tangent=F(2*n,left+right)
            need((secant-tangent)/4==height,'vertical height')
            ordinary=n*w>2*left*right*(left+right)
            weighted=n*w>4*left*right*(left+right)
            need(ordinary==(height>coord),'ordinary inequality')
            need(weighted==(height>2*coord),'weighted inequality')
            ordinary_pending+=not ordinary
            if n%3:
                weighted_pending+=not weighted
            normal,low,high=minimum_width(vertices)
            if ordinary:
                need(normal==(1,0) and high-low==coord,'ordinary exact optimizer disagrees')
                counts['ordinary_certificates']+=1
            if n%3 and weighted:
                best,tested=weighted_oracle(vertices,n,2*coord)
                need(best==2*coord,'weighted complete oracle disagrees')
                counts['weighted_certificates']+=1
                counts['weighted_oracle_directions']+=tested
            for a,b in ((0,1),(0,-1),(1,-3),(-7,2),(11,-5)):
                need(projection(vertices,a,b)>=abs(b)*height,'signed transverse-width inequality')
                counts['signed_direction_checks']+=1
            if right==2*left-1:
                lhs=F(2*left*(2*left-1)*(3*left-1),left-1)
                need(lhs<=15*left*left,'full-panel constant15')
                need((lhs==15*left*left)==(left==2),'constant15 equality')
                if n>=16*left*left:
                    need(ordinary,'full-panel ordinary sufficient condition')
                if n>=32*left*left:
                    need(weighted,'full-panel weighted sufficient condition')
                counts['full_panel_constants']+=1
            counts['nonsingleton_panels']+=1
        need(ordinary_pending<=2,'more than two ordinary terminal exceptions')
        maximums['ordinary']=max(maximums['ordinary'],ordinary_pending)
        if n%3:
            need(weighted_pending<=3,'more than three weighted terminal exceptions')
            maximums['weighted']=max(maximums['weighted'],weighted_pending)
        counts['input_sizes']+=1
    # Strictness has mathematical content: equality can give another shortest
    # primitive direction. This ordinary-width example is handled by the
    # complete solver's small-prime prechecks, but tests the geometric lemma.
    n,left,right=315,5,9
    vertices=triangle_vertices(Panel(n,left,right,lattice_for_residue(n,2,1)))
    need(n*(right-left)==2*left*right*(left+right),'tie equality')
    need(projection(vertices,1,0)==projection(vertices,4,1)==2,'real-width tie')
    # A singleton is handled without constructing a degenerate triangle.
    need((2,2) in list(partition_intervals(7,'dyadic')),'singleton boundary')
    return dict(status='passed',scope='exact proof controls; no complete-method or timing result',counts=dict(counts),maximum_uncertified_panels=maximums,ordinary_equality_tie=dict(n=n,left=left,right=right,directions=[[1,0],[4,1]],width=2))


if __name__=='__main__':
    print(json.dumps(main(),indent=2,sort_keys=True))
