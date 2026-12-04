from factoring_moments import *
import sys,json
from random import Random
from factoring_symbolic import Panel,lattices


def brute_floor(n,m,a,b):
    return {(p,q):sum(i**p*((a*i+b)//m)**q for i in range(n)) for p,q in KEYS}


def main():
    rng=Random(20261202)
    exact=0
    for n in range(0,9):
      for m in range(1,9):
       for a in range(-10,11):
        for b in range(-10,11):
         got=floor_moments(n,m,a,b)
         want=brute_floor(n,m,a,b)
         assert got==want,(n,m,a,b,got,want)
         exact+=1
    randoms=0
    for _ in range(10000):
        n=rng.randrange(0,100);m=rng.randrange(1,500)
        a=rng.randrange(-3000,3001);b=rng.randrange(-3000,3001)
        assert floor_moments(n,m,a,b)==brute_floor(n,m,a,b)
        randoms+=1
    panels=0;counts={};thick_rank1=[]
    for _ in range(5000):
        N=rng.randrange(4,4001)
        M=rng.randrange(1,30)
        if gcd(N,M)>1:continue
        a=rng.randrange(1,30);b=rng.randrange(a+1,65)
        lat=rng.choice(lattices(N,M))
        panel=Panel(N,a,b,lat)
        got=panel_moments(panel)
        points=[lat.point(u,v) for u in range(panel.lo,panel.hi+1)
                for v in range(panel.vertical(u)[0],panel.vertical(u)[1]+1)]
        want=dict(count=len(points),Sx=sum(x for x,y in points),Sy=sum(y for x,y in points),
                  Sxx=sum(x*x for x,y in points),Sxy=sum(x*y for x,y in points),Syy=sum(y*y for x,y in points))
        assert all(got[k]==v for k,v in want.items()),(N,a,b,M,lat,got,want)
        assert got['count']==panel.count()
        if got['line']:
            A,B,C=got['line'];assert all(A*x+B*y==C for x,y in points)
        if got['rank']==2:
            assert len(points)>=3
            P,Q=points[:2]
            assert any((x-P[0])*(Q[1]-P[1]) != (y-P[1])*(Q[0]-P[0]) for x,y in points)
        if not panel.thin() and got['rank']==1 and len(thick_rank1)<4:
            thick_rank1.append(dict(N=N,a=a,b=b,M=M,a0=lat.a0,count=len(points),line=got['line']))
        counts[str(got['rank'])]=counts.get(str(got['rank']),0)+1;panels+=1
    # Specific formerly dangerous vertical and three-point panels.
    for N,a,b,M,a0 in [(4627,2,4,17,3),(2128,28,38,5,3)]:
        lat=next(x for x in lattices(N,M) if x.a0==a0)
        got=panel_moments(Panel(N,a,b,lat))
        assert got['rank']==1
    # Huge moments: only bit length should affect recursion, not n/denominator.
    huge=floor_moments(10**100,10**99+7,-10**110+31,10**105-29)
    fa,fb=1,1
    for _ in range(1500):fa,fb=fb,fa+fb
    chain=floor_moments(2*fb,fb,fa,0)
    assert chain[0,0]==2*fb
    assert huge[0,0]==10**100
    return dict(exhaustive_floor_cases=exact,random_floor_cases=randoms,
                brute_panel_cases=panels,panel_ranks=counts,thick_rank1_examples=thick_rank1,
                huge_input_decimal_digits=110,huge_max_output_decimal_digits=max(len(str(abs(v))) for v in huge.values()),
                long_euclidean_fibonacci_index=1502,long_euclidean_modulus_bits=fb.bit_length())

if __name__=='__main__':print(json.dumps(main(),indent=2))
