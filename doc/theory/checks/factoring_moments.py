"""Exact Euclidean floor moments and covariance certificates for rational panels.

No lattice-point enumeration is used by floor_moments or panel_moments.
All moments with p+q<=3 are closed under the reciprocal Euclidean recursion.
"""
from math import comb, gcd

KEYS = tuple((p,q) for p in range(4) for q in range(4-p))
PREFIX_COEFFS = {0:(1,{0:1,1:1}),1:(2,{1:1,2:1}),2:(6,{1:1,2:3,3:2})}


def powers(n):
    """Sums i**p for 0<=i<n, p=0..3."""
    assert n>=0
    a=n*(n-1)//2
    return (n,a,n*(n-1)*(2*n-1)//6,a*a)


def floor_moments(n,m,a,b):
    """dict[(p,q)]=sum(i**p*floor((a*i+b)/m)**q), 0<=i<n,p+q<=3.

    n>=0,m>0; a,b may be negative. The empty sum is zero, including (0,0).
    An explicit stack avoids Python's recursion-depth ceiling on long inputs.
    """
    assert n>=0 and m>0
    frames=[]
    while True:
        if n==0:
            out={(p,q):0 for p,q in KEYS}
            break
        sp=powers(n)
        qa,aa=divmod(a,m);qb,bb=divmod(b,m)
        if qa or qb:
            frames.append(('affine',qa,qb))
            a,b=aa,bb
            continue
        # Here 0<=a,b<m. Transpose the integer columns of the floor graph.
        Y=(a*(n-1)+b)//m
        if Y==0:
            out={(p,q):(sp[p] if q==0 else 0) for p,q in KEYS}
            break
        assert a>0
        frames.append(('reciprocal',sp,Y))
        n,m,a,b=Y,a,m,m-b-1
    while frames:
        kind,arg1,arg2=frames.pop()
        base=out
        if kind=='affine':
            qa,qb=arg1,arg2
            out={}
            for p,q in KEYS:
                value=0
                for j in range(q+1):
                    for k in range(q-j+1):
                        coef=comb(q,j)*comb(q-j,k)*qa**k*qb**(q-j-k)
                        value+=coef*base[p+k,j]
                out[p,q]=value
        else:
            sp,Y=arg1,arg2
            out={(p,q):(sp[p] if q==0 else 0) for p,q in KEYS}
            for p,q in KEYS:
                if q==0:continue
                den,coeffs=PREFIX_COEFFS[p]
                numerator=sum(comb(q,j)*coef*base[j,k]
                              for j in range(q) for k,coef in coeffs.items())
                assert numerator%den==0
                out[p,q]=sp[p]*Y**q-numerator//den
    return out


def line_moments(lo,hi,line):
    """Moments sum(u**p*floor(line(u))**q) on a signed integer interval."""
    a,b,m=line
    if hi<lo:return {(p,q):0 for p,q in KEYS}
    raw=floor_moments(hi-lo+1,m,a,a*lo+b)
    return {(p,q):sum(comb(p,k)*lo**(p-k)*raw[k,q] for k in range(p+1))
            for p,q in KEYS}


def strip_moments(lo,hi,upper,neg_lower):
    """Return lattice moments in u,v for ceil(lower(u))<=v<=floor(upper(u))."""
    names=('count','Su','Sv','Suu','Suv','Svv')
    if hi<lo:return dict.fromkeys(names,0)
    F=line_moments(lo,hi,upper);G=line_moments(lo,hi,neg_lower)
    C=F[0,1]+G[0,1]+F[0,0]
    Su=F[1,1]+G[1,1]+F[1,0]
    Suu=F[2,1]+G[2,1]+F[2,0]
    v2=F[0,2]+F[0,1]-G[0,2]-G[0,1]
    uv2=F[1,2]+F[1,1]-G[1,2]-G[1,1]
    vv6=2*(F[0,3]+G[0,3])+3*(F[0,2]+G[0,2])+F[0,1]+G[0,1]
    assert v2%2==0 and uv2%2==0 and vv6%6==0
    assert C>=0
    return dict(count=C,Su=Su,Sv=v2//2,Suu=Suu,Suv=uv2//2,Svv=vv6//6)


def panel_moments(panel):
    """Accept symbolic_factor.Panel; return exact lattice and physical moments.

    Required fields: lo,hi,split,upper,neg_lower_left,neg_lower_right,lattice.
    lattice needs modulus,a0,ybase,slope. No thinness assumption is imposed.
    Keys count,Sx,Sy,Sxx,Sxy,Syy are the physical moments; Su,Sv,... are
    lattice-coordinate moments. rank is 0 for zero/one distinct point, 1 for
    a nontrivial line, and 2 otherwise. line is a primitive (A,B,C) for
    A*x+B*y=C when rank1, or a vertical line through the point when rank0.
    """
    left=strip_moments(panel.lo,min(panel.hi,panel.split),panel.upper,panel.neg_lower_left)
    right=strip_moments(max(panel.lo,panel.split+1),panel.hi,panel.upper,panel.neg_lower_right)
    raw={name:left[name]+right[name] for name in left}
    n,u,v,uu,uv,vv=(raw[k] for k in ('count','Su','Sv','Suu','Suv','Svv'))
    lat=panel.lattice
    A,B,C,D,E=lat.a0,lat.modulus,lat.ybase,lat.modulus*lat.slope,lat.modulus**2
    raw.update(Sx=A*n+B*u,Sy=C*n+D*u+E*v,
               Sxx=A*A*n+2*A*B*u+B*B*uu,
               Sxy=A*C*n+(A*D+B*C)*u+B*D*uu+A*E*v+B*E*uv,
               Syy=C*C*n+2*C*D*u+2*C*E*v+D*D*uu+2*D*E*uv+E*E*vv)
    V_u=n*uu-u*u;V_v=n*vv-v*v;Cov=n*uv-u*v
    det=V_u*V_v-Cov*Cov
    assert V_u>=0 and V_v>=0 and det>=0
    raw.update(Vu=V_u,Vv=V_v,Cov=Cov,covariance_det=det)
    if n==0:
        raw.update(rank=0,line=None)
    elif det:
        raw.update(rank=2,line=None)
    elif V_u:
        # Cov*u-V_u*v = Suv*Su-Suu*Sv, transformed into physical coordinates.
        ca,cb,cc=Cov,-V_u,uv*u-uu*v
        pa=ca*lat.modulus-cb*lat.slope
        pb=cb
        pc=cc*lat.modulus**2+pa*lat.a0+cb*lat.ybase
        g=gcd(gcd(abs(pa),abs(pb)),abs(pc))
        pa,pb,pc=pa//g,pb//g,pc//g
        if pa<0 or pa==0 and pb<0:pa,pb,pc=-pa,-pb,-pc
        raw.update(rank=1,line=(pa,pb,pc))
    else:
        # All candidates have one x-coordinate; a single point is covered too.
        assert raw['Sx']%n==0
        raw.update(rank=1 if V_v else 0,line=(1,0,raw['Sx']//n))
    return raw
