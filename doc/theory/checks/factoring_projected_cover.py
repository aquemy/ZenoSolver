"""Checked curve-level covers on the projection of modular triangle support.

The checker reconstructs physical differences and uses point-count existence,
not the generator's distinct-column formula. It shares the existing exact count,
sign-run and root-isolation primitives. This is not a complete factorer.
"""
from fractions import Fraction

from factoring_hyperbola_closure import _validate, _integer_levels, _quotient_polynomial
from factoring_line_peeling import identity, integer, require
from factoring_projection_support import ProjectionSupport
from factoring_quadratic_closure import integer_polynomial_roots, sign_runs
from factoring_quadratic_support import QuadraticSupport


def close_projected_cover(panel, coefficients, kind='quadratic', cap=52, context=None):
    _validate(panel)
    require(kind in ('affine', 'quadratic') and integer(cap) and cap >= 1)
    require(type(coefficients) in (tuple, list) and len(coefficients) == 4
            and all(integer(x) for x in coefficients) and any(coefficients[1:]))
    _quotient_polynomial(panel, coefficients)  # Require integrality at actual factors.
    if kind == 'quadratic':
        if context is None:
            context = QuadraticSupport(panel.n, panel.lattice.modulus, panel.lattice.a0)
    else:
        require(context is None)
    projection = ProjectionSupport(panel, context)
    bounds = projection.hyperbola_range(coefficients)
    lower, upper = (1, 0) if bounds is None else _integer_levels(*bounds)
    if max(0, upper-lower+1) > cap:
        return dict(status='unresolved', certificate=None, work=projection.report())
    certificate = dict(schema_version=1, kind='projected-hyperbola',
                       support_kind=kind, panel=identity(panel), level_budget=cap,
                       coefficients=list(coefficients), levels=list(range(lower, upper+1)))
    return dict(status='closed', certificate=certificate, work=projection.report())


def _checked_range(panel, coefficients, kind):
    """Fresh support context; binary existence searches never call projection."""
    n, lat = panel.n, panel.lattice
    m, r, lam, y0 = lat.modulus, lat.a0, lat.slope, lat.ybase
    context = QuadraticSupport(n, m, r) if kind == 'quadratic' else None
    if panel.hi < panel.lo:
        return None
    def exists(lo, hi):
        return (context.count(panel, 'lifted', lo, hi) if context else panel.count(lo, hi)) > 0
    a, b, c, d = coefficients
    z0, z1, z2 = r*(r+m), m*(2*r+m), m*m
    t0, t1 = m*m*(c+b)-d*m*lam, 2*m*m*c
    difference = (z0*t0-d*n*m, z0*t1+z1*t0, z1*t1+z2*t0, z2*t1)
    runs = sign_runs(difference, panel.lo, panel.hi-1)
    pieces = [(lo, hi+1) for lo, hi, _ in runs] or [(panel.lo, panel.hi)]
    endpoints = set()
    for start, stop in pieces:
        if not exists(start, stop):
            continue
        lo, hi = start, stop
        while lo < hi:
            mid = (lo+hi)//2
            if exists(start, mid):
                hi = mid
            else:
                lo = mid+1
        endpoints.add(lo)
        lo, hi = start, stop
        while lo < hi:
            mid = (lo+hi+1)//2
            if exists(mid, stop):
                lo = mid
            else:
                hi = mid-1
        endpoints.add(lo)
    if not endpoints:
        return None
    values = []
    for u in endpoints:
        x = r+m*u
        v = (Fraction(n, x)-y0-m*lam*u)/(m*m)
        values.append((a+b*u+c*u*u+d*v)/m)
    return min(values), max(values)


def verify_projected_cover(panel, certificate):
    try:
        _validate(panel)
        require(all(type(getattr(panel, name)) is tuple
                    and len(getattr(panel, name)) == 3
                    and all(integer(v) for v in getattr(panel, name))
                    for name in ('upper','neg_lower_left','neg_lower_right')),
                'nonintegral panel bounds')
        require(type(certificate) is dict and set(certificate) == {
            'schema_version','kind','support_kind','panel','level_budget','coefficients','levels'})
        require(integer(certificate['schema_version']) and certificate['schema_version'] == 1)
        require(certificate['kind'] == 'projected-hyperbola')
        kind = certificate['support_kind']
        require(kind in ('affine','quadratic'))
        require(type(certificate['panel']) is list and all(integer(x) for x in certificate['panel'])
                and certificate['panel'] == identity(panel))
        cap = certificate['level_budget']
        require(integer(cap) and cap >= 1)
        cs = certificate['coefficients']
        require(type(cs) is list and len(cs) == 4 and all(integer(x) for x in cs)
                and any(cs[1:]), 'invalid or constant coefficients')
        a,b,c,d = cs
        n, lat = panel.n, panel.lattice
        m,r,lam,y0 = lat.modulus,lat.a0,lat.slope,lat.ybase
        require((r*y0-n) % (m*m) == 0 and (r*lam+y0) % m == 0)
        constant,linear = (r*y0-n)//(m*m),(r*lam+y0)//m
        require((r*a-d*constant) % m == 0 and (r*b-d*linear) % m == 0
                and (r*c-d*lam) % m == 0, 'curve is not integral at factors')
        bounds = _checked_range(panel, cs, kind)
        lower,upper = (1,0) if bounds is None else _integer_levels(*bounds)
        ks = certificate['levels']
        require(type(ks) is list and all(integer(x) for x in ks) and len(ks) <= cap)
        return len(ks) == max(0,upper-lower+1) and all(k == lower+i for i,k in enumerate(ks))
    except (AttributeError,KeyError,IndexError,TypeError,ValueError,ZeroDivisionError):
        return False


def recover_projected_factors(panel, certificate):
    require(verify_projected_cover(panel, certificate), 'invalid projected cover')
    a,b,c,d = certificate['coefficients']
    n, lat = panel.n, panel.lattice
    m,r,y0,lam = lat.modulus,lat.a0,lat.ybase,lat.slope
    found = set()
    for k in certificate['levels']:
        # Clear M^3*x in h(u)=k using physical coordinates.
        polynomial = (m*m*r*a-d*r*y0+d*n-k*m**3*r,
                      m**3*a+m*m*r*b-d*m*y0-d*m*r*lam-k*m**4,
                      m**3*b+m*m*r*c-d*m*m*lam,m**3*c)
        for u in integer_polynomial_roots(polynomial,panel.lo,panel.hi):
            x = r+m*u
            if 1 < x < n and n % x == 0 and panel.contains((x,n//x)):
                found.add(x)
    return sorted(found)
