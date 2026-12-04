"""Grid-free fine covers from continued fractions and an analytic radius.

All parameters are fixed from N. This constructs a checkable geometric cover,
not a complete factorer. No dense grid, width reduction, or factor labels are
used. The eventual arithmetic is the existing shared geometric batch.
"""
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt

from factoring_global_cover import mask
from factoring_global_cover_fast import fast_normal_row
from factoring_line_peeling import integer, require


def _observe(work, *values):
    work['peak_integer_bits'] = max(work['peak_integer_bits'],
                                    *(abs(v).bit_length() for v in values))


def fifth_ceiling(n, work=None):
    require(integer(n) and n >= 0)
    work = Counter() if work is None else work
    work['fifth_root_queries'] += 1
    if n == 0:
        return 0
    low, high = 0, 1 << ((n.bit_length()+4)//5)
    while low+1 < high:
        middle = (low+high)//2
        power = middle**5
        work['fifth_root_trials'] += 1
        _observe(work, middle, power)
        if power >= n:
            high = middle
        else:
            low = middle
    return high


def bounded_convergent(numerator, denominator, cap, work=None):
    """Last ordinary convergent with positive denominator <=cap.

    The exact terminal rational is accepted when its denominator is admissible.
    No semiconvergent optimization or repeated approximation query is hidden.
    """
    require(all(integer(v) for v in (numerator, denominator, cap))
            and numerator > 0 and denominator > 0 and cap >= 1)
    work = Counter() if work is None else work
    work['cf_queries'] += 1
    p0, p1, q0, q1 = 0, 1, 1, 0
    x, y = numerator, denominator
    while True:
        quotient, remainder = divmod(x, y)
        work['cf_divisions'] += 1
        work['cf_partial_quotient_bits'] += quotient.bit_length()
        p2, q2 = quotient*p1+p0, quotient*q1+q0
        work['cf_convergents_formed'] += 1
        _observe(work, x, y, quotient, p2, q2)
        if q2 > cap:
            work['cf_denominator_stops'] += 1
            return p1, q1
        p0, p1, q0, q1 = p1, p2, q1, q2
        if not remainder:
            work['cf_exact_stops'] += 1
            return p1, q1
        x, y = y, remainder


def safe_radius(n, left, normal, width, work=None):
    """Maximal integer radius satisfying the stated sufficient width bound."""
    require(all(integer(v) for v in (n, left, width)) and n > 0
            and left > 0 and width >= 0)
    require(type(normal) in (tuple, list) and len(normal) == 2
            and all(integer(v) for v in normal) and any(normal))
    work = Counter() if work is None else work
    a, b = normal
    physical_a = 2*a-b
    residual = abs(physical_a*left*left-b*n)
    linear, quadratic, bound = residual*left, abs(b)*n, 4*width*left**3
    work['analytic_radius_queries'] += 1
    if quadratic:
        discriminant = linear*linear+4*quadratic*bound
        root = isqrt(discriminant)
        radius = (root-linear)//(2*quadratic)
        work['radius_integer_sqrts'] += 1
        work['radius_sqrt_input_bits'] += discriminant.bit_length()
        _observe(work, discriminant, root)
    else:
        require(linear > 0)
        radius = bound//linear
        work['linear_radius_divisions'] += 1
    _observe(work, residual, linear, quadratic, bound, radius)
    return radius, residual


def prepare(n):
    """Fixed policy: J=fifth ceiling; one prefix, then CF endpoint jumps."""
    require(integer(n) and n >= 7 and gcd(n, 30) == 1)
    work = Counter(width_reductions=0, endpoint_searches=0,
                   projection_queries=0, output_panels=0,
                   coordinate_prefixes=0, cf_panels=0)
    work['input_bits'] = n.bit_length()
    limit = isqrt(n)
    work['search_limit_integer_sqrts'] += 1
    j = fifth_ceiling(n, work)
    prefix_end = min(limit, 2*j*j)
    _observe(work, n, limit, 2*j*j)
    panels = []
    left = 2
    while left <= limit:
        if not panels:
            right, normal = prefix_end, (1, 0)
            record = dict(kind='coordinate_prefix', cap=None,
                          residual=None, radius=None)
            work['coordinate_prefixes'] += 1
        else:
            cap = (left+j*j-1)//(j*j)
            a, b = bounded_convergent(n+left*left, 2*left*left, cap, work)
            normal = (a, b)
            radius, residual = safe_radius(n, left, normal, j, work)
            require(radius >= left//j and radius > 0,
                    'analytic progress bound failed')
            right = min(limit, left+radius)
            record = dict(kind='cf', cap=cap, residual=residual, radius=radius)
            work['cf_panels'] += 1
        row = fast_normal_row(n, left, right, normal)
        _observe(work, *row, left, right)
        work['projection_queries'] += 1
        work['output_panels'] += 1
        panels.append(dict(left=left, right=right, normal=list(normal),
                           row=list(row), **record))
        left = right+1
    rows = [p['row'] for p in panels]
    selected = [list(r) for row in rows for r in mask(n, row)]
    total = sum(r[3] for r in selected)
    h = max(1, isqrt(total-1)+1 if total else 1)
    work['baby_budget_integer_sqrts'] += int(total > 0)
    giants = sum((r[3]+h-1)//h for r in selected)
    return dict(schema_version=1, n=n, policy='cf_tangent_v1', j=j,
                width_target=j, prefix_end=prefix_end, panels=panels,
                rows=rows, selected=selected, h=h, giants=giants,
                layer_total=total, proxy=h+len(rows)+giants, work=dict(work))


def verify_cover(n, result):
    """Physical Fraction projection and literal unit-image checker.

    This verifies complete cover and the analytic progress certificates, not
    that the recorded approximant is specifically the last convergent. Exact
    policy/counter reproduction is a separate deterministic replay check.
    """
    try:
        require(type(result) is dict and result['schema_version'] == 1
                and type(result['schema_version']) is int)
        require(integer(n) and n >= 7 and gcd(n, 30) == 1
                and integer(result['n']) and n == result['n'])
        require(result['policy'] == 'cf_tangent_v1')
        j = result['j']
        require(integer(j) and j >= 1 and (j-1)**5 < n <= j**5)
        require(integer(result['width_target']) and result['width_target'] == j)
        limit = isqrt(n)
        require(integer(result['prefix_end'])
                and result['prefix_end'] == min(limit, 2*j*j))
        require(type(result['panels']) is list and result['panels'])
        ybase = n % 4
        cursor, rows = 2, []
        for index, panel in enumerate(result['panels']):
            left, right = panel['left'], panel['right']
            normal = panel['normal']
            require(integer(left) and integer(right)
                    and left == cursor and left <= right <= limit)
            require(type(normal) is list and len(normal) == 2
                    and all(integer(v) for v in normal))
            a, b = normal
            require(gcd(a, b) == 1 and (a > 0 or a == 0 and b > 0))
            if index == 0:
                require(panel['kind'] == 'coordinate_prefix'
                        and normal == [1, 0] and right == result['prefix_end'])
                require(all(panel[k] is None for k in ('cap', 'residual', 'radius')))
            else:
                require(panel['kind'] == 'cf')
                cap, residual, radius = panel['cap'], panel['residual'], panel['radius']
                require(all(integer(v) for v in (cap, residual, radius)))
                require(cap == (left+j*j-1)//(j*j) and 1 <= b <= cap)
                require(residual == abs((2*a-b)*left*left-b*n))
                require(residual*cap <= 2*left*left)
                bound = 4*j*left**3
                def value(delta):
                    return b*n*delta*delta+residual*left*delta
                require(radius >= left//j and radius > 0
                        and value(radius) <= bound < value(radius+1))
                require(right == min(limit, left+radius))
            physical_a, offset = 2*a-b, 2*a-b+b*ybase
            vertices = ((Fraction(left), Fraction(n, left)),
                        (Fraction(right), Fraction(n, right)),
                        (Fraction(2*left*right, left+right), Fraction(2*n, left+right)))
            values = [(physical_a*x+b*y-offset)/4 for x, y in vertices]
            lo, hi = min(values), max(values)
            lower, upper = -((-lo.numerator)//lo.denominator), hi.numerator//hi.denominator
            row = [physical_a, b, 4*lower+offset, max(0, upper-lower+1)]
            require(type(panel['row']) is list and all(integer(v) for v in panel['row'])
                    and panel['row'] == row)
            if index:
                require(hi-lo <= j and row[3] <= j+1)
            rows.append(row)
            cursor = right+1
        require(cursor == limit+1 and type(result['rows']) is list and result['rows'] == rows)
        units = [(x, y) for x in (1, 2) for y in (1, 2) if x*y % 3 == n % 3]
        selected = []
        for a, b, c, k in rows:
            for r in range(3):
                if r < k and any((a*x+b*y-c-4*r) % 3 == 0 for x, y in units):
                    selected.append([a, b, c+4*r, (k-1-r)//3+1])
        require(type(result['selected']) is list and result['selected'] == selected)
        require(all(all(integer(v) for v in row) for row in result['rows']+result['selected']))
        total = sum(row[3] for row in selected)
        h = result['h']
        require(integer(h) and h == max(1, isqrt(total-1)+1 if total else 1))
        giants = sum((row[3]+h-1)//h for row in selected)
        require(integer(result['layer_total']) and result['layer_total'] == total)
        require(integer(result['giants']) and result['giants'] == giants)
        require(integer(result['proxy']) and result['proxy'] == h+len(rows)+giants)
        return True
    except (ArithmeticError, AttributeError, IndexError, KeyError, TypeError, ValueError):
        return False
