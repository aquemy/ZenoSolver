"""Exact modular-lattice triangle factoring with inspectable batch certificates.

The algorithm does not enumerate precomputed factor pairs. It replaces thin
hyperbola panels by at most two line/curve intersection candidates. Its
worst-case bound is pseudo-polynomial; novelty is not asserted here.
"""
from dataclasses import dataclass, asdict
from math import gcd, isqrt
from random import Random
from pathlib import Path
from time import perf_counter
import json


def ceildiv(a, b):
    assert b > 0
    return -((-a)//b)


def ceil_cuberoot(n):
    lo, hi = 0, 1 << ((n.bit_length()+2)//3)
    while lo < hi:
        mid = (lo+hi)//2
        if mid**3 >= n:
            hi = mid
        else:
            lo = mid+1
    return lo


def floor_sum(n, modulus, slope, intercept):
    """Sum floor((slope*i+intercept)/modulus), 0<=i<n, using Euclid."""
    assert n >= 0 and modulus > 0
    qa, slope = divmod(slope, modulus)
    qb, intercept = divmod(intercept, modulus)
    result = qa*n*(n-1)//2 + qb*n
    while True:
        qa, slope = divmod(slope, modulus)
        qb, intercept = divmod(intercept, modulus)
        result += qa*n*(n-1)//2 + qb*n
        top = slope*n+intercept
        if top < modulus:
            return result
        n, intercept = divmod(top, modulus)
        modulus, slope = slope, modulus


def line_sum(lo, hi, slope, intercept, denominator):
    if hi < lo:
        return 0
    return floor_sum(hi-lo+1, denominator, slope, slope*lo+intercept)


@dataclass(frozen=True)
class ResidueLattice:
    modulus: int
    a0: int
    b0: int
    slope: int
    intercept: int

    @property
    def ybase(self):
        return self.b0+self.modulus*self.intercept

    def point(self, u, v):
        m = self.modulus
        return self.a0+m*u, self.ybase+m*self.slope*u+m*m*v

    def contains(self, x, y):
        m = self.modulus
        if (x-self.a0) % m:
            return False
        u = (x-self.a0)//m
        return (y-self.ybase-m*self.slope*u) % (m*m) == 0


def lattices(n, modulus):
    if modulus == 1:
        return [ResidueLattice(1, 0, 0, 0, 0)]
    assert gcd(n, modulus) == 1
    result = []
    for a in range(1, modulus):
        if gcd(a, modulus) != 1:
            continue
        inverse = pow(a, -1, modulus)
        b = n*inverse % modulus
        c = (n-a*b)//modulus
        result.append(ResidueLattice(modulus, a, b,
                                     -b*inverse % modulus, c*inverse % modulus))
    return result


def lattice_for_residue(n, modulus, residue):
    """Construct one suffix lattice, without enumerating all unit residues."""
    if modulus == 1:
        if residue != 0:
            raise ValueError('invalid residue')
        return ResidueLattice(1, 0, 0, 0, 0)
    if modulus < 1 or not 0 <= residue < modulus or gcd(residue, modulus) != 1 or gcd(n, modulus) != 1:
        raise ValueError('invalid unit residue')
    inverse = pow(residue, -1, modulus)
    other = n*inverse % modulus
    carry = (n-residue*other)//modulus
    return ResidueLattice(modulus, residue, other, -other*inverse % modulus,
                          carry*inverse % modulus)


class Panel:
    def __init__(self, n, left, right, lattice):
        assert 1 <= left < right
        self.n, self.left, self.right, self.lattice = n, left, right, lattice
        m, a0, slope, ybase = lattice.modulus, lattice.a0, lattice.slope, lattice.ybase
        self.lo, self.hi = ceildiv(left-a0, m), (right-a0)//m
        self.split = (2*left*right-a0*(left+right))//(m*(left+right))
        self.upper = (-n*m-left*right*m*slope,
                      n*(left+right-a0)-left*right*ybase, left*right*m*m)
        self.neg_lower_left = (n*m+left*left*m*slope,
                               n*(a0-2*left)+left*left*ybase, left*left*m*m)
        self.neg_lower_right = (n*m+right*right*m*slope,
                                n*(a0-2*right)+right*right*ybase, right*right*m*m)
        self.count_calls = 0

    def thin(self):
        a, b, m = self.left, self.right, self.lattice.modulus
        return self.n*(b-a)**3 < m**3*a*b*(a+b)

    def count(self, lo=None, hi=None):
        self.count_calls += 1
        lo = self.lo if lo is None else max(lo, self.lo)
        hi = self.hi if hi is None else min(hi, self.hi)
        if hi < lo:
            return 0
        value = line_sum(lo, hi, *self.upper)
        value += line_sum(lo, min(hi, self.split), *self.neg_lower_left)
        value += line_sum(max(lo, self.split+1), hi, *self.neg_lower_right)
        value += hi-lo+1
        assert value >= 0
        return value

    def vertical(self, u):
        upper = (self.upper[0]*u+self.upper[1])//self.upper[2]
        lower_line = self.neg_lower_left if u <= self.split else self.neg_lower_right
        lower = -((lower_line[0]*u+lower_line[1])//lower_line[2])
        return lower, upper

    def select(self, rank):
        assert rank >= 1
        lo, hi = self.lo, self.hi
        while lo < hi:
            mid = (lo+hi)//2
            if self.count(self.lo, mid) >= rank:
                hi = mid
            else:
                lo = mid+1
        before = self.count(self.lo, lo-1)
        lower, upper = self.vertical(lo)
        v = lower+rank-before-1
        assert lower <= v <= upper
        return self.lattice.point(lo, v)

    def count_points(self):
        """Public whole-panel cardinality API; no point enumeration."""
        return self.count()

    def first_points(self, limit=2):
        """Public rank/select API, in increasing lattice (u,v) order."""
        count = self.count()
        return [self.select(rank) for rank in range(1, min(limit, count)+1)]

    def sampled_contacts(self):
        if self.lo > self.hi:
            return []
        candidates = {self.lo, self.hi, (self.lo+self.hi)//2,
                      (3*self.lo+self.hi)//4, (self.lo+3*self.hi)//4}
        points = []
        for u in sorted(candidates):
            lower, upper = self.vertical(u)
            for v in range(lower, min(upper, lower+1)+1):
                points.append(self.lattice.point(u, v))
                if len(points) == 2:
                    return points
        return points

    def contains(self, point):
        x, y = point
        n, a, b = self.n, self.left, self.right
        return (a <= x <= b and self.lattice.contains(x, y)
                and a*b*y <= n*(a+b-x)
                and a*a*y >= n*(2*a-x)
                and b*b*y >= n*(2*b-x))


def line_candidates(n, points):
    """Intersect the line through two distinct lattice contacts with xy=n."""
    (x1, y1), (x2, y2) = points
    assert (x1, y1) != (x2, y2)
    a, b = y1-y2, x2-x1
    c = a*x1+b*y1
    common = gcd(gcd(abs(a), abs(b)), abs(c))
    a, b, c = a//common, b//common, c//common
    return intersect_line(n, (a, b, c)), (a, b, c)


def intersect_line(n, line):
    """All integer lattice-point x coordinates on xy=n and A*x+B*y=C."""
    a, b, c = line
    assert a or b
    if b == 0:
        if c % a:
            return []
        x = c//a
        return [x] if x and n % x == 0 else []
    if a == 0:
        if c % b:
            return []
        y = c//b
        return [n//y] if y and n % y == 0 else []
    discriminant = c*c-4*a*b*n
    if discriminant < 0:
        return []
    root = isqrt(discriminant)
    if root*root != discriminant:
        return []
    candidates = sorted({(c+sign*root)//(2*a) for sign in (-1, 1)
                         if (c+sign*root) % (2*a) == 0})
    return [x for x in candidates if x and n % x == 0]


def solve_panel(panel):
    assert panel.thin()
    points = panel.sampled_contacts()
    count = None
    if len(points) < 2:
        count = panel.count()
        if count == 0:
            return None, {'kind': 'empty', 'count': 0, 'points': []}
        points = [panel.select(i) for i in range(1, min(2, count)+1)]
    assert all(panel.contains(p) for p in points)
    if len(points) == 1:
        candidates = [points[0][0]] if points[0][0]*points[0][1] == panel.n else []
        line = None
        kind = 'singleton'
    else:
        candidates, line = line_candidates(panel.n, points)
        kind = 'line'
    valid = [x for x in candidates if 1 < x < panel.n and panel.n % x == 0
             and panel.contains((x, panel.n//x))]
    certificate = {'kind': kind, 'count': count, 'points': points,
                   'line': line, 'quadratic_candidates': candidates}
    return (min(valid) if valid else None), certificate


def auto_modulus(limit):
    product, primes = 1, []
    candidate = 2
    while True:
        prime = all(candidate % p for p in primes if p*p <= candidate)
        if prime:
            if product*candidate > limit:
                return product
            primes.append(candidate)
            product *= candidate
        candidate += 1


def factor(n, modulus='auto', trace=False):
    if not isinstance(n, int) or n < 2:
        raise ValueError('n must be an integer at least 2')
    started = perf_counter()
    stats = {'n': n, 'trial_divisions': 0, 'suffix_classes': 0, 'panels': 0,
             'empty_panels': 0, 'singleton_panels': 0, 'line_panels': 0,
             'sampled_line_panels': 0, 'count_calls': 0, 'eligible_abscissas': 0,
             'quadratic_candidates': 0}
    records = []
    def done(found, reason):
        assert found is None or 1 < found < n and n % found == 0
        stats['seconds'] = perf_counter()-started
        return {'factor': found, 'cofactor': n//found if found else None,
                'reason': reason, 'stats': stats, 'panels': records}
    if n % 2 == 0:
        return done(2 if n > 2 else None, 'even')
    square = isqrt(n)
    if square*square == n:
        return done(square, 'square')
    radius = ceil_cuberoot(n)
    m = auto_modulus(radius) if modulus == 'auto' else int(modulus)
    if m < 1:
        raise ValueError('modulus must be positive')
    common = gcd(n, m)
    if 1 < common < n:
        return done(common, 'modulus_gcd')
    if common == n:
        m = 1
    start = max(2, ceildiv(radius, m))
    stats.update({'modulus': m, 'cube_radius': radius, 'panel_start': start})
    for divisor in range(3, min(start, square+1), 2):
        stats['trial_divisions'] += 1
        if n % divisor == 0:
            return done(divisor, 'small_divisor')
    classes = lattices(n, m)
    stats['suffix_classes'] = len(classes)
    for lattice in classes:
        left = start
        while left <= square:
            if left == square:
                # One final abscissa is cheaper than a degenerate triangle.
                if lattice.contains(left, n//left) and n % left == 0:
                    return done(left, 'last_abscissa')
                if trace:
                    records.append({'left': left, 'right': left,
                                    'lattice': asdict(lattice), 'kind': 'last_abscissa'})
                break
            width = max(1, left*m//radius)
            right = min(square, left+width)
            panel = Panel(n, left, right, lattice)
            stats['panels'] += 1
            stats['eligible_abscissas'] += max(0, panel.hi-panel.lo+1)
            found, certificate = solve_panel(panel)
            stats[certificate['kind']+'_panels'] += 1
            stats['sampled_line_panels'] += certificate['kind'] == 'line' and certificate['count'] is None
            stats['count_calls'] += panel.count_calls
            stats['quadratic_candidates'] += len(certificate.get('quadratic_candidates', []))
            if trace:
                records.append({'left': left, 'right': right, 'lattice': asdict(lattice), **certificate})
            if found:
                return done(found, 'certified_panel')
            left = right+1
    return done(None, 'exhausted_complete_cover')


def oracle(n):
    return next((d for d in range(2, isqrt(n)+1) if n % d == 0), None)


def verify_panel_record(n, record):
    try:
        require(is_integer(n) and n >= 2)
        lattice = ResidueLattice(**record['lattice'])
        require(all(is_integer(x) for x in asdict(lattice).values()))
        require(lattice.modulus > 0)
        require(lattice == lattice_for_residue(n, lattice.modulus, lattice.a0))
        a, b = record['left'], record['right']
        require(is_integer(a) and is_integer(b) and 2 <= a <= b <= isqrt(n))
        if a == b:
            require(record['kind'] == 'last_abscissa')
            return n % a != 0 or not lattice.contains(a, n//a)
        panel = Panel(n, a, b, lattice)
        require(panel.thin())
        points = [tuple(p) for p in record['points']]
        require(all(len(p) == 2 and all(is_integer(x) for x in p)
                    and panel.contains(p) for p in points))
        if record['kind'] == 'empty':
            require(panel.count() == 0)
            return True
        if record['kind'] == 'singleton':
            require(panel.count() == 1 and len(points) == 1)
            return points[0][0]*points[0][1] != n
        require(record['kind'] == 'line' and len(points) == 2 and points[0] != points[1])
        candidates, line = line_candidates(n, points)
        require(tuple(record['line']) == line)
        return not any(1 < x < n and n % x == 0 and panel.contains((x, n//x)) for x in candidates)
    except (AssertionError, KeyError, IndexError, TypeError, ValueError, ZeroDivisionError):
        return False


def is_integer(value):
    return isinstance(value, int) and not isinstance(value, bool)


def require(condition):
    """Explicit trust check, deliberately independent of Python assert mode."""
    if not condition:
        raise ValueError('invalid certificate')


def verify_result(n, result):
    """Check a factor, or every leaf and coverage of a full negative trace.

    The complete-cover checker recomputes all lattice/geometry quantities;
    search statistics are not used as evidence. It shares exact floor-sum
    arithmetic with the search; validation also has direct-enumeration oracles.
    """
    try:
        require(is_integer(n) and n >= 2 and result['stats']['n'] == n)
        found = result['factor']
        if found is not None:
            return (is_integer(found) and 1 < found < n and n % found == 0
                    and is_integer(result['cofactor']) and result['cofactor'] == n//found)
        require(result['cofactor'] is None)
        if n == 2:
            return result['reason'] == 'even'
        if n < 2 or n % 2 == 0 or isqrt(n)**2 == n:
            return False
        require(result['reason'] == 'exhausted_complete_cover')
        radius = ceil_cuberoot(n)
        m = result['stats']['modulus']
        require(is_integer(m) and m > 0 and gcd(n, m) == 1)
        start = max(2, ceildiv(radius, m))
        square = isqrt(n)
        require(all(n % d for d in range(3, min(start, square+1), 2)))
        records, index = result['panels'], 0
        for lattice in lattices(n, m):
            left = start
            while left <= square:
                right = min(square, left+max(1, left*m//radius))
                record = records[index]
                require(record['left'] == left and record['right'] == right)
                require(record['lattice'] == asdict(lattice))
                require(verify_panel_record(n, record))
                index += 1
                left = right+1
        return index == len(records)
    except (AssertionError, KeyError, IndexError, TypeError, ValueError, ZeroDivisionError):
        return False


def validate():
    rng = Random(20261202)
    for _ in range(1000):
        count, m, a, b = rng.randrange(51), rng.randrange(1, 51), rng.randrange(-200, 201), rng.randrange(-200, 201)
        assert floor_sum(count, m, a, b) == sum((a*i+b)//m for i in range(count))
    panel_checks = 0
    vertical_contacts = 0
    for n, expected in ((101123, None), (101125, 5)):
        lattice = next(item for item in lattices(n, 38) if item.a0 == 5)
        panel = Panel(n, 4, 7, lattice)
        found, certificate = solve_panel(panel)
        assert panel.thin() and panel.count() == 2
        assert certificate['points'][0][0] == certificate['points'][1][0] == 5
        assert found == expected
        vertical_contacts += 1
    for _ in range(1000):
        n = rng.randrange(10, 10000) | 1
        m = rng.choice((1, 2, 6, 30))
        if gcd(n, m) != 1:
            continue
        lattice = rng.choice(lattices(n, m))
        a = rng.randrange(2, isqrt(n)+1)
        b = a+rng.randrange(1, 15)
        panel = Panel(n, a, b, lattice)
        brute = []
        for u in range(panel.lo, panel.hi+1):
            lo, hi = panel.vertical(u)
            # Direct original-coordinate inequalities independently check bounds.
            x = lattice.a0+m*u
            original_lo = max(ceildiv(n*(2*a-x), a*a), ceildiv(n*(2*b-x), b*b))
            original_hi = n*(a+b-x)//(a*b)
            yshift = lattice.ybase+m*lattice.slope*u
            assert lo == ceildiv(original_lo-yshift, m*m)
            assert hi == (original_hi-yshift)//(m*m)
            brute += [lattice.point(u, v) for v in range(lo, hi+1)]
        assert panel.count() == len(brute)
        for rank in {1, 2, len(brute)}:
            if 1 <= rank <= len(brute):
                assert panel.select(rank) == brute[rank-1]
        if panel.thin():
            found, certificate = solve_panel(panel)
            expected = [x for x, y in brute if x*y == n and 1 < x < n]
            assert (found is not None) == bool(expected)
            if len(certificate['points']) == 2:
                vertical_contacts += certificate['points'][0][0] == certificate['points'][1][0]
        panel_checks += 1
    targets = 0
    for n in range(2, 5001):
        expected = oracle(n)
        for m in ('auto', 1, 2, 6, 30):
            result = factor(n, m)
            assert (result['factor'] is None) == (expected is None), (n, m, result, expected)
            targets += 1
    examples = []
    for n in (1009, 10007, 1000003, 101909, 1009033297, 1000000007):
        expected = oracle(n)
        for m in ('auto', 1, 30, 210):
            result = factor(n, m, trace=True)
            assert (result['factor'] is None) == (expected is None)
            assert verify_result(n, result)
            for record in result['panels']:
                empty = verify_panel_record(n, record)
                if not empty:
                    assert result['factor'] is not None
            examples.append(result)
    return {'validation': {'signed_floor_sums': 1000, 'direct_lattice_panels': panel_checks,
                           'vertical_line_controls': vertical_contacts,
                           'factor_search_runs': targets,
                           'consecutive_targets': '2..5000'}, 'examples': examples}


if __name__ == '__main__':
    result = validate()
    output = Path(__file__).with_name('results.json')
    output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result['validation'], indent=2))
    for example in result['examples']:
        print(json.dumps({k: example[k] for k in ('factor', 'cofactor', 'reason', 'stats')}))
