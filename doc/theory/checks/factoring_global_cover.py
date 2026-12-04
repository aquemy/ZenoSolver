"""Exact finite cover diagnostic and directly queried reach portfolio.

All geometry is computed from N. The proxy counts selected physical families
and shared lists; acquisition counters and timings are separate. This module
makes no claim of a new factorer or a new complexity bound.
"""
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt

from factoring_form_compression import coalesce, _sweep_union
from factoring_global_batching import partition_intervals
from factoring_line_peeling import integer, require, triangle_vertices
from factoring_screened_search import _prepare_interval
from factoring_symbolic import Panel, lattice_for_residue
from factoring_width_closure import primitive


def mask(n, row):
    a, b, c, k = row
    possible = {(a*x+b*(n*x % 3)) % 3 for x in (1, 2)}
    return [(a, b, c+4*r, 1+(k-1-r)//3) for r in range(3)
            if r < k and (c+4*r) % 3 in possible]


def row_cost(n, row, h):
    return 1+sum((r[3]+h-1)//h for r in mask(n, row))


def normal_row(n, left, right, normal):
    """Generator projection in lattice coordinates; singleton is a point."""
    lat = lattice_for_residue(n, 2, 1)
    if left == right:
        u = Fraction(left-lat.a0, 2)
        v = (Fraction(n, left)-lat.ybase-2*lat.slope*u)/4
        vertices = [(u, v)]
    else:
        vertices = triangle_vertices(Panel(n, left, right, lat))
    a, b = normal
    values = [a*u+b*v for u, v in vertices]
    low, high = min(values), max(values)
    lower = -((-low.numerator)//low.denominator)
    upper = high.numerator//high.denominator
    physical_a = 2*a-b*lat.slope
    c = 4*lower+physical_a*lat.a0+b*lat.ybase
    return (physical_a, b, c, max(0, upper-lower+1))


def build_context(n):
    require(integer(n) and n >= 7 and gcd(n, 30) == 1)
    ends, panels, normals = {2, isqrt(n)+1}, [], {(1, 0), (0, 1)}
    work = Counter()
    lat = lattice_for_residue(n, 2, 1)
    for left, right in partition_intervals(n, 'dyadic'):
        ends.update((left, right+1, left+(right-left+1)//2))
        if left == right:
            normal = (1, 0)
            row = normal_row(n, left, right, normal)
        else:
            desc, row = _prepare_interval(n, left, right, lat, work, True)
            normal = tuple(desc['normal'])
        normals.add(primitive(normal))
        panels.append(dict(left=left, right=right, normal=list(normal), row=list(row)))
    normals.update(primitive((a, b)) for a in range(-2, 3) for b in range(-2, 3) if a or b)
    total = sum(r[3] for p in panels for r in mask(n, p['row']))
    h = max(1, isqrt(total-1)+1 if total else 1)
    return dict(n=n, endpoints=sorted(ends), normals=sorted(normals), h=h,
                coarse=panels, acquisition=dict(work))


class Oracle:
    """Explicitly counted geometry oracle, never assumed to be free."""
    def __init__(self, context):
        self.context, self.cache, self.work = context, {}, Counter()

    def edge(self, i, j):
        self.work['edge_requests'] += 1
        if (i, j) in self.cache:
            self.work['cache_hits'] += 1
            return self.cache[i, j]
        c = self.context
        require(0 <= i < j < len(c['endpoints']))
        left, right = c['endpoints'][i], c['endpoints'][j]-1
        choices = []
        for normal in c['normals']:
            row = normal_row(c['n'], left, right, normal)
            self.work['direction_evaluations'] += 1
            choices.append((row_cost(c['n'], row, c['h']), tuple(normal), row))
        cost, normal, row = min(choices)
        result = dict(i=i, j=j, left=left, right=right, normal=list(normal),
                      row=list(row), cost=cost)
        self.cache[i, j] = result
        self.work['interval_evaluations'] += 1
        return result

    def reach(self, i, budget):
        end = len(self.context['endpoints'])-1
        low, high = i, end+1
        while low+1 < high:
            middle = (low+high)//2
            if self.edge(i, middle)['cost'] <= budget:
                low = middle
            else:
                high = middle
        return low


def shortest_path(oracle):
    end = len(oracle.context['endpoints'])-1
    costs, previous = [0]+[None]*end, [None]*(end+1)
    for j in range(1, end+1):
        cost, i = min((costs[i]+oracle.edge(i, j)['cost'], i) for i in range(j))
        costs[j], previous[j] = cost, i
    panels, j = [], end
    while j:
        i = previous[j]
        panels.append(oracle.edge(i, j))
        j = i
    return list(reversed(panels))


def greedy(oracle, budget):
    end, i, panels = len(oracle.context['endpoints'])-1, 0, []
    while i < end:
        j = oracle.reach(i, budget)
        if i == j:
            return None
        panels.append(oracle.edge(i, j))
        i = j
    return panels


def plan(n, method):
    require(method in ('coarse', 'coalesced', 'exact', 'reach'))
    c = build_context(n)
    oracle = Oracle(c)
    panels = c['coarse']
    trials = []
    if method == 'exact':
        panels = shortest_path(oracle)
    elif method == 'reach':
        candidates = [panels]
        for budget in (2, 4, 8, 16, 32):
            candidate = greedy(oracle, budget)
            trials.append(dict(budget=budget, feasible=candidate is not None))
            if candidate is not None:
                candidates.append(candidate)
        panels = min(candidates, key=lambda ps: sum(row_cost(n, p['row'], c['h']) for p in ps))
    union_work = Counter()
    rows = [tuple(p['row']) for p in panels]
    if method == 'coalesced':
        rows = coalesce(rows, union_work)
    selected = [r for row in rows for r in mask(n, row)]
    giants = sum((r[3]+c['h']-1)//c['h'] for r in selected)
    return dict(schema_version=1, n=n, method=method, h=c['h'],
                endpoints=c['endpoints'], normals=[list(v) for v in c['normals']],
                panels=panels, rows=[list(r) for r in rows],
                selected=[list(r) for r in selected],
                proxy=c['h']+len(rows)+giants, giants=giants,
                work=dict(acquisition=c['acquisition'], oracle=dict(oracle.work),
                          union=dict(union_work), coarse_panels=len(c['coarse'])),
                trials=trials)


def verify_plan(n, result):
    """Check full interval coverage/rows in physical coordinates, not optimality.

    No generator projection, reach query, or direction optimization is trusted.
    This certificate establishes a geometric search cover, not factor exclusion.
    """
    try:
        require(type(result) is dict and integer(result['schema_version']) and result['schema_version'] == 1)
        require(integer(n) and n >= 7 and gcd(n, 30) == 1 and integer(result['n']) and result['n'] == n)
        h = result['h']
        require(integer(h) and h > 0)
        require(result['method'] in ('coarse', 'coalesced', 'exact', 'reach'))
        require(type(result['panels']) is list and len(result['panels']) > 0)
        lat, expected, cursor = lattice_for_residue(n, 2, 1), [], 2
        for p in result['panels']:
            left, right = p['left'], p['right']
            require(integer(left) and integer(right) and left == cursor and left <= right <= isqrt(n))
            require(type(p['normal']) is list and len(p['normal']) == 2 and all(integer(v) for v in p['normal']))
            a, b = p['normal']
            require((a, b) == primitive((a, b)))
            physical_a = 2*a-b*lat.slope
            constant = physical_a*lat.a0+b*lat.ybase
            vertices = ((Fraction(left), Fraction(n, left)), (Fraction(right), Fraction(n, right)),
                        (Fraction(2*left*right, left+right), Fraction(2*n, left+right)))
            values = [(physical_a*x+b*y-constant)/4 for x, y in vertices]
            lo = -((-min(values).numerator)//min(values).denominator)
            hi = max(values).numerator//max(values).denominator
            row = (physical_a, b, 4*lo+constant, max(0, hi-lo+1))
            require(type(p['row']) is list and all(integer(v) for v in p['row']) and tuple(p['row']) == row)
            expected.append(row)
            cursor = right+1
        require(cursor == isqrt(n)+1)
        rows = _sweep_union(expected) if result['method'] == 'coalesced' else expected
        require(type(result['rows']) is list and all(type(r) is list and len(r) == 4 and all(integer(v) for v in r) for r in result['rows']))
        require(result['rows'] == [list(r) for r in rows])
        # Enumerate the unit pairs independently of the generator's image formula.
        units = [(x, y) for x in (1, 2) for y in (1, 2) if x*y % 3 == n % 3]
        selected = []
        for a, b, c0, k in rows:
            for r in range(3):
                if r < k and any((a*x+b*y-c0-4*r) % 3 == 0 for x, y in units):
                    selected.append([a, b, c0+4*r, (k-1-r)//3+1])
        require(type(result['selected']) is list and all(type(r) is list and len(r) == 4 and all(integer(v) for v in r) for r in result['selected']))
        require(result['selected'] == selected)
        giants = sum((r[3]+h-1)//h for r in selected)
        require(integer(result['giants']) and result['giants'] == giants)
        require(integer(result['proxy']) and result['proxy'] == h+len(rows)+giants)
        return True
    except (ArithmeticError, AttributeError, IndexError, KeyError, TypeError, ValueError):
        return False
