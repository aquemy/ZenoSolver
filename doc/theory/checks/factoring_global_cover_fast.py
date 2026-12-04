"""Separate integer-only reach-query ablation of the frozen cover diagnostic.

Fixed mode preserves the original reach policy and all original counters.
Adaptive mode changes only its declared cap family and charges the whole-edge
query used to choose it. This is cover construction, not a factoring solver.
"""
from collections import Counter

from factoring_global_cover import (Oracle, build_context, greedy, mask,
                                   row_cost)
from factoring_line_peeling import integer, require
from factoring_symbolic import lattice_for_residue


def _interval_terms(left, right):
    return (left, right, left*left, right*right, 2*left*right,
            left+right, 4*left, 4*right, 4*(left+right))


def _project(n, normal, a0, slope, ybase, terms):
    left, right, ll, rr, twice_lr, span, dl, dr, dm = terms
    a, b = normal
    physical_a = 2*a-b*slope
    offset = physical_a*a0+b*ybase
    bn = b*n
    numerators = (physical_a*ll+bn-offset*left,
                  physical_a*rr+bn-offset*right,
                  physical_a*twice_lr+2*bn-offset*span)
    denominators = (dl, dr, dm)
    lower = min(-((-p)//q) for p, q in zip(numerators, denominators))
    upper = max(p//q for p, q in zip(numerators, denominators))
    return (physical_a, b, 4*lower+offset, max(0, upper-lower+1))


def fast_normal_row(n, left, right, normal):
    """Exact counterpart of normal_row, also for signed nonprimitive normals."""
    require(integer(n) and n > 0 and n % 2 == 1)
    require(integer(left) and integer(right) and 0 < left <= right)
    require(type(normal) in (tuple, list) and len(normal) == 2
            and all(integer(v) for v in normal) and any(normal))
    lat = lattice_for_residue(n, 2, 1)
    return _project(n, normal, lat.a0, lat.slope, lat.ybase,
                    _interval_terms(left, right))


class FastOracle(Oracle):
    """Same queried edges and ties, without per-direction rational vertices."""
    def __init__(self, context):
        super().__init__(context)
        self.lat = lattice_for_residue(context['n'], 2, 1)
        self.fast_work = Counter(projection_contexts=1,
                                 interval_setups=0,
                                 integer_projection_queries=0)

    def edge(self, i, j):
        self.work['edge_requests'] += 1
        if (i, j) in self.cache:
            self.work['cache_hits'] += 1
            return self.cache[i, j]
        c = self.context
        require(0 <= i < j < len(c['endpoints']))
        left, right = c['endpoints'][i], c['endpoints'][j]-1
        terms = _interval_terms(left, right)
        self.fast_work['interval_setups'] += 1
        choices = []
        for normal in c['normals']:
            row = _project(c['n'], normal, self.lat.a0, self.lat.slope,
                           self.lat.ybase, terms)
            self.work['direction_evaluations'] += 1
            self.fast_work['integer_projection_queries'] += 1
            choices.append((row_cost(c['n'], row, c['h']), tuple(normal), row))
        cost, normal, row = min(choices)
        result = dict(i=i, j=j, left=left, right=right, normal=list(normal),
                      row=list(row), cost=cost)
        self.cache[i, j] = result
        self.work['interval_evaluations'] += 1
        return result


def _adaptive_caps(whole_cost):
    require(integer(whole_cost) and whole_cost >= 1)
    caps, q = [], 1
    while q <= whole_cost:
        caps.append(q)
        q *= 2
    if caps[-1] != whole_cost:
        caps.append(whole_cost)
    return caps


def fast_plan(n, adaptive=False):
    """Produce the existing checkable plan shape; method stays 'reach'."""
    require(type(adaptive) is bool)
    c = build_context(n)
    oracle = FastOracle(c)
    panels = c['coarse']
    candidates, trials = [panels], []
    if adaptive:
        whole_cost = oracle.edge(0, len(c['endpoints'])-1)['cost']
        budgets = _adaptive_caps(whole_cost)
    else:
        budgets = (2, 4, 8, 16, 32)
    for budget in budgets:
        candidate = greedy(oracle, budget)
        trials.append(dict(budget=budget, feasible=candidate is not None))
        if candidate is not None:
            candidates.append(candidate)
    panels = min(candidates,
                 key=lambda ps: sum(row_cost(n, p['row'], c['h']) for p in ps))
    rows = [tuple(p['row']) for p in panels]
    selected = [r for row in rows for r in mask(n, row)]
    giants = sum((r[3]+c['h']-1)//c['h'] for r in selected)
    return dict(schema_version=1, n=n, method='reach', h=c['h'],
                endpoints=c['endpoints'], normals=[list(v) for v in c['normals']],
                panels=panels, rows=[list(r) for r in rows],
                selected=[list(r) for r in selected],
                proxy=c['h']+len(rows)+giants, giants=giants,
                work=dict(acquisition=c['acquisition'], oracle=dict(oracle.work),
                          union={}, coarse_panels=len(c['coarse']),
                          fast=dict(oracle.fast_work)),
                trials=trials)
