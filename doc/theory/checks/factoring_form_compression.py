"""Exact coalescing of physical linear-form intervals on a complete fine cover.

The two methods differ only by post-preparation interval union. All geometry,
residue masks, collision arithmetic, and order-failure fallback are existing
checked components. A factor is checked by division; negative certificates
rebuild the cover and union with independent endpoint-sweep control flow.
"""
from collections import Counter
from itertools import groupby
from math import gcd, isqrt

from factoring_global_batching import (batch_layer_union, ceil_fifth_root,
                                      partition_intervals, verify_layer_union_exclusion)
from factoring_line_peeling import integer, require
from factoring_peeling_search import factor as width_factor, verify_result as verify_width
from factoring_progressive_batching import _checked_layer
from factoring_screened_search import _prepare_interval
from factoring_sparse_search import _split_layers
from factoring_symbolic import lattice_for_residue

POLICY = 'fine_physical_form_union'


def coalesce(layers, work=None, step=4):
    """Return the exact union, never the convex hull across a missing level."""
    if work is None:
        work = Counter()
    require(integer(step) and step > 0)
    records = []
    for row in layers:
        work['input_row_visits'] += 1
        require(len(row) == 4 and all(integer(x) for x in row))
        a, b, c0, count = row
        require((a or b) and count >= 0)
        if not count:
            continue
        if a < 0 or a == 0 and b < 0:
            a, b, c0 = -a, -b, -c0-step*(count-1)
        residue = c0 % step
        start = (c0-residue)//step
        records.append((a, b, residue, start, start+count-1))

    class Ordered:
        def __init__(self, row):
            self.row = row

        def __lt__(self, other):
            work['sort_comparisons'] += 1
            return self.row < other.row

    records = [entry.row for entry in sorted(Ordered(row) for row in records)]
    merged = []
    for row in records:
        work['sorted_row_visits'] += 1
        if merged and row[:3] == merged[-1][:3] and row[3] <= merged[-1][4]+1:
            previous = merged[-1]
            merged[-1] = previous[:4]+(max(previous[4], row[4]),)
        else:
            merged.append(row)
    work['output_groups'] = len(merged)
    work['distinct_form_keys'] = sum(index == 0 or row[:3] != records[index-1][:3]
                                     for index, row in enumerate(records))
    work['form_key_comparisons'] = max(0, len(records)-1)
    return [(a, b, c+step*low, high-low+1) for a, b, c, low, high in merged]


def prepare(n, merge=False):
    require(integer(n) and n >= 2 and type(merge) is bool)
    panels, layers = [], []
    work = dict(small_prime_checks=0, singleton_checks=0, prepared_panels=0,
                geometry=Counter(), merge={}, layout={}, kernel={},
                used_width_fallback=False)
    result = dict(terminal=False, factor=None, reason=None, panels=panels,
                  raw=layers, rows=[], selected=[], work=work)

    def terminal(divisor, reason):
        result.update(terminal=True, factor=divisor, reason=reason)
        return result

    if n % 2 == 0:
        return terminal(2 if n > 2 else None, 'even')
    for p in (3, 5):
        work['small_prime_checks'] += 1
        if n % p == 0:
            return terminal(p if n > p else None, 'small_prime')
    root = isqrt(n)
    if root*root == n:
        return terminal(root, 'square')
    lattice = lattice_for_residue(n, 2, 1)
    for left, right in partition_intervals(n, 'fifth'):
        if left == right:
            panels.append(dict(left=left, right=right, kind='singleton'))
            work['singleton_checks'] += 1
            if n % left == 0:
                return terminal(left, 'singleton')
        else:
            description, row = _prepare_interval(n, left, right, lattice, work['geometry'], True)
            panels.append(description)
            layers.append(row)
            work['prepared_panels'] += 1
    merge_work = Counter()
    rows = coalesce(layers, merge_work) if merge else list(layers)
    mask_work = Counter()
    selected = _split_layers(n, rows, mask_work)
    total = sum(row[3] for row in selected)
    size = isqrt(total-1)+1 if total else 0
    giants = sum((row[3]+size-1)//size for row in selected) if size else 0
    work.update(merge=dict(merge_work), layout=dict(mask_work), raw_groups=len(layers),
                groups=len(rows), raw_levels=sum(row[3] for row in layers),
                levels=sum(row[3] for row in rows), retained_levels=total,
                baby_length=size, giant_bound=giants, list_size=size+giants)
    result.update(rows=rows, selected=selected)
    return result


def factor(n, merge=False):
    prepared = prepare(n, merge)
    work = prepared['work']

    def done(divisor, reason, fallback=None):
        require(divisor is None or integer(divisor) and 1 < divisor < n and n % divisor == 0)
        return dict(schema_version=1, policy=POLICY, n=n, merge=merge, factor=divisor,
                    cofactor=None if divisor is None else n//divisor, reason=reason,
                    panels=prepared['panels'], selected=prepared['selected'],
                    fallback=fallback, work=work)

    if prepared['terminal']:
        return done(prepared['factor'], prepared['reason'])
    outcome = batch_layer_union(n, prepared['selected'], step=12, alpha=2)
    work['kernel'] = outcome['work']
    if outcome['status'] == 'factor':
        return done(outcome['factor'], 'kernel_'+str(outcome.get('reason') or 'order_gcd'))
    if outcome['status'] == 'no_prime_factor':
        return done(None, 'complete_prime_exclusion')
    require(outcome['status'] == 'unresolved')
    work['used_width_fallback'] = True
    fallback = width_factor(n, closure='width_52', selector='rank')
    return done(fallback['factor'], 'width_fallback', fallback)


def _sweep_union(layers):
    """Independent verifier: signed endpoint events, not generator interval merging."""
    events = []
    for a, b, c, k in layers:
        if k == 0:
            continue
        sign = 1 if a > 0 or a == 0 and b > 0 else -1
        endpoints = sorted((sign*c, sign*(c+4*(k-1))))
        residue = endpoints[0] % 4
        lo, hi = [(x-residue)//4 for x in endpoints]
        key = sign*a, sign*b, residue
        events.extend((key+(lo, 1), key+(hi+1, -1)))
    output, previous_key, depth, start = [], None, 0, None
    for position_key, entries in groupby(sorted(events), key=lambda row: row[:4]):
        a, b, residue, position = position_key
        key = a, b, residue
        if key != previous_key:
            require(depth == 0)
            previous_key, start = key, None
        previous = depth
        depth += sum(row[4] for row in entries)
        if previous == 0 and depth > 0:
            start = position
        if previous > 0 and depth == 0:
            output.append((a, b, residue+4*start, position-start))
    require(depth == 0)
    return output


def _literal_mask(n, rows):
    selected = []
    for a, b, c, k in rows:
        possible = {(a*x+b*(n*x % 3)) % 3 for x in (1, 2)}
        for offset in range(3):
            if offset < k and (c+4*offset) % 3 in possible:
                selected.append((a, b, c+4*offset, 1+(k-offset-1)//3))
    return selected


def verify_result(n, result):
    """Check factor division or reconstruct all physical coverage and exclusions."""
    try:
        require(integer(n) and n >= 2 and type(result) is dict)
        require(integer(result['schema_version']) and result['schema_version'] == 1 and result['policy'] == POLICY
                and integer(result['n']) and result['n'] == n and type(result['merge']) is bool)
        d = result['factor']
        if d is not None:
            return (integer(d) and 1 < d < n and n % d == 0
                    and integer(result['cofactor']) and result['cofactor'] == n//d)
        require(result['cofactor'] is None)
        if result['reason'] == 'width_fallback':
            return (type(result['fallback']) is dict and result['fallback'].get('factor') is None
                    and verify_width(n, result['fallback']))
        require(result['fallback'] is None)
        if n in (2, 3, 5):
            return result['panels'] == [] and result['reason'] == ('even' if n == 2 else 'small_prime')
        require(gcd(n, 30) == 1 and isqrt(n)**2 != n and result['reason'] == 'complete_prime_exclusion')
        expected, start, limit, pieces = [], 2, isqrt(n), ceil_fifth_root(n)
        while start <= limit:
            length = min(start, limit-start+1)
            count = min(pieces, length)
            for index in range(count):
                expected.append((start+index*length//count, start+(index+1)*length//count-1))
            start *= 2
        require(type(result['panels']) is list and len(expected) == len(result['panels']))
        lattice, layers = lattice_for_residue(n, 2, 1), []
        for row, (left, right) in zip(result['panels'], expected):
            layer = _checked_layer(n, lattice, row, left, right)
            if layer is not None:
                layers.append(layer)
        rows = _sweep_union(layers) if result['merge'] else layers
        selected = _literal_mask(n, rows)
        require(type(result['selected']) is list and all(
            type(row) in (list, tuple) and len(row) == 4 and all(integer(value) for value in row)
            for row in result['selected']))
        require(result['selected'] == [list(row) for row in selected]
                or result['selected'] == selected)
        return verify_layer_union_exclusion(n, selected, step=12, alpha=2)
    except (ArithmeticError, AttributeError, IndexError, KeyError, TypeError, ValueError):
        return False
