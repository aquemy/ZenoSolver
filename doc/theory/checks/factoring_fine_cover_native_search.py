"""Complete analytic-CF/native gate; all acquisition and fallback remain visible.

Frozen CF, native geometry/kernel, physical union and width fallback are imported
unchanged. The independent negative path reconstructs geometry, endpoint union
and literal unit-pair masks before the separate exclusion checker.
"""
from collections import Counter
from math import gcd, isqrt

from factoring_fine_cover_cf import prepare as cf_prepare, verify_cover
from factoring_form_compression import coalesce, _sweep_union
from factoring_global_batching import verify_layer_union_exclusion
from factoring_line_peeling import integer, require
from factoring_native_search import prepare as native_prepare, batch as native_batch
from factoring_peeling_search import factor as width_factor, verify_result as verify_width
from factoring_progressive_batching import _checked_layer
from factoring_sparse_search import _split_layers
from factoring_symbolic import lattice_for_residue

POLICIES = ('cf_raw', 'cf_coalesced', 'coarse_coalesced')
SCHEMA = 'cf_native_gate_v1'


def _input(n, policy):
    require(integer(n) and 2 <= n < 1 << 64, 'N must be an integer in [2,2^64)')
    require(type(policy) is str and policy in POLICIES, 'unknown native CF policy')


def prepare(n, policy='cf_raw'):
    """Preparation only. No factor search beyond original cheap prechecks."""
    _input(n, policy)
    record = dict(schema_version=1, n=n, policy=policy, terminal=False, factor=None,
                  reason=None, cover=None, raw=[], rows=[], selected=[],
                  work=dict(prechecks=0, acquisition={}, union={}, layout={}))
    if policy == 'coarse_coalesced':
        cover = native_prepare(n, screen=True)
        record['cover'] = cover
        record['work']['acquisition'] = cover['work']
        if cover['terminal']:
            record.update(terminal=True, factor=cover['factor'], reason=cover['reason'])
            return record
        raw = cover['layers']
    else:
        def terminal(divisor, reason):
            record.update(terminal=True, factor=divisor, reason=reason)
            return record
        record['work']['prechecks'] += 1
        if n % 2 == 0:
            return terminal(2 if n > 2 else None, 'even')
        for p in (3, 5):
            record['work']['prechecks'] += 1
            if n % p == 0:
                return terminal(p if n > p else None, 'small_prime')
        root = isqrt(n)
        record['work']['prechecks'] += 1
        if root*root == n:
            return terminal(root, 'square')
        cover = cf_prepare(n)
        record['cover'] = cover
        record['work']['acquisition'] = cover['work']
        raw = cover['rows']
    raw = [list(row) for row in raw]
    union_work, layout_work = Counter(), Counter()
    rows = raw if policy == 'cf_raw' else [list(row) for row in coalesce(raw, union_work)]
    if policy == 'cf_raw':
        selected = [list(row) for row in cover['selected']]
    else:
        selected = [list(row) for row in _split_layers(n, rows, layout_work)]
    total = sum(row[3] for row in selected)
    h = isqrt(total-1)+1 if total else 0
    giants = sum((row[3]+h-1)//h for row in selected) if h else 0
    record.update(raw=raw, rows=rows, selected=selected)
    record['work'].update(union=dict(union_work), layout=dict(layout_work),
                          raw_groups=len(raw), groups=len(rows), selected_groups=len(selected),
                          raw_levels=sum(row[3] for row in raw),
                          levels=sum(row[3] for row in rows), retained_levels=total,
                          baby_length=h, giant_bound=giants, list_size=h+giants)
    return record


def finish_prepared(n, prepared):
    """Native transport, kernel, recovery and unchanged fallback; does not mutate input.

    Reusing this preparation is deliberately an optimistic diagnostic, not a
    complete factoring call. Every complete method calls prepare inside its clock.
    """
    require(type(prepared) is dict, 'preparation must be a dictionary')
    _input(n, prepared.get('policy'))
    require(prepared.get('n') == n and type(prepared.get('terminal')) is bool,
            'preparation does not match N')
    work = dict(prepared['work'], kernel={}, fallback={}, used_width_fallback=False)
    def done(divisor, reason, kernel=None, fallback=None):
        require(divisor is None or integer(divisor) and 1 < divisor < n and n % divisor == 0,
                'invalid recovered factor')
        return dict(schema_version=1, kind=SCHEMA, n=n, policy=prepared['policy'],
                    factor=divisor, cofactor=None if divisor is None else n//divisor,
                    reason=reason, prepared=prepared, kernel=kernel, fallback=fallback, work=work)
    if prepared['terminal']:
        return done(prepared['factor'], prepared['reason'])
    kernel = native_batch(n, prepared['selected'], step=12, alpha=2)
    work['kernel'] = kernel['work']
    if kernel['status'] == 'factor':
        return done(kernel['factor'], 'kernel_'+str(kernel.get('reason') or 'order_gcd'), kernel)
    if kernel['status'] == 'no_prime_factor':
        return done(None, 'complete_prime_exclusion', kernel)
    require(kernel['status'] == 'unresolved', 'unknown kernel status')
    work['used_width_fallback'] = True
    fallback = width_factor(n, closure='width_52', selector='rank')
    work['fallback'] = fallback['stats']
    return done(fallback['factor'], 'width_fallback', kernel, fallback)


def factor(n, policy='cf_raw'):
    return finish_prepared(n, prepare(n, policy))


def _rows(value):
    require(type(value) is list, 'rows must be an explicit list')
    require(all(type(row) in (list, tuple) and len(row) == 4
                and all(integer(v) for v in row) and (row[0] or row[1]) and row[3] >= 0
                for row in value), 'malformed physical row')
    return [list(row) for row in value]


def _literal_mask(n, rows):
    units = [(x, y) for x in (1, 2) for y in (1, 2) if x*y % 3 == n % 3]
    return [[a, b, c+4*r, (k-1-r)//3+1]
            for a, b, c, k in rows for r in range(min(3, k))
            if any((a*x+b*y-c-4*r) % 3 == 0 for x, y in units)]


def verify_prepared(n, prepared):
    """Independent geometry/mask coverage, not policy optimality or work replay."""
    try:
        require(type(prepared) is dict)
        _input(n, prepared['policy'])
        require(integer(prepared['schema_version']) and prepared['schema_version'] == 1
                and integer(prepared['n']) and prepared['n'] == n
                and type(prepared['terminal']) is bool)
        if prepared['terminal']:
            divisor = prepared['factor']
            if divisor is not None:
                return integer(divisor) and 1 < divisor < n and n % divisor == 0
            return (n in (2, 3, 5) and prepared['raw'] == [] and prepared['rows'] == []
                    and prepared['selected'] == []
                    and prepared['reason'] == ('even' if n == 2 else 'small_prime'))
        require(gcd(n, 30) == 1 and isqrt(n)**2 != n)
        require(prepared['factor'] is None and prepared['reason'] is None)
        cover = prepared['cover']
        if prepared['policy'].startswith('cf_'):
            require(verify_cover(n, cover))
            raw = cover['rows']
        else:
            require(type(cover) is dict and cover['terminal'] is False
                    and cover['factor'] is None and cover['reason'] is None)
            expected, left, limit = [], 2, isqrt(n)
            while left <= limit:
                expected.append((left, min(2*left-1, limit)))
                left *= 2
            require(type(cover['panels']) is list and len(cover['panels']) == len(expected))
            lattice, raw = lattice_for_residue(n, 2, 1), []
            for descriptor, (left, right) in zip(cover['panels'], expected):
                row = _checked_layer(n, lattice, descriptor, left, right)
                if row is not None:
                    raw.append(list(row))
            require(_rows(cover['layers']) == raw)
            require(_rows(cover['selected']) == _literal_mask(n, raw))
        require(_rows(prepared['raw']) == raw)
        rows = raw if prepared['policy'] == 'cf_raw' else [list(row) for row in _sweep_union(raw)]
        require(_rows(prepared['rows']) == rows)
        require(_rows(prepared['selected']) == _literal_mask(n, rows))
        return True
    except (ArithmeticError, AttributeError, IndexError, KeyError, TypeError, ValueError):
        return False


def verify_result(n, result):
    """Strict factor division; otherwise independent complete exclusion or fallback."""
    try:
        require(type(result) is dict)
        _input(n, result['policy'])
        require(integer(result['schema_version']) and result['schema_version'] == 1
                and result['kind'] == SCHEMA and integer(result['n']) and result['n'] == n)
        divisor = result['factor']
        if divisor is not None:
            return (integer(divisor) and 1 < divisor < n and n % divisor == 0
                    and integer(result['cofactor']) and result['cofactor'] == n//divisor)
        require(result['cofactor'] is None)
        if result['reason'] == 'width_fallback':
            return (type(result['fallback']) is dict and result['fallback'].get('factor') is None
                    and verify_width(n, result['fallback']))
        require(result['fallback'] is None and verify_prepared(n, result['prepared'])
                and result['prepared']['policy'] == result['policy']
                and result['prepared']['factor'] is None)
        if result['prepared']['terminal']:
            return result['reason'] == result['prepared']['reason'] and result['kernel'] is None
        require(result['reason'] == 'complete_prime_exclusion')
        return verify_layer_union_exclusion(n, result['prepared']['selected'], step=12, alpha=2)
    except (ArithmeticError, AttributeError, IndexError, KeyError, TypeError, ValueError):
        return False
