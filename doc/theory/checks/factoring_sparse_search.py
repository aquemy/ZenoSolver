"""Complete dyadic searches comparing dense, sparse and split unit masks.

Only N and one fixed policy are supplied. New generic collision arithmetic is
matched by the dense policy. Every unresolved result restarts the unchanged
complete width52 search. Diagnostic counters are not proof data.
"""
from collections import Counter
from math import gcd, isqrt

from factoring_global_batching import (batch_layer_union, partition_intervals,
                                      prepare_panel, verify_layer_union_exclusion)
from factoring_line_peeling import integer, require
from factoring_peeling_search import factor as width_factor, verify_result as verify_width_result
from factoring_progressive_batching import _checked_layer
from factoring_sparse_babies import batch_sparse_rows, verify_sparse_exclusion
from factoring_sparse_layout import choose_layout, normalize_masks
from factoring_symbolic import Panel, lattice_for_residue

POLICIES = ('dense', 'hyperbola', 'split_hyperbola')
SCHEMA = 'sparse_dyadic_width'


def _split_layers(n, layers, work):
    normalized = normalize_masks(n, layers, work, mask='hyperbola')
    selected = []
    for a, b, c0, count, card, shift in normalized:
        target = {1} if card == 1 else {1, 2}
        require(card in (1, 2), 'unit mask included all residues')
        for residue in range(3):
            work['split_residue_trials'] += 1
            if (residue+shift) % 3 in target:
                work['admitted_residues'] += 1
                if residue < count:
                    selected.append((a, b, c0+4*residue, 1+(count-1-residue)//3))
                    work['nonempty_split_groups'] += 1
    return selected


def factor(n, policy='hyperbola'):
    require(integer(n) and n >= 2, 'N must be an integer at least two')
    require(type(policy) is str and policy in POLICIES, 'unknown sparse policy')
    panels, layers, layout = [], [], None
    work = dict(small_prime_checks=0, singleton_checks=0, prepared_panels=0,
                layer_total=0, baby_length=0, giant_bound=0, list_size=0,
                used_width_fallback=False, geometry={'width_gauss_steps': 0,
                'width_direction_tests': 0}, layout={}, kernel={}, fallback={})

    def done(divisor, reason, fallback=None):
        require(divisor is None or integer(divisor) and 1 < divisor < n and n % divisor == 0)
        return dict(schema_version=1, kind=SCHEMA, n=n, policy=policy, factor=divisor,
                    cofactor=None if divisor is None else n//divisor, reason=reason,
                    panels=panels, layout=layout, fallback=fallback, work=work)

    if n % 2 == 0:
        return done(2 if n > 2 else None, 'even')
    for prime in (3, 5):
        work['small_prime_checks'] += 1
        divisor = gcd(n, prime)
        if divisor > 1:
            return done(None if divisor == n else divisor, 'small_prime')
    root = isqrt(n)
    if root*root == n:
        return done(root, 'square')
    lattice = lattice_for_residue(n, 2, 1)
    for left, right in partition_intervals(n, 'dyadic'):
        if left == right:
            panels.append(dict(left=left, right=right, kind='singleton'))
            work['singleton_checks'] += 1
            if n % left == 0:
                return done(left, 'singleton')
        else:
            description, layer = prepare_panel(Panel(n, left, right, lattice), 'width', work['geometry'])
            panels.append(description)
            layers.append(layer)
            work['prepared_panels'] += 1
    nonempty = [row for row in layers if row[3]]
    total = sum(row[3] for row in nonempty)
    work['layer_total'] = total
    if policy == 'split_hyperbola':
        mask_work = Counter()
        selected = _split_layers(n, layers, mask_work)
        work['layout'] = dict(mask_work)
        layout = dict(kind='split', block=None, thresholds=None)
        selected_total = sum(row[3] for row in selected)
        size = isqrt(selected_total-1)+1 if selected_total else 0
        giants = sum((row[3]+size-1)//size for row in selected) if size else 0
        work.update(baby_length=size, giant_bound=giants, list_size=size+giants,
                    retained_layer_total=selected_total)
        outcome = batch_layer_union(n, selected, step=12, alpha=2)
    else:
        if policy == 'dense':
            size = isqrt(total-1)+1 if total else 0
            exponents = list(range(size))
            rows = [(a, b, c0, count, size, 0) for a, b, c0, count in nonempty]
            giants = sum((row[3]+size-1)//size for row in nonempty) if size else 0
            layout = dict(kind='dense', block=size, thresholds=None)
            work['layout'] = dict(materialized_babies=size, materialized_rows=len(rows),
                                  exponent_scan_steps=size)
        else:
            chosen = choose_layout(n, layers, mask='hyperbola')
            exponents, rows = chosen['exponents'], chosen['rows']
            size, giants = chosen['baby_count'], chosen['giant_count']
            thresholds = chosen['thresholds']
            layout = dict(kind=chosen['kind'], block=size if chosen['kind'] == 'dense' else None,
                          thresholds=None if thresholds is None else list(thresholds))
            work['layout'] = dict(chosen['work'], class_levels=chosen['class_levels'],
                                  ordinary_dense_list_size=chosen['dense_list_size'])
        work.update(baby_length=size, giant_bound=giants, list_size=size+giants)
        outcome = batch_sparse_rows(n, rows, exponents, alpha=2)
    work['kernel'] = outcome['work']
    if outcome['status'] == 'factor':
        return done(outcome['factor'], 'kernel_'+str(outcome.get('reason') or 'order_gcd'))
    if outcome['status'] == 'no_prime_factor':
        return done(None, 'complete_prime_exclusion')
    require(outcome['status'] == 'unresolved', 'unknown sparse kernel status')
    work['used_width_fallback'] = True
    fallback = width_factor(n, closure='width_52', selector='rank')
    work['fallback'] = fallback['stats']
    return done(fallback['factor'], 'width_fallback', fallback)


def _literal_mask(n, a, b, c0):
    # Checker uses literal unit pairs, not the generator's normalization helper.
    return {r for r in range(3) for x in (1, 2) for y in (1, 2)
            if (x*y-n) % 3 == 0 and (a*x+b*y-c0-4*r) % 3 == 0}


def _checked_layout(n, layers, metadata, policy):
    require(type(metadata) is dict and set(metadata) == {'kind', 'block', 'thresholds'})
    nonempty = [row for row in layers if row[3]]
    total = sum(row[3] for row in nonempty)
    ordinary = isqrt(total-1)+1 if total else 0
    dense_proxy = ordinary+sum((row[3]+ordinary-1)//ordinary for row in nonempty) if total else 0
    if policy == 'split_hyperbola':
        require(metadata == dict(kind='split', block=None, thresholds=None))
        selected = []
        for a, b, c0, count in nonempty:
            allowed = _literal_mask(n, a, b, c0)
            require(len(allowed) in (1, 2))
            for r in sorted(allowed):
                if r < count:
                    selected.append((a, b, c0+4*r, 1+(count-1-r)//3))
        return selected, None
    require(metadata['kind'] in ('dense', 'sparse'))
    if metadata['kind'] == 'dense':
        size = metadata['block']
        require(integer(size) and metadata['thresholds'] is None)
        require(size == ordinary if policy == 'dense' else (size > 0 if total else size == 0))
        giants = sum((row[3]+size-1)//size for row in nonempty) if total else 0
        require(size+giants <= dense_proxy, 'dense layout exceeded its list budget')
        rows = [(a, b, c0, count, size, 0) for a, b, c0, count in nonempty]
        return rows, list(range(size))
    require(policy == 'hyperbola' and metadata['block'] is None and total > 0)
    thresholds = metadata['thresholds']
    require(type(thresholds) is list and len(thresholds) == 3
            and all(integer(t) and t >= 3 and t % 3 == 0 for t in thresholds)
            and thresholds[0] <= thresholds[1] <= thresholds[2])
    dense, pair, single = thresholds
    babies = (dense+pair+single)//3
    require(babies <= dense_proxy, 'sparse layout exceeded its list budget')
    rows, giants = [], 0
    for a, b, c0, count in nonempty:
        allowed = _literal_mask(n, a, b, c0)
        card = len(allowed)
        require(card in (1, 2), 'invalid unit mask')
        target = {1} if card == 1 else {1, 2}
        shifts = [shift for shift in range(3) if {(r+shift) % 3 for r in allowed} == target]
        require(len(shifts) == 1, 'unit mask had ambiguous normalization')
        shift, block = shifts[0], thresholds[3-card]
        # Divisibility by three preserves each normalized residue on every block.
        require(block % 3 == 0 and all((r+shift) % 3 in target for r in allowed))
        rows.append((a, b, c0, count, block, shift))
        giants += (count+shift+block-1)//block
    require(babies+giants <= dense_proxy, 'sparse layout exceeded its list budget')
    exponents = [e for e in range(single)
                 if e < dense or (e < pair and e % 3 in (1, 2)) or e % 3 == 1]
    require(len(exponents) == babies)
    return rows, exponents


def verify_result(n, result):
    """Independent physical coverage and literal masks; no layout optimization."""
    try:
        require(integer(n) and n >= 2 and type(result) is dict and set(result) == {
            'schema_version', 'kind', 'n', 'policy', 'factor', 'cofactor', 'reason',
            'panels', 'layout', 'fallback', 'work'})
        require(integer(result['schema_version']) and result['schema_version'] == 1)
        require(integer(result['n']) and result['n'] == n and result['kind'] == SCHEMA)
        policy = result['policy']
        require(type(policy) is str and policy in POLICIES and type(result['work']) is dict)
        divisor = result['factor']
        if divisor is not None:
            return (integer(divisor) and 1 < divisor < n and integer(result['cofactor'])
                    and 1 < result['cofactor'] < n and divisor*result['cofactor'] == n)
        require(result['cofactor'] is None and type(result['panels']) is list)
        if result['reason'] == 'width_fallback':
            fallback = result['fallback']
            require(type(fallback) is dict and fallback.get('factor') is None
                    and fallback.get('closure') == 'width_52')
            return verify_width_result(n, fallback)
        require(result['fallback'] is None)
        if n in (2, 3, 5):
            return (result['reason'] == ('even' if n == 2 else 'small_prime')
                    and result['panels'] == [] and result['layout'] is None)
        require(n % 2 and n % 3 and n % 5 and isqrt(n)**2 != n)
        require(result['reason'] == 'complete_prime_exclusion')
        expected, left, limit = [], 2, isqrt(n)
        while left <= limit:
            expected.append((left, min(2*left-1, limit)))
            left *= 2
        require(len(result['panels']) == len(expected))
        lattice, layers = lattice_for_residue(n, 2, 1), []
        for row, (left, right) in zip(result['panels'], expected):
            layer = _checked_layer(n, lattice, row, left, right)
            if layer is not None:
                layers.append(layer)
        rows, exponents = _checked_layout(n, layers, result['layout'], policy)
        if policy == 'split_hyperbola':
            return verify_layer_union_exclusion(n, rows, step=12, alpha=2)
        return verify_sparse_exclusion(n, rows, exponents, alpha=2)
    except (ArithmeticError, AttributeError, KeyError, IndexError, TypeError, ValueError, RecursionError):
        return False
