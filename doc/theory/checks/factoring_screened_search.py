"""Exact coordinate screening for the unchanged complete split-width search.

On N*(R-L)>2*L*R*(L+R), every transverse primitive normal has larger
triangle width than (1,0). Construct that unique winning row directly,
without a Panel or triangle. All other intervals retain the original exact
preparation. Masks, row order, shared arithmetic and width52 fallback are
unchanged. Only geometry counters differ from sparse_search.split_hyperbola.

The preparation/kernel callbacks support controlled backend ablations. They
are implementation hooks, not alternative certificate formats. Verification
uses the existing independent physical-row and literal-mask checker.
"""
from collections import Counter
from math import gcd, isqrt

from factoring_global_batching import batch_layer_union, partition_intervals, prepare_panel
from factoring_line_peeling import integer, require
from factoring_peeling_search import factor as width_factor
from factoring_sparse_search import SCHEMA, _split_layers, verify_result as verify_sparse_result
from factoring_symbolic import Panel, lattice_for_residue


def _prepare_interval(n, left, right, lattice, geometry, screen):
    """Prepare one nonsingleton interval in the canonical M=2, residue-1 lattice."""
    if screen:
        geometry['screen_tests'] += 1
        if n*(right-left) > 2*left*right*(left+right):
            geometry['screen_passes'] += 1
            lower, upper = left//2, (right-1)//2
            description = dict(left=left, right=right, kind='prime_exclusion',
                               normal=[1, 0], lower=lower, upper=upper)
            return description, (2, 0, 4*lower+2, max(0, upper-lower+1))
    return prepare_panel(Panel(n, left, right, lattice), 'width', geometry)


def prepare(n, screen=True):
    """Prepare the complete ordered split search from N alone.

    Return keys: terminal, factor, reason, panels, layers, selected, layout,
    work. A terminal result is exactly an original precheck/singleton exit;
    otherwise selected holds the step-12 rows for the unchanged kernel.
    No arithmetic kernel or complete fallback is called here.
    """
    require(integer(n) and n >= 2, 'N must be an integer at least two')
    require(type(screen) is bool, 'screen must be a bool')
    panels, layers = [], []
    work = dict(small_prime_checks=0, singleton_checks=0, prepared_panels=0,
                layer_total=0, baby_length=0, giant_bound=0, list_size=0,
                used_width_fallback=False,
                geometry={'width_gauss_steps': 0, 'width_direction_tests': 0,
                          'screen_tests': 0, 'screen_passes': 0},
                layout={}, kernel={}, fallback={})
    prepared = dict(terminal=False, factor=None, reason=None, panels=panels,
                    layers=layers, selected=[], layout=None, work=work)

    def terminal(divisor, reason):
        prepared.update(terminal=True, factor=divisor, reason=reason)
        return prepared

    if n % 2 == 0:
        return terminal(2 if n > 2 else None, 'even')
    for prime in (3, 5):
        work['small_prime_checks'] += 1
        divisor = gcd(n, prime)
        if divisor > 1:
            return terminal(None if divisor == n else divisor, 'small_prime')
    root = isqrt(n)
    if root*root == n:
        return terminal(root, 'square')
    lattice = lattice_for_residue(n, 2, 1)
    for left, right in partition_intervals(n, 'dyadic'):
        if left == right:
            panels.append(dict(left=left, right=right, kind='singleton'))
            work['singleton_checks'] += 1
            if n % left == 0:
                return terminal(left, 'singleton')
        else:
            description, layer = _prepare_interval(n, left, right, lattice,
                                                   work['geometry'], screen)
            panels.append(description)
            layers.append(layer)
            work['prepared_panels'] += 1
    work['layer_total'] = sum(row[3] for row in layers if row[3])
    mask_work = Counter()
    selected = _split_layers(n, layers, mask_work)
    selected_total = sum(row[3] for row in selected)
    size = isqrt(selected_total-1)+1 if selected_total else 0
    giants = sum((row[3]+size-1)//size for row in selected) if size else 0
    work.update(layout=dict(mask_work), baby_length=size, giant_bound=giants,
                list_size=size+giants, retained_layer_total=selected_total)
    prepared.update(selected=selected, layout=dict(kind='split', block=None, thresholds=None))
    return prepared


def finish(n, prepared, outcome=None):
    """Construct the original result, including unchanged fallback on unresolved.

    prepared and its work are consumed/mutated. For terminal preparation,
    outcome must be None. Otherwise outcome is a batch_layer_union result.
    """
    require(integer(n) and n >= 2, 'N must be an integer at least two')
    require(type(prepared) is dict and set(prepared) == {
        'terminal', 'factor', 'reason', 'panels', 'layers', 'selected', 'layout', 'work'}
        and type(prepared['terminal']) is bool and type(prepared['work']) is dict,
        'invalid preparation result')
    work = prepared['work']

    def done(divisor, reason, fallback=None):
        require(divisor is None or integer(divisor) and 1 < divisor < n and n % divisor == 0,
                'invalid recovered factor')
        return dict(schema_version=1, kind=SCHEMA, n=n, policy='split_hyperbola',
                    factor=divisor, cofactor=None if divisor is None else n//divisor,
                    reason=reason, panels=prepared['panels'], layout=prepared['layout'],
                    fallback=fallback, work=work)

    if prepared['terminal']:
        require(outcome is None, 'terminal preparation must not run a kernel')
        return done(prepared['factor'], prepared['reason'])
    require(type(outcome) is dict and type(outcome.get('work')) is dict,
            'invalid kernel outcome')
    work['kernel'] = outcome['work']
    if outcome.get('status') == 'factor':
        return done(outcome['factor'], 'kernel_'+str(outcome.get('reason') or 'order_gcd'))
    if outcome.get('status') == 'no_prime_factor':
        return done(None, 'complete_prime_exclusion')
    require(outcome.get('status') == 'unresolved', 'unknown kernel status')
    work['used_width_fallback'] = True
    fallback = width_factor(n, closure='width_52', selector='rank')
    work['fallback'] = fallback['stats']
    return done(fallback['factor'], 'width_fallback', fallback)


def factor(n, screen=True, *, preparation=None, kernel=None):
    """Complete fixed split policy, optionally injecting preparation/kernel backends."""
    require(integer(n) and n >= 2, 'N must be an integer at least two')
    require(type(screen) is bool, 'screen must be a bool')
    require(preparation is None or callable(preparation), 'invalid preparation callback')
    require(kernel is None or callable(kernel), 'invalid kernel callback')
    prepared = (prepare if preparation is None else preparation)(n, screen)
    if prepared['terminal']:
        return finish(n, prepared)
    outcome = (batch_layer_union if kernel is None else kernel)(
        n, prepared['selected'], step=12, alpha=2)
    return finish(n, prepared, outcome)


def verify_result(n, result):
    """Independent existing checker; never trusts the screen or generation hooks."""
    return (type(result) is dict and result.get('policy') == 'split_hyperbola'
            and verify_sparse_result(n, result))
