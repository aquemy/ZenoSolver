"""Two fixed bounded positive probes, followed by the complete split search.

terminal_width16 prepares only the last two dyadic panels, largest first. In
each it tests at most eight mod-three-admissible levels just above the exact
real minimum of the selected linear form on the hyperbola. terminal_fermat16
tests sixteen ordinary even Fermat sums. Both are known weighted/ordinary
Fermat-style recoveries; neither establishes a new factoring bound.

Failed probes are not exclusion certificates. They restart the unchanged
split_hyperbola search, including its own complete width52 fallback. Probe
histories and counters are diagnostic; the checker certifies a proper factor
by multiplication or checks the complete fallback's independent exclusion.
"""
from fractions import Fraction
from math import gcd, isqrt

from factoring_global_batching import prepare_panel
from factoring_layer_bsgs import line_factor
from factoring_line_peeling import integer, require
from factoring_sparse_search import factor as complete_factor, verify_result as verify_complete
from factoring_symbolic import Panel, lattice_for_residue

POLICIES = ('terminal_width16', 'terminal_fermat16')
SCHEMA = 'early_dyadic_recovery'
LINE_BUDGET = 16
PANEL_BUDGET = 8


def terminal_intervals(n):
    """Last at most two original dyadic intervals, without constructing earlier ones."""
    require(integer(n) and n >= 2, 'invalid terminal interval input')
    limit = isqrt(n)
    if limit < 2:
        return []
    left = 1 << (limit.bit_length()-1)
    intervals = [(left, limit)]
    if left//2 >= 2:
        intervals.append((left//2, left-1))
    return intervals


def minimum_ceiling(n, a, b, left, right):
    """Exact ceil(min_{left<=x<=right} a*x+b*N/x), including signed coefficients."""
    require(all(integer(v) for v in (n, a, b, left, right))
            and n > 0 and 0 < left <= right and (a or b), 'invalid minimum input')
    if a > 0 and b > 0 and a*left*left <= b*n <= a*right*right:
        square = 4*a*b*n
        root = isqrt(square)
        return root+(root*root < square)
    value = min(Fraction(a*left*left+b*n, left),
                Fraction(a*right*right+b*n, right))
    return -((-value.numerator)//value.denominator)


def factor(n, policy='terminal_width16'):
    require(integer(n) and n >= 2, 'N must be an integer at least two')
    require(type(policy) is str and policy in POLICIES, 'unknown early policy')
    probes = []
    work = dict(parity_checks=1, small_prime_checks=0, square_checks=0,
                prepared_panels=0, singleton_checks=0, minimum_bound_calls=0,
                mask_trials=0, line_checks=0, used_fallback=False,
                geometry={'width_gauss_steps': 0, 'width_direction_tests': 0},
                fallback={})

    def done(divisor, reason, fallback=None):
        require(divisor is None or integer(divisor) and 1 < divisor < n
                and n % divisor == 0, 'invalid recovered factor')
        return dict(schema_version=1, kind=SCHEMA, n=n, policy=policy,
                    factor=divisor, cofactor=None if divisor is None else n//divisor,
                    reason=reason, probes=probes, fallback=fallback, work=work)

    # These prechecks are the same as the unchanged complete split policy.
    if n % 2 == 0:
        return done(2 if n > 2 else None, 'even')
    for prime in (3, 5):
        work['small_prime_checks'] += 1
        divisor = gcd(n, prime)
        if divisor > 1:
            return done(None if divisor == n else divisor, 'small_prime')
    root = isqrt(n)
    work['square_checks'] += 1
    if root*root == n:
        return done(root, 'square')

    if policy == 'terminal_fermat16':
        # For odd N every factor pair has even sum. No mod-three sieve here.
        ceiling = isqrt(4*n)+1  # The square precheck makes 4*N nonsquare.
        start = ceiling+(ceiling % 2)
        probe = dict(kind='fermat', start=start, tested=[])
        probes.append(probe)
        for offset in range(LINE_BUDGET):
            value = start+2*offset
            probe['tested'].append(value)
            work['line_checks'] += 1
            divisor = line_factor(n, 1, 1, value)
            if divisor is not None:
                return done(divisor, 'early_fermat_line')
    else:
        lattice = lattice_for_residue(n, 2, 1)
        for left, right in terminal_intervals(n):
            if left == right:
                probes.append(dict(kind='singleton', left=left, right=right))
                work['singleton_checks'] += 1
                if n % left == 0:
                    return done(left, 'early_singleton')
                continue
            description, layer = prepare_panel(Panel(n, left, right, lattice),
                                               'width', work['geometry'])
            work['prepared_panels'] += 1
            a, b, c0, count = layer
            lower = minimum_ceiling(n, a, b, left, right)
            work['minimum_bound_calls'] += 1
            start = max(0, -((c0-lower)//4))
            # x=+/-1 mod 3 implies y=+/-N with the same sign.
            allowed = sorted({(a+b*n-c0) % 3, (-a-b*n-c0) % 3})
            probe = dict(kind='width', panel=description, layer=list(layer),
                         minimum_ceiling=lower, start=start, allowed=allowed,
                         tested=[])
            probes.append(probe)
            index = start
            while index < count and len(probe['tested']) < PANEL_BUDGET:
                work['mask_trials'] += 1
                if index % 3 in allowed:
                    probe['tested'].append(index)
                    work['line_checks'] += 1
                    divisor = line_factor(n, a, b, c0+4*index)
                    if divisor is not None:
                        return done(divisor, 'early_width_line')
                index += 1

    # Do not reuse unverified negative conclusions or hide duplicated setup.
    work['used_fallback'] = True
    fallback = complete_factor(n, policy='split_hyperbola')
    work['fallback'] = fallback['work']
    return done(fallback['factor'], 'complete_fallback', fallback)


def verify_result(n, result):
    """Check the mathematical outcome, independently of the bounded probe generator.

    Diagnostic probes/work do not certify that a particular execution occurred.
    A negative result must carry the complete unchanged fallback certificate.
    """
    try:
        require(integer(n) and n >= 2 and type(result) is dict and set(result) == {
            'schema_version', 'kind', 'n', 'policy', 'factor', 'cofactor',
            'reason', 'probes', 'fallback', 'work'})
        require(integer(result['schema_version']) and result['schema_version'] == 1
                and type(result['kind']) is str and result['kind'] == SCHEMA
                and integer(result['n']) and result['n'] == n)
        require(type(result['policy']) is str and result['policy'] in POLICIES
                and type(result['reason']) is str and type(result['probes']) is list
                and type(result['work']) is dict)
        require(result['reason'] in ('even', 'small_prime', 'square', 'early_singleton',
                'early_width_line', 'early_fermat_line', 'complete_fallback'))
        divisor = result['factor']
        if divisor is not None:
            return (integer(divisor) and 1 < divisor < n and integer(result['cofactor'])
                    and 1 < result['cofactor'] < n and divisor*result['cofactor'] == n)
        require(result['cofactor'] is None)
        if n in (2, 3, 5):
            return (result['reason'] == ('even' if n == 2 else 'small_prime')
                    and result['fallback'] is None and result['probes'] == [])
        require(result['reason'] == 'complete_fallback')
        fallback = result['fallback']
        require(type(fallback) is dict and fallback.get('factor') is None
                and fallback.get('policy') == 'split_hyperbola')
        return verify_complete(n, fallback)
    except (ArithmeticError, AttributeError, KeyError, IndexError, TypeError, ValueError, RecursionError):
        return False
