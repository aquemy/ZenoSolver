"""Frozen whole-band structural probe; no timings or factorer speed claims."""
import argparse
from fractions import Fraction
import hashlib
import json
from math import isqrt
from pathlib import Path

from factoring_cheap_hyperbola import screened_candidates
from factoring_hyperbola_closure import hyperbola_range
from factoring_projection_support import ProjectionSupport
from factoring_quadratic_support import QuadraticSupport
from factoring_symbolic import Panel, lattice_for_residue


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def ceiling(value):
    return -((-value.numerator)//value.denominator)


def pack(bounds):
    return None if bounds is None else [[x.numerator, x.denominator] for x in bounds]


def levels(bounds):
    return 0 if bounds is None else max(0, bounds[1].numerator//bounds[1].denominator-ceiling(bounds[0])+1)


def physical_oracle(n, left, right, modulus, residue, order, coefficients):
    """Independent physical triangle/AP arithmetic, with no count-engine calls."""
    q = modulus**order
    xs, values, all_values, points, divisors = [], [], [], 0, []
    inv_r = pow(residue, -1, q)
    y0 = n*inv_r % (modulus*modulus)
    lam = -n*pow(residue, -2, modulus) % modulus
    a, b, c, d = coefficients
    for x in range(left, right+1):
        if x % modulus != residue:
            continue
        u = (x-residue)//modulus
        v = (Fraction(n, x)-y0-modulus*lam*u)/(modulus*modulus)
        value = (a+b*u+c*u*u+d*v)/modulus
        all_values.append(value)
        low = max(Fraction(n*(2*left-x), left*left),
                  Fraction(n*(2*right-x), right*right))
        high = Fraction(n*(left+right-x), left*right)
        yl, yh = ceiling(low), high.numerator//high.denominator
        yres = n*pow(x, -1, q) % q
        count = max(0, (yh-yres)//q-(yl-1-yres)//q)
        points += count
        if count:
            xs.append(x)
            values.append(value)
        if n % x == 0:
            divisors.append(x)
            check(count > 0, 'actual factor lost in physical support')
    def bounds(vs):
        return (min(vs), max(vs)) if vs else None
    return dict(xs=xs, points=points, bounds=bounds(values),
                full_bounds=bounds(all_values), divisors=divisors)


def add_counts(target, source):
    for key, value in source.items():
        if type(value) is int:
            target[key] = target.get(key, 0)+value


def setting(n, partitions, kind, modulus):
    root = isqrt(n)
    start, stop = (root+1)//2, root
    width = stop-start+1
    blocks = [(start+i*width//partitions, start+(i+1)*width//partitions-1)
              for i in range(partitions)]
    check(all(a < b for a, b in blocks), 'degenerate fixed partition')
    contexts, engines, work = [], [], {}
    totals = dict(coordinates=0, point_count=0, supported_positions=0,
                  full_levels=0, supported_levels=0, empty_support_contexts=0,
                  strict_level_reductions=0, full_over_cap=0, rescued_at_cap=0,
                  diagnostic_point_queries=0, actual_divisors=0)
    covered = []
    for residue in range(1, modulus, 2):
        quadratic = QuadraticSupport(n, modulus, residue) if kind == 'quadratic' else None
        lattice = quadratic.base if quadratic else lattice_for_residue(n, modulus, residue)
        affine_calls = 0
        for left, right in blocks:
            panel = Panel(n, left, right, lattice)
            projection = ProjectionSupport(panel, quadratic)
            coefficients = (next(screened_candidates(panel))[0] if panel.lo < panel.hi
                            else (-modulus*panel.lo, modulus, 0, 0))
            full = hyperbola_range(panel, coefficients)
            points = quadratic.count(panel) if quadratic else panel.count()
            totals['diagnostic_point_queries'] += 1
            distinct = projection.count()
            supported = projection.hyperbola_range(coefficients)
            oracle = physical_oracle(n, left, right, modulus, residue,
                                     3 if quadratic else 2, coefficients)
            check(points == oracle['points'], 'point-count oracle mismatch')
            check(distinct == len(oracle['xs']), 'distinct-count oracle mismatch')
            check(full == oracle['full_bounds'], 'full-range oracle mismatch')
            check(supported == oracle['bounds'], 'supported-range oracle mismatch')
            coordinates = max(0, panel.hi-panel.lo+1)
            full_k, support_k = levels(full), levels(supported)
            check(support_k <= full_k, 'projection widened integer levels')
            report = projection.report()
            add_counts(work, report['projection'])
            affine_calls += panel.count_calls
            contexts.append(dict(residue=residue, interval=[left,right],
                coefficients=list(coefficients), coordinates=coordinates,
                points=points, supported_positions=distinct,
                full_range=pack(full), supported_range=pack(supported),
                full_levels=full_k, supported_levels=support_k,
                dense_interval=report['dense_interval'], work=report['projection']))
            totals['coordinates'] += coordinates
            totals['point_count'] += points
            totals['supported_positions'] += distinct
            totals['full_levels'] += full_k
            totals['supported_levels'] += support_k
            totals['empty_support_contexts'] += distinct == 0
            totals['strict_level_reductions'] += support_k < full_k
            totals['full_over_cap'] += full_k > 52
            totals['rescued_at_cap'] += full_k > 52 and support_k <= 52
            totals['actual_divisors'] += len(oracle['divisors'])
            covered.extend(range(residue+modulus*panel.lo, residue+modulus*panel.hi+1, modulus))
        engines.append(dict(residue=residue, report=quadratic.report('cached') if quadratic else
                            dict(base_modular_inversions=1, panel_count_calls=affine_calls)))
    expected = [x for x in range(start, stop+1) if x % 2]
    check(sorted(covered) == expected, 'physical band not covered exactly once')
    check(totals['actual_divisors'] == sum(n%x == 0 for x in expected), 'factor coverage mismatch')
    return dict(n=n, partitions=partitions, kind=kind, modulus=modulus,
                band=[start,stop], residue_contexts=modulus//2,
                panel_contexts=len(contexts), totals=totals,
                projection_work=work, count_engines=engines, contexts=contexts)


def run():
    settings = []
    for exponent in (14,18,22):
        for offset in (1,123):
            n = 2**exponent+offset
            for partitions in (1,4,16):
                for kind, moduli in (('affine',(2,4,16)),('quadratic',(4,16))):
                    for modulus in moduli:
                        settings.append(setting(n, partitions, kind, modulus))
    check(len(settings) == 90, 'incomplete fixed grid')
    digest = hashlib.sha256(json.dumps(settings,sort_keys=True,separators=(',',':')).encode()).hexdigest()
    return dict(schema_version=1, protocol='factoring-projection-protocol.md',
                protocol_commit='88dbb1b',
                protocol_deviations=['After the first run, strict integer validation was added for malformed panel line tuples. All valid-input settings and counters are unchanged.'],
                original_primitive_sha256='c56198f57e95859ae97d189dbbca1d7e35c93517d615aab0c429cbd0213adb42',
                primitive_sha256=hashlib.sha256(Path(__file__).with_name('factoring_projection_support.py').read_bytes()).hexdigest(),
                output_contract='structural counts, not complete factoring timings',
                settings=len(settings), panel_contexts=sum(x['panel_contexts'] for x in settings),
                oracle_mismatches=0, settings_sha256=digest, records=settings)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = json.dumps(run(), indent=2, sort_keys=True)+'\n'
    if args.output:
        args.output.write_text(result)
    else:
        print(result, end='')
