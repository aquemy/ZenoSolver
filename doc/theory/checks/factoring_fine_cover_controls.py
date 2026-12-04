"""Independent exact controls and deterministic paid-work comparison, no timers."""
import argparse
from collections import Counter
from copy import deepcopy
from fractions import Fraction
import hashlib
import json
from math import gcd, isqrt
from pathlib import Path
from random import Random

from factoring_fine_cover_cf import (bounded_convergent, fifth_ceiling,
                                     prepare, safe_radius, verify_cover)
from factoring_global_batching import ceil_fifth_root, partition_intervals
from factoring_global_cover import mask, normal_row, verify_plan
from factoring_line_peeling import require, triangle_vertices
from factoring_symbolic import Panel, lattice_for_residue
from factoring_width_closure import Work, minimum_width


def physical_width(n, left, right, normal):
    a, b = normal
    vertices = ((Fraction(left), Fraction(n, left)),
                (Fraction(right), Fraction(n, right)),
                (Fraction(2*left*right, left+right), Fraction(2*n, left+right)))
    values = [((2*a-b)*x+b*y)/4 for x, y in vertices]
    return max(values)-min(values)


def fifth_comparator(n):
    """Full existing fifth mesh, including point rows, with the same Q3 mask.

    This is a cover-acquisition comparator, not the old factorer's early exits.
    """
    width_work, work, panels = Work(), Counter(), []
    lat = lattice_for_residue(n, 2, 1)
    for left, right in partition_intervals(n, 'fifth'):
        if left == right:
            direction = (1, 0)
            work['singleton_panels'] += 1
        else:
            direction, low, high = minimum_width(triangle_vertices(Panel(n, left, right, lat)), width_work)
            work['width_reductions'] += 1
        row = normal_row(n, left, right, direction)
        work['projection_queries'] += 1
        panels.append(dict(left=left, right=right, normal=list(direction), row=list(row)))
    rows = [p['row'] for p in panels]
    selected = [list(r) for row in rows for r in mask(n, row)]
    total = sum(r[3] for r in selected)
    h = max(1, isqrt(total-1)+1 if total else 1)
    giants = sum((r[3]+h-1)//h for r in selected)
    record = dict(schema_version=1, n=n, method='reach', h=h, panels=panels,
                  rows=rows, selected=selected, giants=giants,
                  proxy=h+len(rows)+giants)
    require(verify_plan(n, record), 'independent fifth cover verification failed')
    return dict(panels=len(rows), selected_groups=len(selected), layer_total=total,
                h=h, giants=giants, proxy=record['proxy'],
                work=dict(work, gauss_steps=width_work.width_gauss_steps,
                          direction_tests=width_work.width_direction_tests))


def run():
    rng, evidence = Random(2026120419), hashlib.sha256()
    counts = Counter()
    def record(value):
        evidence.update(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()+b'\n')
    for numerator in range(1, 36):
        for denominator in range(1, 21):
            for cap in range(1, 9):
                a, b = bounded_convergent(numerator, denominator, cap)
                require(1 <= b <= cap and gcd(a, b) == 1)
                require(abs(a*denominator-b*numerator)*cap <= denominator)
                # Reconstruct every finite CF prefix from its tail, rather
                # than using the generator's numerator/denominator recurrence.
                value, terms, eligible = Fraction(numerator, denominator), [], []
                while True:
                    whole = value.numerator//value.denominator
                    terms.append(whole)
                    rebuilt = Fraction(terms[-1])
                    for term in reversed(terms[:-1]):
                        rebuilt = term+1/rebuilt
                    if rebuilt.denominator > cap:
                        break
                    eligible.append(rebuilt)
                    value -= whole
                    if not value:
                        break
                    value = 1/value
                require(Fraction(a, b) == eligible[-1])
                counts['convergents'] += 1
                record((numerator, denominator, cap, a, b))

    normals = [(a, b) for a in range(-3, 4) for b in range(-3, 4) if a or b]
    for unused in range(2500):
        n, left, width = rng.randrange(1, 10001), rng.randrange(1, 101), rng.randrange(0, 41)
        normal = normals[rng.randrange(len(normals))]
        radius, residual = safe_radius(n, left, normal, width)
        a, b = normal
        def bound(delta):
            return abs(b)*n*delta*delta+residual*left*delta
        require(bound(radius) <= 4*width*left**3 < bound(radius+1))
        require(physical_width(n, left, left+radius, normal) <= width)
        for delta in (0, radius, radius+1, rng.randrange(101)):
            envelope = Fraction(residual*delta, 4*left**2)+Fraction(abs(b)*n*delta**2, 4*left**3)
            require(physical_width(n, left, left+delta, normal) <= envelope)
            counts['width_enclosures'] += 1
        if radius < 200:
            literal = [d for d in range(radius+2) if bound(d) <= 4*width*left**3]
            require(max(literal) == radius)
            counts['literal_radii'] += 1
        counts['signed_radii'] += 1
        counts['zero_width_radii'] += width == 0
        record((n, left, width, normal, radius))

    # Large integers exercise only local analytic preparation, never an
    # exponentially long full cover. No machine-width geometry is assumed.
    for bits in (65, 129, 257):
        n = (1 << (bits-1))+51
        j = fifth_ceiling(n)
        require(j == ceil_fifth_root(n))
        for numerator, denominator in ((1, 1), (2, 3), (9, 10)):
            left = max(j*j, isqrt(n)*numerator//denominator)
            cap = (left+j*j-1)//(j*j)
            a, b = bounded_convergent(n+left*left, 2*left*left, cap)
            radius, residual = safe_radius(n, left, (a, b), j)
            require(radius >= left//j)
            require(physical_width(n, left, left+radius, (a, b)) <= j)
            counts['large_local_panels'] += 1
            record((n, left, j, cap, a, b, radius))

    samples = [n for n in range(7, 1001) if gcd(n, 30) == 1]
    samples += [10007, 10403, 65537, 1000003, 1000033, 16777213, 268435399]
    for n in samples:
        value = prepare(n)
        require(verify_cover(n, value))
        require(value == prepare(n), 'nondeterministic cover')
        require(value['j'] == ceil_fifth_root(n))
        for panel in value['panels']:
            require(tuple(panel['row']) == normal_row(n, panel['left'], panel['right'], panel['normal']))
            if panel['kind'] == 'cf':
                require(physical_width(n, panel['left'], panel['right'], panel['normal']) <= value['j'])
                counts['complete_cf_panels'] += 1
            counts['row_projections'] += 1
        if n <= 1001:
            for x in range(2, isqrt(n)+1):
                if n % x:
                    continue
                y = n//x
                require(any((a*x+b*y-c) % 12 == 0 and 0 <= (a*x+b*y-c)//12 < k
                            for a, b, c, k in value['selected']))
                counts['literal_factor_pairs'] += 1
        counts['complete_covers'] += 1
        record(value)

    comparison = []
    for n in (1009, 10007, 65537, 1000003, 16777213, 268435399):
        cf = prepare(n)
        old = fifth_comparator(n)
        comparison.append(dict(n=n, cf=dict(panels=len(cf['rows']),
                               selected_groups=len(cf['selected']),
                               layer_total=cf['layer_total'], h=cf['h'],
                               giants=cf['giants'], proxy=cf['proxy'], work=cf['work']),
                               fifth_width=old))
        counts['paid_work_comparisons'] += 1
    sample = prepare(1000003)
    mutations = []
    for key, value in (('n', True), ('j', sample['j']+1), ('width_target', 0),
                       ('prefix_end', sample['prefix_end']+1), ('h', 0),
                       ('selected', []), ('panels', []), ('proxy', 0)):
        bad = deepcopy(sample); bad[key] = value; mutations.append(bad)
    for key in ('left', 'right', 'cap', 'residual', 'radius'):
        bad = deepcopy(sample); bad['panels'][1][key] += 1; mutations.append(bad)
    for index in range(4):
        bad = deepcopy(sample); bad['panels'][1]['row'][index] += 1; mutations.append(bad)
    for bad in mutations:
        require(not verify_cover(1000003, bad), 'corrupt cover accepted')
        counts['corruptions'] += 1
    malformed = [lambda: prepare(True), lambda: prepare(9),
                 lambda: safe_radius(1, 0, (1, 1), 1),
                 lambda: safe_radius(1, 1, (0, 0), 1),
                 lambda: bounded_convergent(1, 1, 0),
                 lambda: bounded_convergent(1, True, 2)]
    for attempt in malformed:
        try:
            attempt()
        except ValueError:
            counts['malformed'] += 1
        else:
            require(False, 'malformed input accepted')
    return dict(schema_version=1, status='passed', counts=dict(counts),
                evidence_sha256=evidence.hexdigest(),
                deterministic_comparison=comparison,
                comparison_scope='complete cover acquisition and planned lists; no timings or factoring advantage',
                policy='J=ceil fifthrootN; prefix through2J²; W=J; Q=ceil(L/J²); last bounded convergent')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    text = json.dumps(run(), indent=2, sort_keys=True)+'\n'
    if args.output:
        args.output.write_text(text)
    else:
        print(text, end='')
