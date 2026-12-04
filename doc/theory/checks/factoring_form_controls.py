"""Untimed independent controls for exact physical-form interval compression.

The literal oracle identifies equations up to sign only, matching the claimed
union. It does not identify arbitrary scalar multiples. Cohort diagnostics
prepare each N once and perform no cohort factor search or timing.
"""
import argparse
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
from math import gcd, isqrt
from pathlib import Path
from random import Random

import factoring_form_compression as search
from factoring_form_cohort import load as load_cohort

BASE = Path(__file__).resolve().parent


def ensure(condition, message):
    if not condition:
        raise RuntimeError(message)


def trial(n):
    return next((d for d in range(2, isqrt(n)+1) if n % d == 0), None)


def equations(rows, step):
    output = set()
    for a, b, c, count in rows:
        sign = -1 if a < 0 or a == 0 and b < 0 else 1
        for index in range(count):
            output.add((sign*a, sign*b, sign*(c+step*index)))
    return output


def masked_equations(n, rows, step):
    return {(a, b, c) for a, b, c in equations(rows, step)
            if any((x*y-n) % 3 == 0 and (a*x+b*y-c) % 3 == 0
                   for x in (1, 2) for y in (1, 2))}


def mask_rows(n, rows):
    output = []
    for a, b, c, count in rows:
        for residue in range(3):
            if residue < count and any((x*y-n) % 3 == 0 and
                                       (a*x+b*y-c-4*residue) % 3 == 0
                                       for x in (1, 2) for y in (1, 2)):
                output.append((a, b, c+4*residue, (count-1-residue)//3+1))
    return output


def giant_count(rows, size):
    return sum((row[3]+size-1)//size for row in rows)


def layout(rows):
    total = sum(row[3] for row in rows)
    size = isqrt(total-1)+1 if total else 0
    giants = giant_count(rows, size) if size else 0
    return dict(levels=total, baby_length=size, giant_count=giants, list_count=size+giants)


def union_controls(counts, digest):
    rng = Random(2026120403)
    cases = [[], [(1, 2, 0, 0)], [(1, 2, -8, 3), (1, 2, 4, 2)],
             [(1, 2, 0, 2), (1, 2, 12, 2)], [(1, 2, 0, 2), (1, 2, 9, 2)],
             [(1, 2, -8, 5), (-1, -2, -8, 5)],
             [(0, -1, -8, 4), (0, 1, -4, 3)],
             [(1, 2, 0, 4), (1, 2, 4, 2), (1, 2, 0, 4)]]
    for unused in range(600):
        rows = []
        for unused_row in range(rng.randrange(17)):
            a, b = rng.randrange(-3, 4), rng.randrange(-3, 4)
            if a == b == 0:
                b = 1
            rows.append((a, b, rng.randrange(-40, 41), rng.randrange(13)))
            if rng.randrange(5) == 0:
                rows.append(rows[-1])
        cases.append(rows)
    for rows in cases:
        for step in (1, 2, 4, 7, 12):
            work = Counter()
            merged = search.coalesce(rows, work, step=step)
            ensure(equations(rows, step) == equations(merged, step), 'literal union mismatch')
            ensure(search.coalesce(merged, step=step) == merged, 'union is not idempotent')
            ensure(search.coalesce(list(reversed(rows)), step=step) == merged,
                   'union depends on input order')
            ensure(all(row[0] > 0 or row[0] == 0 and row[1] > 0 for row in merged),
                   'noncanonical sign')
            ensure(sum(row[3] for row in merged) == len(equations(rows, step)),
                   'merged counts double-count or miss a level')
            ensure(work['input_row_visits'] == len(rows) and work['output_groups'] == len(merged),
                   'row accounting mismatch')
            for size in (1, 2, 3, 7, 16):
                ensure(giant_count(merged, size) <= giant_count(rows, size),
                       'fixed-budget giant count grew')
                counts['fixed_budget_checks'] += 1
            if step == 4:
                ensure(search._sweep_union(rows) == merged, 'endpoint sweep differs from merge')
                counts['independent_sweep_checks'] += 1
                for n in (101, 103):
                    before, after = mask_rows(n, rows), mask_rows(n, merged)
                    ensure(search._literal_mask(n, rows) == before, 'checker mask differs')
                    ensure(search._split_layers(n, rows, Counter()) == before,
                           'generator mask differs from unit-pair oracle')
                    ensure(search._split_layers(n, merged, Counter()) == after,
                           'merged mask differs from unit-pair oracle')
                    ensure(equations(before, 12) == masked_equations(n, rows, 4) ==
                           equations(after, 12), 'union changed masked equations')
                    for size in (1, 2, 3, 7, 16):
                        ensure(giant_count(after, size) <= giant_count(before, size),
                               'masked fixed-budget giant count grew')
                        counts['masked_fixed_budget_checks'] += 1
                    counts['literal_mask_checks'] += 1
            counts['literal_union_checks'] += 1
            digest.update(json.dumps([rows, step, merged], separators=(',', ':')).encode())
    for rows, step in [([(0, 0, 0, 1)], 4), ([(1, 0, 0, -1)], 4),
                       ([(True, 0, 0, 1)], 4), ([(1, 0, 0.0, 1)], 4),
                       ([(1, 0, 0, True)], 4), ([(1, 0, 0, 1)], 0),
                       ([(1, 0, 0, 1)], True)]:
        try:
            search.coalesce(rows, step=step)
        except ValueError:
            counts['rejected_union_inputs'] += 1
        else:
            raise RuntimeError('invalid union input accepted')


def search_controls(counts, digest):
    negatives, positives, fallback_records = {}, {}, []
    for n in list(range(2, 182)) + [257, 1009, 10007, 1000003, 1009*1013]:
        for merge in (False, True):
            result = search.factor(n, merge)
            ensure(search.verify_result(n, result), 'valid factor search result rejected')
            ensure((result['factor'] is None) == (trial(n) is None), 'trial oracle differs')
            ensure(result['work']['used_width_fallback'] == (result['reason'] == 'width_fallback'),
                   'fallback diagnostic differs')
            counts['complete_search_checks'] += 1
            counts['negative_results' if result['factor'] is None else 'positive_results'] += 1
            if n == 1000003:
                ensure(result['reason'] == 'complete_prime_exclusion', 'negative fixture missing')
                negatives[merge] = result
            if n == 1009*1013:
                positives[merge] = result
            if result['reason'] == 'width_fallback':
                fallback_records.append((n, result))
            digest.update(json.dumps([n, merge, result], sort_keys=True, separators=(',', ':')).encode())

    def reject(n, bad):
        ensure(not search.verify_result(n, bad), 'malformed certificate accepted')
        counts['rejected_certificates'] += 1

    for merge, good in negatives.items():
        for key, value in [('schema_version', True), ('schema_version', 2), ('n', True),
                           ('n', 1000005), ('policy', 'bad'), ('merge', 1), ('factor', True),
                           ('cofactor', 1), ('reason', 'square'), ('panels', ()),
                           ('selected', []), ('fallback', {})]:
            bad = deepcopy(good); bad[key] = value; reject(1000003, bad)
        for key in ('schema_version', 'policy', 'n', 'merge', 'factor', 'cofactor',
                    'reason', 'panels', 'selected', 'fallback'):
            bad = deepcopy(good); del bad[key]; reject(1000003, bad)
        for action in (lambda x: x['panels'].pop(), lambda x: x['panels'].reverse(),
                       lambda x: x['panels'].__setitem__(1, x['panels'][0]),
                       lambda x: x['selected'].pop()):
            bad = deepcopy(good); action(bad); reject(1000003, bad)
        index = next(i for i, row in enumerate(good['panels']) if row['kind'] != 'singleton')
        for key, value in [('left', True), ('right', 0), ('kind', 'bad'),
                           ('normal', [0, 0]), ('normal', [True, 0]),
                           ('lower', True), ('upper', 1.0)]:
            bad = deepcopy(good); bad['panels'][index][key] = value; reject(1000003, bad)
        for key in ('lower', 'upper'):
            bad = deepcopy(good); bad['panels'][index][key] += 1; reject(1000003, bad)
        for value in (True, 1.0):
            bad = deepcopy(good); bad['selected'] = [list(row) for row in bad['selected']]
            position = next((i, j) for i, row in enumerate(bad['selected'])
                            for j, scalar in enumerate(row) if scalar == 1)
            bad['selected'][position[0]][position[1]] = value; reject(1000003, bad)
        bad = deepcopy(good); bad['selected'] = [list(row) for row in bad['selected']]
        bad['selected'][0][2] += 12; reject(1000003, bad)
        for key, value in [('factor', 1), ('factor', 1009*1013), ('factor', True),
                           ('factor', 1009.0), ('cofactor', 1), ('cofactor', False),
                           ('cofactor', 1013.0)]:
            bad = deepcopy(positives[merge]); bad[key] = value; reject(1009*1013, bad)
        bad = deepcopy(positives[merge]); bad.update(factor=None, cofactor=None,
                                                   reason='complete_prime_exclusion', fallback=None)
        reject(1009*1013, bad)
    for bad in (None, {}, [], True):
        reject(1000003, bad)
    for n, result in fallback_records:
        bad = deepcopy(result); bad['fallback'] = None; reject(n, bad)
        counts['actual_fallback_checks'] += 1

    disabled = ('prepare', 'coalesce', '_prepare_interval', '_split_layers',
                'batch_layer_union', 'partition_intervals')
    saved = {name: getattr(search, name) for name in disabled}
    def forbidden(*args, **kwargs):
        raise RuntimeError('negative checker called generator')
    try:
        for name in disabled:
            setattr(search, name, forbidden)
        for good in negatives.values():
            ensure(search.verify_result(1000003, good), 'independent checker called generator')
            counts['generator_independent_negative_checks'] += 1
    finally:
        for name, function in saved.items():
            setattr(search, name, function)
    original = search.batch_layer_union
    def unresolved(*args, **kwargs):
        return dict(status='unresolved', factor=None, reason='control', work={'forced_unresolved': 1})
    try:
        search.batch_layer_union = unresolved
        for n in (1009, 1009*1013):
            for merge in (False, True):
                result = search.factor(n, merge)
                ensure(result['reason'] == 'width_fallback' and search.verify_result(n, result),
                       'unresolved failed complete fallback')
                ensure(result['work']['kernel'] == {'forced_unresolved': 1},
                       'fallback discarded attempted work')
                ensure((result['factor'] is None) == (trial(n) is None), 'fallback oracle differs')
                counts['forced_fallback_checks'] += 1
    finally:
        search.batch_layer_union = original


def cohort_controls(counts, digest):
    output = []
    for record in load_cohort():
        n = record['n']
        prepared = search.prepare(n, merge=False)
        if prepared['terminal']:
            ensure(prepared['factor'] is not None and n % prepared['factor'] == 0,
                   'cohort preparation terminal result invalid')
            output.append(dict(id=record['id'], n=n, terminal=True,
                               reason=prepared['reason'], preparation_work=prepared['work']))
            counts['cohort_preparation_terminals'] += 1
            continue
        raw = prepared['raw']
        merge_work = Counter()
        merged = search.coalesce(raw, merge_work)
        ensure(search._sweep_union(raw) == merged, 'cohort sweep differs')
        before, after = mask_rows(n, raw), mask_rows(n, merged)
        ensure(before == prepared['selected'], 'cohort unmerged mask differs')
        mask_work = Counter()
        ensure(after == search._split_layers(n, merged, mask_work), 'cohort merged mask differs')
        first, second = layout(before), layout(after)
        ensure(first == dict(levels=prepared['work']['retained_levels'],
                             baby_length=prepared['work']['baby_length'],
                             giant_count=prepared['work']['giant_bound'],
                             list_count=prepared['work']['list_size']), 'cohort count diagnostics differ')
        fixed = first['baby_length']
        fixed_before = giant_count(before, fixed) if fixed else 0
        fixed_after = giant_count(after, fixed) if fixed else 0
        ensure(fixed_after <= fixed_before, 'cohort fixed-budget giant count grew')
        ensure(sum(row[3] for row in merged) <= sum(row[3] for row in raw), 'cohort union grew')
        item = dict(id=record['id'], n=n, terminal=False,
                    raw_groups=len(raw), merged_groups=len(merged),
                    distinct_form_keys=merge_work['distinct_form_keys'],
                    raw_levels=sum(row[3] for row in raw), merged_levels=sum(row[3] for row in merged),
                    masked_raw_groups=len(before), masked_merged_groups=len(after),
                    unmerged_policy_layout=first, merged_policy_layout=second,
                    fixed_baby_length=fixed, fixed_before_giants=fixed_before,
                    fixed_after_giants=fixed_after, preparation_work=prepared['work'],
                    merge_work=dict(merge_work), merged_mask_work=dict(mask_work))
        output.append(item)
        counts['cohort_preparations'] += 1
        counts['cohort_rows_checked'] += len(raw)
        digest.update(json.dumps(item, sort_keys=True, separators=(',', ':')).encode())
    return output


def driver_controls(counts, digest):
    import factoring_form_comparison as driver
    inputs, rows = load_cohort(), []
    for rep in range(3):
        for index, item in enumerate(inputs):
            methods = ('fine', 'merged_fine', 'coarse')
            start = (rep+index) % 3
            for method in methods[start:]+methods[:start]:
                rows.append(dict(rep=rep, id=item['id'], n=item['n'], method=method,
                                 status='ok', seconds=(index+1)/1000 + rep/100000,
                                 factor=item['p'], reason='control', work={'logical': index}))
    good = driver.summarize(rows, inputs)
    ensure(good['complete_success'] and good['queries'] == 216, 'synthetic driver coverage')
    mutations = []
    bad = deepcopy(rows); bad[0], bad[1] = bad[1], bad[0]; mutations.append(bad)
    mutations.append(deepcopy(rows)+[deepcopy(rows[0])])
    mutations.append(deepcopy(rows[:-1]))
    for value in (float('nan'), float('inf'), -1, True, 31):
        bad = deepcopy(rows); bad[0]['seconds'] = value; mutations.append(bad)
    for key, value in [('factor', 1), ('reason', 'changed'), ('work', {'changed': 1})]:
        bad = deepcopy(rows); bad[0][key] = value; mutations.append(bad)
    for bad in mutations:
        try:
            driver.summarize(bad, inputs)
        except ValueError:
            counts['rejected_driver_corruptions'] += 1
        else:
            raise RuntimeError('driver accepted corrupted synthetic evidence')
    failed = deepcopy(rows)
    failed[0].update(status='TimeoutError', seconds=31, error='control timeout')
    retained = driver.summarize(failed, inputs)
    ensure(not retained['complete_success'] and retained['failures'] == [failed[0]]
           and 'promotion_pass' not in retained, 'driver dropped failure or invented complete median')
    for value in (None, True, 1, inputs[0]['n'], float(inputs[0]['p'])):
        ensure(not driver.valid(inputs[0]['n'], {'factor': value, 'cofactor': inputs[0]['q']}),
               'driver accepted invalid strict factor')
        counts['driver_strict_factor_checks'] += 1
    counts['synthetic_driver_queries'] += len(rows)
    counts['retained_driver_failures'] += 1
    digest.update(json.dumps(good, sort_keys=True, separators=(',', ':')).encode())


def run():
    counts, digest = Counter(), sha256()
    union_controls(counts, digest)
    search_controls(counts, digest)
    cohort = cohort_controls(counts, digest)
    driver_controls(counts, digest)
    return dict(schema_version=1, status='pass',
                scope='untimed literal equation union, masks, exact counts and complete-search controls',
                counts=dict(sorted(counts.items())), evidence_sha256=digest.hexdigest(),
                cohort_diagnostics=cohort,
                cohort_note='Each N prepared once. Layout counts are planned full lists, not executed work or timing.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    text = json.dumps(run(), sort_keys=True, indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    else:
        print(text, end='')
