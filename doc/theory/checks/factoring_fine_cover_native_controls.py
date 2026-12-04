"""Deterministic old-input controls for the complete native CF gate; no timings."""
from copy import deepcopy
from hashlib import sha256
import json
from math import isqrt

from factoring_fine_cover_native_search import (POLICIES, factor, prepare, finish_prepared,
                                               verify_prepared, verify_result)
from factoring_global_batching import batch_layer_union
from factoring_native_search import setup, batch
from factoring_fine_cover_native_comparison import check_result


def ensure(condition, message):
    if not condition:
        raise ValueError(message)


def oracle(n):
    return next((d for d in range(2, isqrt(n)+1) if n % d == 0), None)


def literal_rows(rows, step):
    # Canonical physical lines, not generator interval or endpoint-sweep logic.
    values = set()
    for a, b, c, k in rows:
        sign = 1 if a > 0 or a == 0 and b > 0 else -1
        for index in range(k):
            values.add((sign*a, sign*b, sign*(c+step*index)))
    return values


def run():
    setup()
    digest = sha256()
    counts = dict(complete_queries=0, negative_results=0, preparation_checks=0,
                  literal_unions=0, literal_masks=0, kernel_differentials=0,
                  prepared_repeat_checks=0, real_fallbacks=0, corruptions=0,
                  malformed_inputs=0, common_positive_boundary=0)
    results = {}
    old_inputs = list(range(2, 257))+[1009, 10007, 65537, 1000003,
                                    1009*1013, 65537*65539, 1048583*1048589]
    for n in old_inputs:
        truth = oracle(n) if n <= 1000003 else True
        for policy in POLICIES:
            prepared = prepare(n, policy)
            ensure(verify_prepared(n, prepared), 'prepared coverage rejected')
            counts['preparation_checks'] += 1
            before = json.dumps(prepared, sort_keys=True)
            result = finish_prepared(n, prepared)
            ensure(json.dumps(prepared, sort_keys=True) == before, 'finish mutated reusable preparation')
            ensure(verify_result(n, result) and check_result(n, result, policy), 'complete result rejected')
            ensure((result['factor'] is None) == (truth is None), 'independent factor oracle disagrees')
            counts['complete_queries'] += 1
            counts['negative_results'] += result['factor'] is None
            counts['real_fallbacks'] += result['reason'] == 'width_fallback'
            if n < 128 and not prepared['terminal']:
                ensure(literal_rows(prepared['rows'], 4) == literal_rows(prepared['raw'], 4),
                       'physical form union changed exact represented lines')
                counts['literal_unions'] += 1
                image = literal_rows(prepared['selected'], 12)
                expected = {(a, b, c) for a, b, c in literal_rows(prepared['rows'], 4)
                            if any((a*x+b*y-c) % 3 == 0 for x in (1, 2) for y in (1, 2)
                                   if x*y % 3 == n % 3)}
                ensure(image == expected, 'literal unit-mask set mismatch')
                counts['literal_masks'] += 1
            if n in (77, 1009, 65537, 1009*1013) and not prepared['terminal']:
                native = batch(n, prepared['selected'], step=12, alpha=2)
                python = batch_layer_union(n, prepared['selected'], step=12, alpha=2)
                ensure(native == python, 'native kernel differs from unchanged Python kernel')
                counts['kernel_differentials'] += 1
                ensure(factor(n, policy) == result and finish_prepared(n, prepared) == result,
                       'complete/prepared dispatch differs')
                counts['prepared_repeat_checks'] += 2
            if n in (1009, 65537, 1009*1013):
                results[(n, policy)] = result
            digest.update(json.dumps(result, sort_keys=True, separators=(',', ':')).encode())
    for policy in POLICIES:
        result = results[(1009, policy)]
        ensure(result['factor'] is None and result['reason'] == 'complete_prime_exclusion',
               'chosen negative corruption fixture changed')
        variants = []
        for key in ('raw', 'rows', 'selected'):
            broken = deepcopy(result)
            broken['prepared'][key][0][2] += 4
            variants.append(broken)
        broken = deepcopy(result)
        broken['prepared']['cover']['panels'][0]['right'] += 1
        variants.append(broken)
        broken = deepcopy(result)
        broken['n'] = 1013
        variants.append(broken)
        broken = deepcopy(result)
        broken['factor'], broken['cofactor'] = 1, 1009
        variants.append(broken)
        broken = deepcopy(result)
        broken['prepared']['selected'] = []
        variants.append(broken)
        broken = deepcopy(result)
        broken['prepared']['terminal'] = True
        variants.append(broken)
        for broken in variants:
            ensure(not verify_result(1009, broken), 'forged exclusion accepted')
            counts['corruptions'] += 1
    for policy in POLICIES:
        for n in (14, 21, 25, 49):
            broken = factor(n, policy)
            ensure(broken['prepared']['terminal'] and broken['factor'] is not None, 'terminal fixture changed')
            broken['factor'] = broken['cofactor'] = None
            ensure(not verify_result(n, broken), 'terminal positive corrupted into false negative')
            counts['corruptions'] += 1
    for policy in POLICIES:
        for n in (True, False, None, -1, 0, 1, 2.0, '7', 1 << 64):
            try:
                prepare(n, policy)
            except (TypeError, ValueError):
                counts['malformed_inputs'] += 1
            else:
                raise ValueError('malformed N accepted')
    for policy in (None, True, '', 'cf_automatic'):
        try:
            prepare(77, policy)
        except ValueError:
            counts['malformed_inputs'] += 1
        else:
            raise ValueError('malformed policy accepted')
    for method in ('cf_raw', 'cf_coalesced', 'coarse_native', 'coarse_coalesced',
                   'flint_brent', 'cf_raw_zero_prep', 'cf_coalesced_zero_prep'):
        for candidate, accepted in ((dict(n=77, factor=7, cofactor=11), True),
                                    (dict(n=77, factor=True, cofactor=77), False),
                                    (dict(n=77, factor=7, cofactor=12), False),
                                    (dict(n=77, factor=77, cofactor=1), False)):
            ensure(check_result(77, candidate, method) == accepted, 'positive boundary differs')
            counts['common_positive_boundary'] += 1
    ensure(counts['real_fallbacks'] > 0, 'real unresolved-order fallback not exercised')
    return dict(schema_version=1, status='passed', scope='old inputs only; no query timing',
                counts=counts, evidence_sha256=digest.hexdigest())


if __name__ == '__main__':
    print(json.dumps(run(), sort_keys=True, indent=2))
