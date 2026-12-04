"""Untimed exact-oracle controls for the two frozen bounded early probes."""
import argparse
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
from itertools import islice
import json
from math import isqrt
from pathlib import Path

import factoring_early_recovery as search
from factoring_global_batching import partition_intervals
from factoring_progressive_batching import _checked_layer
from factoring_symbolic import lattice_for_residue


def ensure(condition, message):
    if not condition:
        raise RuntimeError(message)


def divisors(n):
    found = set()
    for d in range(2, isqrt(n)+1):
        if n % d == 0:
            found.update((d, n//d))
    return sorted(found)


def exists_below(n, a, b, left, right, threshold):
    """Independent decision: min of a*x^2-threshold*x+b*N is nonpositive."""
    points = [Fraction(left), Fraction(right)]
    if a > 0:
        vertex = Fraction(threshold, 2*a)
        if left <= vertex <= right:
            points.append(vertex)
    return min(a*x*x-threshold*x+b*n for x in points) <= 0


def check_schedule(n, result, factors, counts):
    work, probes = result['work'], result['probes']
    ensure(0 <= work['line_checks'] <= 16, 'line budget exceeded')
    ensure(0 <= work['mask_trials'] <= 48, 'mask budget exceeded')
    ensure(work['prepared_panels'] <= 2, 'panel budget exceeded')
    ensure(work['used_fallback'] == (result['reason'] == 'complete_fallback'),
           'fallback flag differs')
    if work['used_fallback']:
        ensure(result['fallback']['policy'] == 'split_hyperbola'
               and work['fallback'] == result['fallback']['work'], 'missing fallback work')
    else:
        ensure(result['fallback'] is None and work['fallback'] == {}, 'unexpected fallback')
    total_lines = total_masks = panels = singletons = 0
    matched_lines = []
    if result['policy'] == 'terminal_width16':
        intervals = list(reversed(list(partition_intervals(n, 'dyadic'))[-2:]))
        ensure(len(probes) <= len(intervals), 'too many terminal probes')
        lattice = lattice_for_residue(n, 2, 1) if n % 2 else None
        for probe, (left, right) in zip(probes, intervals):
            if probe['kind'] == 'singleton':
                ensure(probe == dict(kind='singleton', left=left, right=right)
                       and left == right, 'wrong terminal singleton')
                singletons += 1
                continue
            ensure(probe['kind'] == 'width' and left < right, 'wrong probe kind')
            panels += 1
            layer = _checked_layer(n, lattice, probe['panel'], left, right)
            ensure(list(layer) == probe['layer'], 'physical layer reconstruction differs')
            a, b, c0, count = layer
            lower = probe['minimum_ceiling']
            ensure(exists_below(n, a, b, left, right, lower)
                   and not exists_below(n, a, b, left, right, lower-1), 'minimum is not exact')
            start = max(0, -((c0-lower)//4))
            allowed = sorted({r for r in range(3) for x in (1, 2) for y in (1, 2)
                              if (x*y-n) % 3 == 0 and (a*x+b*y-c0-4*r) % 3 == 0})
            ensure(probe['start'] == start and probe['allowed'] == allowed, 'wrong start or mask')
            expected = list(islice((j for j in range(start, count) if j % 3 in allowed), 8))
            tested = probe['tested']
            ensure(tested == expected[:len(tested)] and len(tested) <= 8,
                   'wrong bounded candidate order')
            total_lines += len(tested)
            stopped = bool(tested and (len(tested) == 8 or
                            any(a*d+b*(n//d) == c0+4*tested[-1] for d in factors)))
            total_masks += tested[-1]-start+1 if stopped else max(0, count-start)
            for index in tested:
                hits = [d for d in factors if a*d+b*(n//d) == c0+4*index]
                matched_lines.append(bool(hits))
                counts['literal_line_checks'] += 1
            if result['reason'] == 'complete_fallback':
                ensure(tested == expected, 'miss omitted bounded candidates')
        if result['reason'] == 'complete_fallback':
            ensure(len(probes) == len(intervals), 'miss omitted terminal interval')
        ensure((panels, singletons, total_masks) ==
               (work['prepared_panels'], work['singleton_checks'], work['mask_trials']),
               'width work accounting differs')
        ensure(work['minimum_bound_calls'] == panels, 'minimum work not charged')
    elif probes:
        ensure(len(probes) == 1 and probes[0]['kind'] == 'fermat', 'wrong Fermat record')
        start, tested = probes[0]['start'], probes[0]['tested']
        ensure(start % 2 == 0 and start*start >= 4*n and (start-2)**2 < 4*n,
               'wrong first ordinary Fermat sum')
        ensure(tested == list(range(start, start+2*len(tested), 2)) and len(tested) <= 16,
               'wrong Fermat candidate order')
        if result['reason'] == 'complete_fallback':
            ensure(len(tested) == 16, 'Fermat miss omitted candidates')
        for c in tested:
            matched_lines.append(any(d+n//d == c for d in factors))
            counts['literal_line_checks'] += 1
        total_lines = len(tested)
        ensure(not work['prepared_panels'] and not work['mask_trials'], 'unexpected Fermat geometry')
    ensure(total_lines == work['line_checks'], 'line work accounting differs')
    if result['reason'] in ('early_width_line', 'early_fermat_line'):
        ensure(matched_lines and matched_lines[-1] and not any(matched_lines[:-1]),
               'early result did not stop at first literal successful line')
    else:
        ensure(not any(matched_lines), 'successful line was not recovered')
    counts['literal_schedule_checks'] += 1


def run():
    counts, digest = Counter(), sha256()
    for n in (1, 2, 7, 31, 101):
        for a in range(-5, 6):
            for b in range(-5, 6):
                if not (a or b):
                    continue
                for left in range(1, 6):
                    for right in (left, left+1, left+4):
                        lower = search.minimum_ceiling(n, a, b, left, right)
                        ensure(exists_below(n, a, b, left, right, lower)
                               and not exists_below(n, a, b, left, right, lower-1),
                               'signed real-minimum oracle differs')
                        counts['signed_minimum_oracles'] += 1
                        digest.update(str((n, a, b, left, right, lower)).encode())
    for n in range(2, 4097):
        expected = list(reversed(list(partition_intervals(n, 'dyadic'))[-2:]))
        ensure(search.terminal_intervals(n) == expected, 'direct terminal intervals differ')
        counts['terminal_partition_oracles'] += 1

    negatives, positives, fallbacks, records = {}, {}, [], []
    inputs = list(range(2, 1025))+[1001,1009,4093,65537,1000003,1009*1013,
                                   101*1009,127*1009,2147483647]
    for n in inputs:
        factors = divisors(n)
        for policy in search.POLICIES:
            result = search.factor(n, policy)
            ensure(search.verify_result(n, result), 'valid result rejected')
            ensure((result['factor'] is None) == (not factors), 'trial factor oracle differs')
            check_schedule(n, result, factors, counts)
            counts['complete_queries'] += 1
            counts['negative_results' if result['factor'] is None else 'positive_results'] += 1
            counts['reason_'+result['reason']] += 1
            if result['fallback'] is not None:
                counts['actual_complete_fallbacks'] += 1
                if result['fallback']['reason'] == 'width_fallback':
                    fallbacks.append((n, result))
                    counts['actual_nested_width_fallbacks'] += 1
            if n == 1000003:
                negatives[policy] = result
            if n == 1009*1013:
                positives[policy] = result
            if n > 1024:
                records.append(dict(n=n, policy=policy, reason=result['reason'], factor=result['factor'],
                                    fallback_reason=result['fallback']['reason'] if result['fallback'] else None,
                                    probes=result['probes'], work=result['work']))
            digest.update(json.dumps([n, policy, result], sort_keys=True, separators=(',', ':')).encode())
    ensure(len(fallbacks) == 2, 'missing real complete width fallback')

    def reject(n, bad, category='rejected_certificate_corruptions'):
        ensure(not search.verify_result(n, bad), 'corrupt certificate accepted')
        counts[category] += 1

    for policy, good in negatives.items():
        for key, value in [('schema_version',True),('schema_version',2),('kind','bad'),('n',1000003.0),
                           ('policy','unknown'),('factor',True),('cofactor',1),('reason','early_width_line'),
                           ('reason',None),('probes',()),('work',None),('fallback',None)]:
            bad=deepcopy(good);bad[key]=value;reject(1000003,bad)
        for key in good:
            bad=deepcopy(good);del bad[key];reject(1000003,bad)
        for key, value in [('n',1000005),('factor',1),('policy','dense'),('panels',[]),('cofactor',False)]:
            bad=deepcopy(good);bad['fallback'][key]=value;reject(1000003,bad)
        bad=deepcopy(good);bad['fallback']['panels'].reverse();reject(1000003,bad)
        for key, value in [('left',True),('right',0),('normal',[0,0]),('normal',[True,0]),
                           ('lower',False),('upper',1.0)]:
            bad=deepcopy(good);bad['fallback']['panels'][1][key]=value;reject(1000003,bad)
        for key,value in [('factor',1),('factor',1009*1013),('factor',True),('factor',1009.0),
                          ('cofactor',1),('cofactor',False),('cofactor',1013.0)]:
            bad=deepcopy(positives[policy]);bad[key]=value
            reject(1009*1013,bad,'rejected_factor_corruptions')
        bad=deepcopy(positives[policy]);bad['factor']=None;bad['cofactor']=None
        bad['reason']='complete_fallback';reject(1009*1013,bad)
    for n, good in fallbacks:
        for key,value in [('roots',[]),('n',n+2),('factor',2),('closure','peel_two')]:
            bad=deepcopy(good);bad['fallback']['fallback'][key]=value
            reject(n,bad,'rejected_nested_fallback_corruptions')
    for bad in (None,{},[],True):
        reject(1000003,bad)
    for bad in (None,True,False,-1,0,1,2.0,'2',[],{}):
        try:search.factor(bad)
        except ValueError:counts['rejected_malformed_inputs'] += 1
        else:raise RuntimeError('invalid N accepted')
        ensure(not search.verify_result(bad, negatives[search.POLICIES[0]]), 'invalid checker N accepted')
    for bad in (None,True,False,1,1.0,'unknown',[],{}):
        try:search.factor(101,bad)
        except ValueError:counts['rejected_malformed_inputs'] += 1
        else:raise RuntimeError('invalid policy accepted')
    for arguments in ((True,1,1,1,2),(10,True,1,1,2),(10,1,1,0,2),
                      (10,1,1,3,2),(10,0,0,1,2),(10,1,1,1.0,2)):
        try:search.minimum_ceiling(*arguments)
        except ValueError:counts['rejected_malformed_inputs'] += 1
        else:raise RuntimeError('invalid minimum arguments accepted')

    # Positive successes must happen before any complete preparation or batch.
    def forbidden(*args,**kwargs):
        raise RuntimeError('generation or fallback called where forbidden')
    saved=search.complete_factor
    try:
        search.complete_factor=forbidden
        for policy in search.POLICIES:
            result=search.factor(1009*1013,policy)
            ensure(result['factor'] is not None and not result['work']['used_fallback'],
                   'early recovery did not bypass complete preparation')
            counts['early_before_complete_checks'] += 1
    finally:search.complete_factor=saved

    # The verifier never calls the early probe or complete result generator.
    disabled=('factor','complete_factor','prepare_panel','line_factor','minimum_ceiling','terminal_intervals')
    saved={name:getattr(search,name) for name in disabled}
    try:
        for name in disabled:setattr(search,name,forbidden)
        for good in list(negatives.values())+list(positives.values()):
            ensure(search.verify_result(good['n'],good), 'generator-independent verification failed')
            counts['generator_independent_checks'] += 1
        for n,good in fallbacks:
            ensure(search.verify_result(n,good), 'independent nested fallback check failed')
            counts['generator_independent_checks'] += 1
    finally:
        for name,method in saved.items():setattr(search,name,method)
    return dict(schema_version=1,status='pass',scope='untimed bounded early-recovery controls',
                counts=dict(sorted(counts.items())),evidence_sha256=digest.hexdigest(),
                selected_records=records)


if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    result=run()
    text=json.dumps(result,sort_keys=True,indent=2)+'\n'
    if args.output:args.output.write_text(text)
    else:print(text,end='')
