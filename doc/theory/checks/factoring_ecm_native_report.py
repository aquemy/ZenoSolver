"""Independently audit and summarize saved native ECM records, without execution.

This supplements the frozen experiment auditor. It imports no experiment code,
loads no native backend, and never runs a timer. Root-array equality is checked
from retained hashes/counts, not from temporary raw arrays. Grouped complete-time
ratios compare sums of per-configuration medians; geometric means are separate.
"""
import argparse
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
from math import exp, isclose, isfinite, isqrt, log
from pathlib import Path
import re
from statistics import median

BASE = Path(__file__).resolve().parent
CELLS = {'A': (11000, 1900000, 1, 2, 0), 'B': (1000000, 1000000000, -6, 6, 1)}
VARIANTS = ('untouched', 'baseline', 'candidate')
PHASES = ('stage2', 'roots_f', 'roots_f_prepare', 'roots_g_init', 'roots_g_emit', 'roots_g_clear')
CALLS = ('stage2', 'roots_f', 'roots_g_init', 'roots_g_emit', 'roots_g_clear')
SOURCES = ('factoring_ecm_native_driver.c', 'factoring_ecm_native_hooks.h',
           'factoring_ecm_native_prepare.py', 'factoring_ecm_native_experiment.py',
           '../factoring-ecm-native-protocol.md')
GEOMEAN_REL_TOL, GEOMEAN_ABS_TOL = 1e-12, 1e-15


def need(ok, message):
    if not ok:
        raise ValueError(message)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False)


def exact(a, b):
    return canonical(a) == canonical(b)


def file_hash(path):
    return sha256(Path(path).read_bytes()).hexdigest()


def hash_value(value):
    return type(value) is str and re.fullmatch('[0-9a-f]{64}', value) is not None


def parse(data):
    def pairs(items):
        value = {}
        for key, item in items:
            need(key not in value, 'duplicate JSON key: '+key)
            value[key] = item
        return value
    def bad_constant(value):
        raise ValueError('nonfinite JSON constant: '+value)
    return json.loads(data, object_pairs_hook=pairs, parse_constant=bad_constant)


def read(path):
    return parse(Path(path).read_bytes())


def journal(path):
    data = Path(path).read_bytes()
    need(not data or data.endswith(b'\n'), 'unfinished journal line')
    need(all(line.strip() for line in data.splitlines()), 'empty journal record')
    return [parse(line) for line in data.splitlines()]


def configurations(composite=False):
    output = []
    for cell, (b1, b2, degree, blocks, ntt) in CELLS.items():
        for representation in ('base2', 'ordinary'):
            for exponent in ((11, 23, 29, 37, 41) if composite else (521, 1279)):
                for sigma in ((6, 17) if composite else (6, 17, 37)):
                    output.append(dict(id=f'{cell}-{representation}-{exponent}-{sigma}',
                        cell=cell, representation=representation, exponent=exponent, sigma=sigma,
                        n=str(2**exponent-1), B1=b1, B2=b2, S=degree, k=blocks, ntt=ntt,
                        repr=-exponent if representation == 'base2' else -1))
    return output


def validate_result(result, config, mode, require_success=False):
    need(type(result) is dict and type(result.get('censored')) is bool, 'malformed result envelope')
    if result['censored']:
        limit = result['limit_seconds']
        need(set(result) == {'censored', 'reason', 'limit_seconds'}
             and type(limit) in (int, float) and isfinite(limit) and 0 < limit <= 1200
             and result['reason'] in ('phase_limit', 'call_limit')
             and (result['reason'] != 'call_limit' or limit == 60), 'malformed censor record')
        return None
    need(result.get('failed') is False and type(result.get('exit_code')) is int
         and result['exit_code'] == 0, 'failed process is incompatible with a completed phase artifact')
    out = result['outcome']
    need(type(out) is dict and out['n'] == config['n'] and type(out['status']) is int
         and type(out['first_status']) is int, 'outcome identity/status changed')
    need(out['ecm_version'] == '7.0.6' and out['gmp_version'] == '6.3.0', 'arithmetic version changed')
    n, factor = int(config['n']), out['factor']
    need(type(out['returned_gcd']) is str and re.fullmatch('-?[0-9]+', out['returned_gcd']),
         'returned gcd is not an integer string')
    if factor is not None:
        need(type(factor) is str and re.fullmatch('[0-9]+', factor)
             and 1 < int(factor) < n and n % int(factor) == 0
             and out['status'] > 0 and factor == out['returned_gcd'], 'invalid returned proper factor')
    if require_success:
        need(out['status'] == 0 and factor is None and out['fallbacks'] == 0,
             'prime full-work sample did not complete normally')
    for key in ('whole_call_ns', 'whole_call_cpu_ns', 'peak_rss_bytes'):
        value = out[key]
        need(value is None if mode == 0 else type(value) is int and value > 0,
             'malformed timing/RSS value: '+key)
    need(type(out['phase_ns']) is dict and set(out['phase_ns']) == set(PHASES), 'phase inventory changed')
    for value in out['phase_ns'].values():
        need(type(value) is int and value >= 0 if mode == 2 else value is None,
             'malformed or unexpected phase timing')
    for key in ('fallbacks', 'fault_triggered'):
        need(type(out[key]) is int and out[key] in (0, 1), 'malformed branch counter')
    need(type(out['override_applied']) is int and out['override_applied'] >= 0, 'invalid override count')
    for key, keys in (('calls', CALLS), ('roots', ('f', 'g')), ('fd_points', ('f', 'g'))):
        need(type(out[key]) is dict and set(out[key]) == set(keys)
             and all(type(v) is int and v >= 0 for v in out[key].values()), 'invalid '+key)
    if mode == 2:
        phase = out['phase_ns']
        need(phase['roots_f_prepare'] <= phase['roots_f'] <= phase['stage2'] <= out['whole_call_ns'],
             'nested phase durations are inconsistent')
        disjoint = phase['roots_f']+sum(phase[k] for k in ('roots_g_init', 'roots_g_emit', 'roots_g_clear'))
        need(disjoint <= phase['stage2'], 'nonoverlapping roots exceed stage two')
    return out


def expected_schedule(config, variant):
    base2, candidate = config['representation'] == 'base2', variant == 'candidate'
    if config['cell'] == 'A':
        f0, f1, g0 = 30, 210 if candidate else 30, 20 if base2 else 10
        g1, degree, d1, d2, i0, f_points, g_points = g0, 360, 3150, 11, -7, 48 if candidate else 8, g0*2
        changed = int(candidate)
    else:
        f0, f1, g0 = 210, 210, 24 if base2 else 12
        g1 = 12 if candidate else g0
        degree, d1, d2, i0, f_points, g_points = 4096, 39270, 13, 13, 168, g1*7
        changed = int(candidate and base2)
    return dict(schedule=dict(f_before=f0, f_after=f1, g_before=g0, g_after=g1),
                parameters=dict(d=degree, d1=d1, d2=d2, i0=i0, S=config['S'], k=config['k'],
                                ntt=config['ntt'], repr=2 if base2 else 3),
                fd_points=dict(f=f_points, g=g_points), roots=dict(f=degree, g=degree*config['k']),
                override_applied=changed)


def check_schedule(config, out, variant):
    if variant == 'untouched':
        need(all(v == 0 for v in out['calls'].values()) and all(v == 0 for v in out['fd_points'].values()),
             'pristine binary unexpectedly reports instrumentation')
        return
    expected = expected_schedule(config, variant)
    need(all(exact(out[key], value) for key, value in expected.items()), 'candidate/baseline schedule changed')


def prime_certificates():
    output = []
    for exponent in (521, 1279):
        need(all(exponent % d for d in range(2, isqrt(exponent)+1)), 'Mersenne exponent is not prime')
        n, value = 2**exponent-1, 4
        for _ in range(exponent-2):
            value = (value*value-2) % n
        need(value == 0, 'Lucas-Lehmer verification failed')
        output.append(dict(exponent=exponent, iterations=exponent-2, residue=value,
                           n_sha256=sha256(str(n).encode()).hexdigest()))
    return output


def verify_controls(control, entries, inputs, composites):
    need(control['schema'] == 'ecm_native_controls_v1' and control['status'] == 'passed',
         'controls did not finish successfully')
    need(exact(control['prime_certificates'], prime_certificates()), 'prime certificates changed')
    expected_journal = [dict(kind=kind, record=record) for kind in ('roots', 'composites', 'faults')
                        for record in control[kind]]
    need(exact(entries, expected_journal), 'controls journal differs from final record')
    need(exact([r['input'] for r in control['roots']], inputs)
         and exact([r['input'] for r in control['composites']], composites), 'control census/order changed')
    for kind in ('roots', 'composites'):
        for record in control[kind]:
            config = record['input']
            need(set(record['variants']) == set(VARIANTS), 'control variant omitted or added')
            outcomes = {variant: validate_result(value, config, 0, kind == 'roots')
                        for variant, value in record['variants'].items()}
            need(all(value is not None and value['status'] >= 0 for value in outcomes.values()),
                 'censored/failed controls cannot support a frozen comparison')
            fields = ('status', 'factor', 'returned_gcd')
            need(exact([outcomes['untouched'][k] for k in fields],
                       [outcomes['baseline'][k] for k in fields]), 'profiled baseline changed outcome')
            if kind == 'roots':
                for variant, out in outcomes.items():
                    check_schedule(config, out, variant)
                traces = record['traces']
                need(set(traces) == {'baseline', 'candidate'} and exact(traces['baseline'], traces['candidate'])
                     and hash_value(traces['baseline']['sha256']), 'root trace hash/equality changed')
                need(exact(traces['baseline']['counts'], dict(F=outcomes['baseline']['roots']['f'],
                                                            G=outcomes['baseline']['roots']['g'])),
                     'retained root-array count changed')
    expected_faults = [(next(row for row in inputs if row['cell'] == cell and row['representation'] == 'base2'
                            and row['exponent'] == 521 and row['sigma'] == 6), fault)
                       for cell in CELLS for fault in (1, 2)]
    need(len(control['faults']) == len(expected_faults), 'fault control census changed')
    for record, (config, fault) in zip(control['faults'], expected_faults):
        need(exact(record['input'], config) and type(record['fault']) is int and record['fault'] == fault,
             'fault-control input changed')
        first = validate_result(record['baseline'], config, 0, True)
        second = validate_result(record['candidate'], config, 0)
        need(first is not None and second is not None and second['fault_triggered'] == 1
             and second['fallbacks'] == 1 and second['override_applied'] == 1
             and second['first_status'] == (2 if fault == 1 else -1), 'injected fallback branch not exercised')
        need(exact([first[k] for k in ('status', 'factor', 'returned_gcd')],
                   [second[k] for k in ('status', 'factor', 'returned_gcd')]), 'complete retry changed baseline outcome')


def summary_equal(actual, expected, path=()):
    """Tolerance applies only to independently recomputed exp/log means."""
    if type(expected) is dict:
        need(type(actual) is dict and set(actual) == set(expected), 'summary key mismatch: '+str(path))
        for key in expected:
            summary_equal(actual[key], expected[key], path+(key,))
    elif type(expected) is list:
        need(type(actual) is list and len(actual) == len(expected), 'summary list mismatch: '+str(path))
        for index, (a, b) in enumerate(zip(actual, expected)):
            summary_equal(a, b, path+(index,))
    elif type(expected) is float and any('geomean' in str(key) for key in path):
        need(type(actual) is float and isfinite(actual) and isclose(actual, expected,
             rel_tol=GEOMEAN_REL_TOL, abs_tol=GEOMEAN_ABS_TOL), 'geometric mean changed: '+str(path))
    else:
        need(exact(actual, expected), 'summary value mismatch: '+str(path))


def stats(values):
    return None if not values else dict(min=min(values), median=median(values), max=max(values))


def root_ns(config, outcome):
    phase = outcome['phase_ns']
    return phase['roots_f'] if config['cell'] == 'A' else sum(
        phase[key] for key in ('roots_g_init', 'roots_g_emit', 'roots_g_clear'))


def audit_profile(profile, entries, inputs):
    need(profile['schema'] == 'ecm_native_profile_v1' and exact(entries, profile['records']),
         'profile schema/journal mismatch')
    cursor, stopped, by_id = 0, set(), {}
    for config in inputs:
        if config['cell'] in stopped:
            continue
        values = []
        for repetition in range(3):
            need(cursor < len(entries), 'unexplained missing profile sample')
            row = entries[cursor]; cursor += 1
            need(exact({k: row[k] for k in ('input_id', 'repetition')},
                       dict(input_id=config['id'], repetition=repetition)), 'profile order changed')
            value = validate_result(row['result'], config, 2, True)
            if value is None:
                stopped.add(config['cell']); break
            check_schedule(config, value, 'baseline')
            values.append(value)
        by_id[config['id']] = values
    need(cursor == len(entries) and exact(profile['stopped_cells'], sorted(stopped)), 'profile censor census changed')
    summary, detail = {}, []
    for cell in CELLS:
        configurations_complete, complete = [], True
        for config in (row for row in inputs if row['cell'] == cell):
            values = by_id.get(config['id'], [])
            ok = len(values) == 3
            complete = complete and ok
            if not ok:
                detail.append(dict(id=config['id'], complete=False, retained_successful_samples=len(values)))
                continue
            whole, changed = median(v['whole_call_ns'] for v in values), median(root_ns(config, v) for v in values)
            configurations_complete.append(dict(id=config['id'], whole_median_ns=whole,
                root_median_ns=changed, root_share=changed/whole, representation=config['representation']))
            detail.append(dict(**config, complete=True, samples=3,
                wall_ns=stats([v['whole_call_ns'] for v in values]),
                cpu_ns=stats([v['whole_call_cpu_ns'] for v in values]),
                phase_ns={phase: stats([v['phase_ns'][phase] for v in values]) for phase in PHASES},
                changed_roots_ns=stats([root_ns(config, v) for v in values]),
                changed_root_share_of_medians=changed/whole,
                stage2_share_of_medians=median(v['phase_ns']['stage2'] for v in values)/whole,
                peak_rss_bytes=stats([v['peak_rss_bytes'] for v in values]),
                fd_points=values[0]['fd_points']))
        eligible = complete and any(row['representation'] == 'base2' and row['root_share'] >= .02
                                    for row in configurations_complete)
        summary[cell] = dict(complete=complete, eligible=eligible, configurations=configurations_complete)
    summary_equal(profile['summary'], summary)
    return summary, detail


def audit_comparison(comparison, entries, inputs, eligible):
    need(comparison['schema'] == 'ecm_native_comparison_v1' and exact(comparison['eligible_cells'], eligible),
         'comparison schema/eligibility changed')
    cursors, stopped, journal_rows = dict(warmups=0, records=0), set(), []
    successful = {}
    def take(kind, config, variant, repetition=None):
        cursor = cursors[kind]
        need(cursor < len(comparison[kind]), 'unexplained missing '+kind+' sample')
        record = comparison[kind][cursor]; cursors[kind] += 1
        identity = dict(input_id=config['id'], variant=variant)
        if repetition is not None:
            identity['repetition'] = repetition
        need(exact({key: record[key] for key in identity}, identity), 'comparison order changed')
        journal_rows.append(dict(kind=kind, record=record))
        out = validate_result(record['result'], config, 0 if kind == 'warmups' else 1, True)
        if out is None:
            stopped.add(config['cell'])
        else:
            check_schedule(config, out, variant)
            if kind == 'records':
                successful.setdefault((config['id'], variant), []).append(out)
        return out
    for index, config in enumerate(inputs):
        if config['cell'] not in eligible or config['cell'] in stopped:
            continue
        for variant in ('untouched', 'candidate'):
            if take('warmups', config, variant) is None:
                break
        if config['cell'] in stopped:
            continue
        for repetition in range(7):
            order = ('untouched', 'candidate') if (index+repetition) % 2 == 0 else ('candidate', 'untouched')
            for variant in order:
                if take('records', config, variant, repetition) is None:
                    break
            if config['cell'] in stopped:
                break
    need(all(cursors[key] == len(comparison[key]) for key in cursors)
         and exact(comparison['stopped_cells'], sorted(stopped))
         and exact(entries, journal_rows), 'comparison journal/censor census changed')
    saved_summary, details = {}, []
    for cell in CELLS:
        configs, complete = [], cell in eligible
        for config in (row for row in inputs if row['cell'] == cell):
            samples = {variant: successful.get((config['id'], variant), [])
                       for variant in ('untouched', 'candidate')}
            ok = all(len(values) == 7 for values in samples.values())
            complete = complete and ok
            if not ok:
                details.append(dict(**config, complete=False,
                                    samples={variant: len(values) for variant, values in samples.items()}))
                continue
            wall = {variant: stats([value['whole_call_ns'] for value in values]) for variant, values in samples.items()}
            cpu = {variant: stats([value['whole_call_cpu_ns'] for value in values]) for variant, values in samples.items()}
            speedup, cpu_speedup = wall['untouched']['median']/wall['candidate']['median'], cpu['untouched']['median']/cpu['candidate']['median']
            configs.append(dict(id=config['id'], exponent=config['exponent'], representation=config['representation'],
                median_ns={variant: value['median'] for variant, value in wall.items()}, speedup=speedup,
                cpu_speedup=cpu_speedup,
                range_ns={variant: [value['min'], value['max']] for variant, value in wall.items()}))
            details.append(dict(**config, complete=True, samples=7, wall_ns=wall, cpu_ns=cpu,
                wall_speedup=speedup, cpu_speedup=cpu_speedup,
                peak_rss_bytes={variant: stats([value['peak_rss_bytes'] for value in values]) for variant, values in samples.items()},
                recorded_fd_points={variant: samples[variant][0]['fd_points'] for variant in samples},
                schedule={variant: samples[variant][0]['schedule'] for variant in samples},
                fallbacks={variant: sum(value['fallbacks'] for value in values) for variant, values in samples.items()}))
        base2 = [config for config in configs if config['representation'] == 'base2']
        means = {str(exponent): exp(sum(log(config['speedup']) for config in base2 if config['exponent'] == exponent)/3)
                 for exponent in (521, 1279)} if len(base2) == 6 else {}
        wins = sum(config['speedup'] > 1 for config in base2)
        saved_summary[cell] = dict(eligible=cell in eligible, complete=complete, configurations=configs,
            base2_geomean_speedup_by_exponent=means, base2_wins=wins,
            survives=complete and wins >= 5 and all(value >= 1.02 for value in means.values()))
    summary_equal(comparison['summary'], saved_summary)
    # Decisions above used unrounded recomputation. Preserve the independently
    # checked historical exp/log values so a Linux report has no libm last-bit drift.
    for cell in saved_summary:
        saved_summary[cell]['base2_geomean_speedup_by_exponent'] = comparison['summary'][cell]['base2_geomean_speedup_by_exponent']
    return saved_summary, details


def grouped_comparisons(details):
    output = []
    for keys in ((), ('cell',), ('cell', 'representation'), ('cell', 'representation', 'exponent')):
        identities = sorted({tuple(row[key] for key in keys) for row in details})
        for values in identities:
            selection = dict(zip(keys, values))
            rows = [row for row in details if all(row[key] == value for key, value in selection.items())]
            complete = all(row['complete'] for row in rows)
            result = dict(selection=selection, configurations=len(rows), complete=complete)
            for measure in ('wall', 'cpu'):
                if not complete:
                    result[measure] = None
                    continue
                sums = {variant: sum(row[measure+'_ns'][variant]['median'] for row in rows)
                        for variant in ('untouched', 'candidate')}
                ratios = [row[measure+'_speedup'] for row in rows]
                result[measure] = dict(sum_of_configuration_medians_ns=sums,
                    ratio_of_sums=sums['untouched']/sums['candidate'],
                    geometric_mean_of_configuration_ratios=round(exp(sum(map(log, ratios))/len(ratios)), 12),
                    configuration_wins=sum(value > 1 for value in ratios),
                    configuration_losses=sum(value < 1 for value in ratios),
                    configuration_ties=sum(value == 1 for value in ratios))
            output.append(result)
    return output


def composite_branches(control):
    output = []
    for cell in CELLS:
        for representation in ('base2', 'ordinary'):
            records = [row for row in control['composites'] if row['input']['cell'] == cell
                       and row['input']['representation'] == representation]
            for variant in VARIANTS:
                counts = Counter(configurations=len(records))
                for record in records:
                    out = record['variants'][variant]['outcome']
                    counts['proper_factors'] += out['factor'] is not None
                    counts['whole_modulus_returns'] += int(out['returned_gcd']) == int(record['input']['n'])
                    counts['normal_no_factor_returns'] += out['status'] == 0 and out['factor'] is None
                    counts['negative_status_returns'] += out['status'] < 0
                    counts['fallbacks'] += out['fallbacks']
                    counts['fault_injections'] += out['fault_triggered']
                    counts['override_calls'] += out['override_applied']
                    if variant != 'untouched':
                        counts['reached_stage2'] += out['calls']['stage2'] > 0
                        counts['reached_baby_generation'] += out['calls']['roots_f'] > 0
                        counts['reached_giant_initialization'] += out['calls']['roots_g_init'] > 0
                        counts['changed_path_configurations'] += out['override_applied'] > 0
                output.append(dict(cell=cell, representation=representation, variant=variant,
                    counts=dict(sorted(counts.items())), path_observation_available=variant != 'untouched'))
    return output


def corruption_checks(control, profile, comparison, entries, inputs, composites, eligible):
    """Mutate in-memory evidence only; no processes or saved-file changes."""
    rejected = []
    def rejects(name, callback):
        try:
            callback()
        except (ArithmeticError, KeyError, TypeError, ValueError):
            rejected.append(name)
        else:
            raise ValueError('corrupted evidence escaped audit: '+name)
    changed = deepcopy(entries['controls'])
    changed[0]['record']['traces']['baseline']['sha256'] = '0'*64
    rejects('changed_control_journal_row', lambda: verify_controls(control, changed, inputs, composites))
    missing = entries['profile'][:-1]
    rejects('missing_profile_journal_row', lambda: audit_profile(profile, missing, inputs))
    reordered = list(entries['profile'])
    if len(reordered) >= 2:
        reordered[0], reordered[1] = reordered[1], reordered[0]
        rejects('reordered_profile_journal_rows', lambda: audit_profile(profile, reordered, inputs))
    altered = deepcopy(profile)
    full = next((config['id'] for config in inputs if sum(
        row['input_id'] == config['id'] and not row['result']['censored']
        for row in altered['records']) == 3), None)
    if full is not None:
        for row in altered['records']:
            if row['input_id'] == full:
                row['result']['outcome']['whole_call_ns'] += 7
        rejects('changed_valid_timing_and_matching_journal',
                lambda: audit_profile(altered, altered['records'], inputs))
    altered_gate = deepcopy(comparison)
    altered_gate['summary']['A']['survives'] = not altered_gate['summary']['A']['survives']
    rejects('changed_fixed_gate', lambda: audit_comparison(altered_gate, entries['comparison'], inputs, eligible))
    absent = deepcopy(control)
    target = next(row for row in absent['roots']
                  if row['variants']['candidate']['outcome']['override_applied'] == 1)
    target['variants']['candidate']['outcome']['override_applied'] = 0
    matching = [dict(kind=kind, record=row) for kind in ('roots', 'composites', 'faults') for row in absent[kind]]
    rejects('absent_candidate_override_with_matching_journal',
            lambda: verify_controls(absent, matching, inputs, composites))
    rejects('nonfinite_json_time', lambda: parse('{"whole_call_ns": NaN}'))
    return dict(rejected=len(rejected), cases=rejected)


def run(control_path, profile_path, comparison_path, freeze_path):
    paths = dict(controls=Path(control_path), profile=Path(profile_path),
                 comparison=Path(comparison_path), freeze=Path(freeze_path))
    docs = {name: read(path) for name, path in paths.items()}
    frozen, control, profile, comparison = (docs[key] for key in ('freeze', 'controls', 'profile', 'comparison'))
    inputs, composites = configurations(), configurations(True)
    need(frozen['schema'] == 'ecm_native_freeze_v1' and frozen['before_timing'] is True
         and exact(frozen['inputs'], inputs) and exact(frozen['composite_inputs'], composites), 'freeze/input schema changed')
    need(exact({key: frozen[key] for key in ('profile_repetitions', 'comparison_repetitions',
               'call_limit_seconds', 'phase_limit_seconds')},
               dict(profile_repetitions=3, comparison_repetitions=7, call_limit_seconds=60, phase_limit_seconds=1200)),
         'frozen budgets changed')
    need(exact(frozen['source_sha256'], {name: file_hash(BASE/name) for name in SOURCES}), 'frozen helper/protocol source changed')
    need(frozen['controls_sha256'] == file_hash(control_path)
         and profile['freeze_sha256'] == file_hash(freeze_path)
         and comparison['freeze_sha256'] == file_hash(freeze_path)
         and comparison['profile_sha256'] == file_hash(profile_path), 'artifact chain changed')
    build = frozen['build']
    need(build['source_commit'] == '8ea5e214fdf2f0ddf9415141b8dc039ed6f5874e'
         and build['source_archive_sha256'] == '32339eaedca0664e20049894821d030d04d3265703d262ab38dfe6e0e6af1494',
         'upstream pin changed')
    need(sha256((json.dumps(build, indent=2, sort_keys=True)+'\n').encode()).hexdigest()
         == frozen['build_manifest_sha256'], 'embedded build manifest differs from recorded hash')
    journals = {name: Path(str(paths[name])+'.jsonl') for name in ('controls', 'profile', 'comparison')}
    entries = {name: journal(path) for name, path in journals.items()}
    need(control['journal_sha256'] == file_hash(journals['controls']), 'control journal digest changed')
    verify_controls(control, entries['controls'], inputs, composites)
    profile_summary, profile_details = audit_profile(profile, entries['profile'], inputs)
    eligible = [cell for cell in CELLS if profile_summary[cell]['eligible']]
    comparison_summary, comparison_details = audit_comparison(comparison, entries['comparison'], inputs, eligible)
    artifacts = {path.name: file_hash(path) for path in [*paths.values(), *journals.values()]}
    checks = corruption_checks(control, profile, comparison, entries, inputs, composites, eligible)
    return dict(schema='ecm_native_report_v1', status='passed',
        scope='saved-record journal/provenance audit and independent arithmetic only; no native setup or timing',
        artifacts_sha256=artifacts, source_sha256=frozen['source_sha256'],
        recorded_platform=frozen['platform'], recorded_python=frozen['python'], corruption_checks=checks,
        build_manifest_sha256=frozen['build_manifest_sha256'], binary_sha256=build['binary_sha256'],
        census=dict(root_control_configurations=len(control['roots']), composite_configurations=len(control['composites']),
                    synthetic_fault_records=len(control['faults']), profile_records=len(profile['records']),
                    warmups=len(comparison['warmups']), paired_records=len(comparison['records']),
                    profile_censored=sum(row['result']['censored'] for row in profile['records']),
                    comparison_censored=sum(row['result']['censored'] for row in comparison['warmups']+comparison['records'])),
        profile_eligibility=profile_summary,
        fixed_base2_gate={cell: {key: value for key, value in summary.items() if key != 'configurations'}
                          for cell, summary in comparison_summary.items()},
        profile_configurations=profile_details, comparison_configurations=comparison_details,
        grouped_comparison=grouped_comparisons(comparison_details),
        finite_difference_storage=[dict(cell=cell, representation=representation,
            baseline=expected_schedule(next(row for row in inputs if row['cell'] == cell
                     and row['representation'] == representation), 'baseline')['fd_points'],
            candidate=expected_schedule(next(row for row in inputs if row['cell'] == cell
                     and row['representation'] == representation), 'candidate')['fd_points'])
            for cell in CELLS for representation in ('base2', 'ordinary')],
        composite_branches=composite_branches(control),
        synthetic_branches=[dict(cell=row['input']['cell'], fault=row['fault'],
             first_status=row['candidate']['outcome']['first_status'],
             overrides=row['candidate']['outcome']['override_applied'],
             fallbacks=row['candidate']['outcome']['fallbacks'],
             matches_untouched_outcome=True) for row in control['faults']],
        units=dict(timings='nanoseconds', peak_rss='bytes',
            rss_conversion='Darwin ru_maxrss is bytes; non-Darwin driver multiplies ru_maxrss by 1024',
            fd_points='elliptic-curve point counts from exact progression dimensions, not byte counts'),
        arithmetic=dict(sum_ratio='sum of per-configuration untouched medians divided by sum of candidate medians',
            geometric_ratio='exp(mean(log(untouched median / candidate median)))',
            root_share='median changed-generator wall time divided by median whole-call wall time',
            geomean_comparison_relative_tolerance=GEOMEAN_REL_TOL,
            geomean_comparison_absolute_tolerance=GEOMEAN_ABS_TOL,
            grouped_geomean_presentation_decimal_places=12,
            gate_geomeans='historical full-precision values retained after independent tolerance check; decisions recomputed before presentation rounding'),
        limitations=['Prime full-work inputs measure completed component cost, not factor-discovery effectiveness.',
            'Profiled baseline phase clocks are separate from the pristine-baseline complete-time comparison.',
            'roots_f_prepare is nested inside roots_f and is never added to it.',
            'Peak RSS is the whole process high-water mark, including loader/runtime/input overhead, not ECM-only memory.',
            'Pristine binaries report zero instrumentation counters; those zeros do not imply skipped arithmetic.',
            'Raw temporary root arrays and original runtime libraries are not reopened by this report.',
            'Censored or incomplete configurations are not assigned zero time or ranked.',
            'Actual planning rediscovery cost was not measured by this script; no break-even count is inferred.'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('controls', 'profile', 'comparison'):
        parser.add_argument('--'+name, type=Path, default=BASE/f'factoring_ecm_native_{name}_results.json')
    parser.add_argument('--freeze', type=Path, default=BASE/'factoring_ecm_native_freeze.json')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    need(args.output is None or not args.output.exists(), 'refusing to overwrite reporting artifact')
    result = run(args.controls, args.profile, args.comparison, args.freeze)
    text = json.dumps(result, sort_keys=True, indent=2, allow_nan=False)+'\n'
    if args.output:
        with args.output.open('x') as stream:
            stream.write(text)
    else:
        print(text, end='')


if __name__ == '__main__':
    main()
