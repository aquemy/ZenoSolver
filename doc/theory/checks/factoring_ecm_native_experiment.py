"""Prospective native ECM controls, frozen gates, and saved-record audit.

Only profile/compare invoke driver timers. Audit never loads a native library,
retimes a claim, or requires the original host paths. Every run writes exclusively.
"""
import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
from math import exp, isfinite, isqrt, log
from pathlib import Path
import platform
from statistics import median
import subprocess
import sys
import time

BASE = Path(__file__).resolve().parent
PROTOCOL = '../factoring-ecm-native-protocol.md'
HELPERS = ('factoring_ecm_native_driver.c', 'factoring_ecm_native_hooks.h',
           'factoring_ecm_native_prepare.py', 'factoring_ecm_native_experiment.py')
CELLS = {'A': (11000, 1900000, 1, 2, 0),
         'B': (1000000, 1000000000, -6, 6, 1)}
VARIANTS = ('untouched', 'baseline', 'candidate')
CALL_LIMIT = 60
PHASE_LIMIT = 1200


def require(ok, message='invalid experiment record'):
    if not ok:
        raise ValueError(message)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False)


def digest(path):
    return sha256(Path(path).read_bytes()).hexdigest()


def unique(pairs):
    value = {}
    for key, item in pairs:
        require(key not in value, 'duplicate JSON key')
        value[key] = item
    return value


def read(path):
    return json.loads(Path(path).read_text(), object_pairs_hook=unique)


def write(path, value):
    with Path(path).open('x') as out:
        out.write(json.dumps(value, sort_keys=True, indent=2, allow_nan=False)+'\n')


def source_hashes():
    return {name: digest(BASE/name) for name in (*HELPERS, PROTOCOL)}


def inputs(composite=False):
    rows = []
    for cell, params in CELLS.items():
        for representation in ('base2', 'ordinary'):
            for exponent in ((11, 23, 29, 37, 41) if composite else (521, 1279)):
                for sigma in ((6, 17) if composite else (6, 17, 37)):
                    rows.append(dict(id=f'{cell}-{representation}-{exponent}-{sigma}',
                                     cell=cell, representation=representation,
                                     exponent=exponent, sigma=sigma,
                                     n=str((1 << exponent)-1), B1=params[0], B2=params[1],
                                     S=params[2], k=params[3], ntt=params[4],
                                     repr=-exponent if representation == 'base2' else -1))
    return rows


def prime_certificates():
    result = []
    for e in (521, 1279):
        require(all(e % d for d in range(2, isqrt(e)+1)))
        n, value = (1 << e)-1, 4
        for _ in range(e-2):
            value = (value*value-2) % n
        require(value == 0, 'Lucas-Lehmer certificate failed')
        result.append(dict(exponent=e, iterations=e-2, residue=value,
                           n_sha256=sha256(str(n).encode()).hexdigest()))
    return result


def validate_outcome(row, value, mode):
    n = int(row['n'])
    require(value['n'] == row['n'] and type(value['status']) is int)
    f = value['factor']
    require(f is None or type(f) is str and 1 < int(f) < n and n % int(f) == 0,
            'invalid proper factor')
    require(f is None or value['status'] > 0, 'factor/status mismatch')
    for key in ('whole_call_ns', 'whole_call_cpu_ns', 'peak_rss_bytes'):
        x = value[key]
        require(x is None if mode == 0 else type(x) is int and x > 0, key)
    for x in value['phase_ns'].values():
        require(type(x) is int and x >= 0 if mode == 2 else x is None)
    require(value['fallbacks'] in (0, 1) and value['fault_triggered'] in (0, 1))
    return True


def invoke(build_root, row, variant, mode=0, trace=None, fault=0, timeout_limit=CALL_LIMIT):
    require(variant in VARIANTS)
    binary = 'untouched' if variant == 'untouched' else 'research'
    command = [str(build_root/('factoring_ecm_native_'+binary)), row['n'],
               str(row['B1']), str(row['B2']), str(row['sigma']), str(row['S']),
               str(row['k']), str(row['ntt']), str(row['repr']),
               str(int(variant == 'candidate')), str(mode), str(trace or '-'), str(fault)]
    try:
        done = subprocess.run(command, capture_output=True, text=True, timeout=timeout_limit)
    except subprocess.TimeoutExpired:
        return dict(censored=True, reason='call_limit' if timeout_limit >= CALL_LIMIT else 'phase_limit',
                    limit_seconds=timeout_limit)
    except OSError as error:
        return dict(censored=False, failed=True, exit_code=None, error=str(error), stdout='', stderr='')
    lines = done.stdout.strip().splitlines()
    try:
        require(lines, 'driver returned no JSON record')
        # Upstream may write diagnostic lines before the final JSON on a failure.
        value = json.loads(lines[-1], object_pairs_hook=unique)
        validate_outcome(row, value, mode)
        require(done.returncode == 0, 'driver exited unsuccessfully')
    except (ValueError, TypeError, KeyError, IndexError, OverflowError) as error:
        return dict(censored=False, failed=True, exit_code=done.returncode,
                    error=str(error), stdout=done.stdout, stderr=done.stderr)
    return dict(censored=False, failed=False, exit_code=done.returncode, outcome=value,
                stdout_prefix='\n'.join(lines[:-1]), stderr=done.stderr)


def validate_schedule(row, out, variant):
    """Ensure a matched-root result actually ran the prescribed schedule."""
    if variant == 'untouched':
        return
    base2, candidate = row['representation'] == 'base2', variant == 'candidate'
    if row['cell'] == 'A':
        degree, d1, d2, i0 = 360, 3150, 11, -7
        f_before, f_after, g_before = 30, 210 if candidate else 30, 20 if base2 else 10
        g_after, f_points = g_before, 48 if candidate else 8
        g_points, changed = g_after*2, int(candidate)
    else:
        degree, d1, d2, i0 = 4096, 39270, 13, 13
        f_before, f_after, g_before = 210, 210, 24 if base2 else 12
        g_after, f_points = 12 if candidate else g_before, 168
        g_points, changed = g_after*7, int(candidate and base2)
    require(out['parameters'] == dict(d=degree, d1=d1, d2=d2, i0=i0, S=row['S'],
                                     k=row['k'], ntt=row['ntt'], repr=2 if base2 else 3))
    require(out['schedule'] == dict(f_before=f_before, f_after=f_after,
                                   g_before=g_before, g_after=g_after))
    require(out['fd_points'] == dict(f=f_points, g=g_points))
    require(out['override_applied'] == changed and out['fallbacks'] == 0)
    require(out['roots'] == dict(f=degree, g=degree*row['k']))


def trace_record(path, row):
    counts = {'F': 0, 'G': 0}
    parameters = []
    n = int(row['n'])
    for line in path.read_text().splitlines():
        parts = line.split()
        if parts[0] == 'PARAM':
            parameters.append(parts[1:])
        else:
            kind, attempt, index, value = parts
            require(kind in counts and int(attempt) == 1 and int(index) == counts[kind])
            require(0 <= int(value) < n, 'noncanonical root')
            counts[kind] += 1
    return dict(sha256=digest(path), counts=counts, parameters=parameters)


def controls(build_root, output, trace_dir):
    require(not output.exists() and not trace_dir.exists(), 'control output exists')
    trace_dir.mkdir(parents=True)
    result = dict(schema='ecm_native_controls_v1', status='running',
                  prime_certificates=prime_certificates(), roots=[], composites=[], faults=[])
    journal = Path(str(output)+'.jsonl')
    with journal.open('x') as log_file:
        def retain(kind, record):
            result[kind].append(record)
            log_file.write(canonical(dict(kind=kind, record=record))+'\n'); log_file.flush()
        for row in inputs():
            record = dict(input=row, variants={}, traces={})
            for variant in VARIANTS:
                path = trace_dir/(row['id']+'-'+variant+'.txt') if variant != 'untouched' else None
                value = invoke(build_root, row, variant, trace=path)
                record['variants'][variant] = value
                if not value['censored'] and not value.get('failed') and path is not None:
                    try:
                        record['traces'][variant] = trace_record(path, row)
                    except (ValueError, KeyError, IndexError, OSError) as error:
                        record['traces'][variant] = dict(error=str(error))
            retain('roots', record)
            require(all(not x['censored'] and not x.get('failed')
                        for x in record['variants'].values()), 'control failed; journal retained')
            outcomes = [record['variants'][v]['outcome'] for v in VARIANTS]
            require(all(x['status'] == 0 and x['factor'] is None and x['fallbacks'] == 0
                        for x in outcomes), 'prime control did not complete normally')
            require(record['traces']['baseline'] == record['traces']['candidate'], 'root arrays differ')
            expected = dict(F=outcomes[1]['parameters']['d'],
                            G=outcomes[1]['parameters']['d']*row['k'])
            require(record['traces']['baseline']['counts'] == expected, 'incomplete root trace')
            require((trace_dir/(row['id']+'-baseline.txt')).read_bytes() ==
                    (trace_dir/(row['id']+'-candidate.txt')).read_bytes(), 'literal root mismatch')
            print('root control '+row['id'], flush=True)
        for row in inputs(composite=True):
            record = dict(input=row, variants={v: invoke(build_root, row, v) for v in VARIANTS})
            retain('composites', record)
            require(all(not x['censored'] and not x.get('failed')
                        for x in record['variants'].values()), 'composite failed; journal retained')
            for value in record['variants'].values():
                require(value['outcome']['status'] >= 0, 'composite ECM error')
            baseline = record['variants']['baseline']['outcome']
            pristine = record['variants']['untouched']['outcome']
            require(all(baseline[k] == pristine[k] for k in ('status', 'factor', 'returned_gcd')),
                    'instrumented incumbent changed composite outcome')
        for cell in CELLS:
            row = next(r for r in inputs() if r['cell'] == cell and
                       r['representation'] == 'base2' and r['exponent'] == 521 and r['sigma'] == 6)
            baseline = invoke(build_root, row, 'untouched')
            for fault in (1, 2):
                value = invoke(build_root, row, 'candidate', fault=fault)
                record = dict(input=row, fault=fault, baseline=baseline, candidate=value)
                retain('faults', record)
                require(not baseline['censored'] and not value['censored']
                        and not baseline.get('failed') and not value.get('failed'))
                out, ref = value['outcome'], baseline['outcome']
                require(out['fault_triggered'] == 1 and out['fallbacks'] == 1)
                require((out['status'], out['factor'], out['returned_gcd']) ==
                        (ref['status'], ref['factor'], ref['returned_gcd']), 'retry mismatch')
    result['status'] = 'passed'
    result['journal_sha256'] = digest(journal)
    write(output, result)
    return result


def freeze(build_root, control_path, output):
    control = read(control_path)
    require(control['status'] == 'passed')
    build_path = build_root/'build-manifest.json'
    build = read(build_path)
    require(build['helper_sha256'] == {name: digest(BASE/name) for name in HELPERS[:3]})
    for name, expected in build['binary_sha256'].items():
        require(digest(build_root/name) == expected, 'build binary changed')
    value = dict(schema='ecm_native_freeze_v1', created_utc=datetime.now(timezone.utc).isoformat(),
                 before_timing=True, source_sha256=source_hashes(), build=build,
                 build_manifest_sha256=digest(build_path), controls_sha256=digest(control_path),
                 inputs=inputs(), composite_inputs=inputs(True),
                 python=sys.version, platform=platform.platform(),
                 profile_repetitions=3, comparison_repetitions=7,
                 call_limit_seconds=CALL_LIMIT, phase_limit_seconds=PHASE_LIMIT)
    write(output, value)
    return value


def check_freeze(path, build_root=None):
    value = read(path)
    require(value['schema'] == 'ecm_native_freeze_v1' and value['before_timing'] is True)
    require(value['source_sha256'] == source_hashes(), 'frozen source changed')
    require(value['inputs'] == inputs() and value['composite_inputs'] == inputs(True))
    if build_root is not None:
        require(digest(build_root/'build-manifest.json') == value['build_manifest_sha256'])
        for name, expected in value['build']['binary_sha256'].items():
            require(digest(build_root/name) == expected, 'binary changed')
        prefixes = [arg.split('=', 1)[1] for command in value['build']['commands']
                    for arg in command['command'] if arg.startswith('--with-gmp=')]
        require(len(prefixes) == 1, 'ambiguous GMP build path')
        prefix = Path(prefixes[0])
        require(digest(prefix/'include/gmp.h') == value['build']['gmp_header_sha256'])
        for name, expected in value['build']['gmp_library_sha256'].items():
            require(digest(prefix/'lib'/name) == expected, 'GMP runtime changed')
    return value


def root_time(row, out):
    phase = out['phase_ns']
    return phase['roots_f'] if row['cell'] == 'A' else sum(
        phase[k] for k in ('roots_g_init', 'roots_g_emit', 'roots_g_clear'))


def profile_summary(records):
    cells = {}
    for cell in CELLS:
        configs, complete = [], True
        for row in (r for r in inputs() if r['cell'] == cell):
            samples = [r for r in records if r['input_id'] == row['id']]
            ok = len(samples) == 3 and all(not r['result']['censored'] and not r['result'].get('failed') and
                  r['result']['outcome']['status'] == 0 for r in samples)
            complete &= ok
            if ok:
                outcomes = [r['result']['outcome'] for r in samples]
                whole = median(o['whole_call_ns'] for o in outcomes)
                root = median(root_time(row, o) for o in outcomes)
                configs.append(dict(id=row['id'], whole_median_ns=whole,
                                    root_median_ns=root, root_share=root/whole,
                                    representation=row['representation']))
        eligible = complete and any(c['representation'] == 'base2' and c['root_share'] >= .02 for c in configs)
        cells[cell] = dict(complete=complete, eligible=eligible, configurations=configs)
    return cells


def profile(build_root, freeze_path, output):
    check_freeze(freeze_path, build_root)
    result = dict(schema='ecm_native_profile_v1', freeze_sha256=digest(freeze_path), records=[])
    started, stopped = time.monotonic(), set()
    with Path(str(output)+'.jsonl').open('x') as journal:
        for row in inputs():
            if row['cell'] in stopped:
                continue
            for rep in range(3):
                if time.monotonic()-started >= PHASE_LIMIT:
                    value = dict(censored=True, reason='phase_limit', limit_seconds=PHASE_LIMIT)
                else:
                    value = invoke(build_root, row, 'baseline', mode=2,
                                   timeout_limit=min(CALL_LIMIT, PHASE_LIMIT-(time.monotonic()-started)))
                record = dict(input_id=row['id'], repetition=rep, result=value)
                result['records'].append(record)
                journal.write(canonical(record)+'\n'); journal.flush()
                if value['censored']:
                    stopped.add(row['cell']); break
                require(not value.get('failed') and value['outcome']['status'] == 0,
                        'profile call failed; journal retained')
            print('profile '+row['id'], flush=True)
    result['summary'] = profile_summary(result['records'])
    result['stopped_cells'] = sorted(stopped)
    write(output, result)
    return result


def comparison_summary(records, eligible):
    summaries = {}
    for cell in CELLS:
        configs, complete = [], cell in eligible
        for row in (r for r in inputs() if r['cell'] == cell):
            samples = {v: [r['result']['outcome'] for r in records if r['input_id'] == row['id']
                           and r['variant'] == v and not r['result']['censored'] and not r['result'].get('failed')]
                       for v in ('untouched', 'candidate')}
            ok = all(len(s) == 7 and all(o['status'] == 0 for o in s) for s in samples.values())
            complete &= ok
            if ok:
                medians = {v: median(o['whole_call_ns'] for o in s) for v, s in samples.items()}
                cpu = {v: median(o['whole_call_cpu_ns'] for o in s) for v, s in samples.items()}
                configs.append(dict(id=row['id'], exponent=row['exponent'], representation=row['representation'],
                                    median_ns=medians, speedup=medians['untouched']/medians['candidate'],
                                    cpu_speedup=cpu['untouched']/cpu['candidate'],
                                    range_ns={v: [min(o['whole_call_ns'] for o in s), max(o['whole_call_ns'] for o in s)]
                                              for v, s in samples.items()}))
        base2 = [c for c in configs if c['representation'] == 'base2']
        per_size = {str(e): exp(sum(log(c['speedup']) for c in base2 if c['exponent'] == e)/3)
                    for e in (521, 1279)} if len(base2) == 6 else {}
        wins = sum(c['speedup'] > 1 for c in base2)
        summaries[cell] = dict(eligible=cell in eligible, complete=complete, configurations=configs,
                               base2_geomean_speedup_by_exponent=per_size, base2_wins=wins,
                               survives=complete and wins >= 5 and all(v >= 1.02 for v in per_size.values()))
    return summaries


def compare(build_root, freeze_path, profile_path, output):
    check_freeze(freeze_path, build_root)
    prof = read(profile_path)
    require(prof['freeze_sha256'] == digest(freeze_path))
    require(prof['summary'] == profile_summary(prof['records']))
    eligible = [c for c in CELLS if prof['summary'][c]['eligible']]
    result = dict(schema='ecm_native_comparison_v1', freeze_sha256=digest(freeze_path),
                  profile_sha256=digest(profile_path), eligible_cells=eligible, warmups=[], records=[])
    started, stopped = time.monotonic(), set()
    with Path(str(output)+'.jsonl').open('x') as journal:
        def retain(kind, record):
            result[kind].append(record)
            journal.write(canonical(dict(kind=kind, record=record))+'\n'); journal.flush()
        for index, row in enumerate(inputs()):
            if row['cell'] not in eligible or row['cell'] in stopped:
                continue
            for variant in ('untouched', 'candidate'):
                if time.monotonic()-started >= PHASE_LIMIT:
                    value = dict(censored=True, reason='phase_limit', limit_seconds=PHASE_LIMIT)
                else:
                    value = invoke(build_root, row, variant,
                                   timeout_limit=min(CALL_LIMIT, PHASE_LIMIT-(time.monotonic()-started)))
                retain('warmups', dict(input_id=row['id'], variant=variant, result=value))
                if value['censored']:
                    stopped.add(row['cell']); break
                require(not value.get('failed') and value['outcome']['status'] == 0, 'warmup failed; journal retained')
            if row['cell'] in stopped:
                continue
            for rep in range(7):
                order = ('untouched', 'candidate') if (index+rep) % 2 == 0 else ('candidate', 'untouched')
                for variant in order:
                    if time.monotonic()-started >= PHASE_LIMIT:
                        value = dict(censored=True, reason='phase_limit', limit_seconds=PHASE_LIMIT)
                    else:
                        value = invoke(build_root, row, variant, mode=1,
                                       timeout_limit=min(CALL_LIMIT, PHASE_LIMIT-(time.monotonic()-started)))
                    retain('records', dict(input_id=row['id'], repetition=rep, variant=variant, result=value))
                    if value['censored']:
                        stopped.add(row['cell']); break
                    require(not value.get('failed') and value['outcome']['status'] == 0, 'comparison failed; journal retained')
                if row['cell'] in stopped:
                    break
            print('paired comparison '+row['id'], flush=True)
    result['summary'] = comparison_summary(result['records'], eligible)
    result['stopped_cells'] = sorted(stopped)
    write(output, result)
    return result


def audit(freeze_path, control_path, profile_path=None, comparison_path=None):
    frozen = check_freeze(freeze_path)
    require(digest(control_path) == frozen['controls_sha256'])
    control = read(control_path)
    require(control['status'] == 'passed' and control['prime_certificates'] == prime_certificates())
    require([r['input'] for r in control['roots']] == inputs())
    require([r['input'] for r in control['composites']] == inputs(True))
    for kind in ('roots', 'composites'):
        for record in control[kind]:
            require(set(record['variants']) == set(VARIANTS))
            for value in record['variants'].values():
                require(not value['censored']); validate_outcome(record['input'], value['outcome'], 0)
                require(value['exit_code'] == 0 and value['outcome']['status'] >= 0)
            baseline = record['variants']['baseline']['outcome']
            pristine = record['variants']['untouched']['outcome']
            require(all(baseline[k] == pristine[k] for k in ('status', 'factor', 'returned_gcd')))
            if kind == 'roots':
                require(record['traces']['baseline'] == record['traces']['candidate'])
                for variant, value in record['variants'].items():
                    validate_schedule(record['input'], value['outcome'], variant)
                outcomes = [v['outcome'] for v in record['variants'].values()]
                require(all(o['status'] == 0 and o['factor'] is None and o['fallbacks'] == 0 for o in outcomes))
                p = record['variants']['baseline']['outcome']['parameters']
                require(record['traces']['baseline']['counts'] == dict(F=p['d'], G=p['d']*record['input']['k']))
    expected_faults = [(row, fault) for cell in CELLS
                       for row in inputs() if row['cell'] == cell and row['representation'] == 'base2'
                       and row['exponent'] == 521 and row['sigma'] == 6 for fault in (1, 2)]
    require(len(control['faults']) == len(expected_faults))
    for record, (row, fault) in zip(control['faults'], expected_faults):
        require(record['input'] == row and type(record['fault']) is int and record['fault'] == fault)
        for variant in ('candidate', 'baseline'):
            value = record[variant]
            require(value['censored'] is False and value.get('failed') is False and value['exit_code'] == 0)
            validate_outcome(row, value['outcome'], 0)
        out, ref = record['candidate']['outcome'], record['baseline']['outcome']
        require(out['fault_triggered'] == 1 and out['fallbacks'] == 1)
        require((out['status'], out['factor'], out['returned_gcd']) ==
                (ref['status'], ref['factor'], ref['returned_gcd']))
    result = dict(status='passed', root_configurations=len(control['roots']),
                  composite_configurations=len(control['composites']), fault_controls=4)
    def sample(record, row, mode):
        value = record['result']
        require(type(value['censored']) is bool)
        if value['censored']:
            require(set(value) == {'censored', 'reason', 'limit_seconds'})
            limit = value['limit_seconds']
            require(type(limit) in (int, float) and isfinite(limit) and 0 < limit <= PHASE_LIMIT)
            require(value['reason'] in ('call_limit', 'phase_limit'))
            require(value['reason'] != 'call_limit' or limit == CALL_LIMIT)
        else:
            require(value.get('failed') is False and value['exit_code'] == 0)
            validate_outcome(row, value['outcome'], mode)
            require(value['outcome']['status'] == 0)
            validate_schedule(row, value['outcome'], record.get('variant', 'baseline'))
        return value['censored']

    prof = None
    if profile_path:
        prof = read(profile_path)
        require(prof['freeze_sha256'] == digest(freeze_path))
        cursor, stopped = 0, set()
        for row in inputs():
            if row['cell'] in stopped:
                continue
            for rep in range(3):
                require(cursor < len(prof['records']), 'unexplained missing profile sample')
                record = prof['records'][cursor]; cursor += 1
                require(record['input_id'] == row['id'] and type(record['repetition']) is int
                        and record['repetition'] == rep, 'profile stream changed')
                if sample(record, row, 2):
                    stopped.add(row['cell']); break
        require(cursor == len(prof['records']) and prof['stopped_cells'] == sorted(stopped))
        require(prof['summary'] == profile_summary(prof['records']))
        result['profile_summary'] = prof['summary']
    if comparison_path:
        require(prof is not None)
        data = read(comparison_path)
        require(data['freeze_sha256'] == digest(freeze_path) and data['profile_sha256'] == digest(profile_path))
        eligible = [c for c in CELLS if prof['summary'][c]['eligible']]
        require(data['eligible_cells'] == eligible)
        warm_cursor, cursor, stopped = 0, 0, set()
        for index, row in enumerate(inputs()):
            if row['cell'] not in eligible or row['cell'] in stopped:
                continue
            for variant in ('untouched', 'candidate'):
                require(warm_cursor < len(data['warmups']), 'unexplained missing warmup')
                record = data['warmups'][warm_cursor]; warm_cursor += 1
                require(record['input_id'] == row['id'] and record['variant'] == variant,
                        'warmup stream changed')
                if sample(record, row, 0):
                    stopped.add(row['cell']); break
            if row['cell'] in stopped:
                continue
            for rep in range(7):
                order = ('untouched', 'candidate') if (index+rep) % 2 == 0 else ('candidate', 'untouched')
                for variant in order:
                    require(cursor < len(data['records']), 'unexplained missing comparison sample')
                    record = data['records'][cursor]; cursor += 1
                    require(record['input_id'] == row['id'] and record['variant'] == variant
                            and type(record['repetition']) is int and record['repetition'] == rep,
                            'paired comparison stream changed')
                    if sample(record, row, 1):
                        stopped.add(row['cell']); break
                if row['cell'] in stopped:
                    break
        require(warm_cursor == len(data['warmups']) and cursor == len(data['records']))
        require(data['stopped_cells'] == sorted(stopped), 'incorrect censor census')
        require(data['summary'] == comparison_summary(data['records'], eligible))
        result['comparison_summary'] = data['summary']
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('command', choices=('controls', 'freeze', 'profile', 'compare', 'audit'))
    p.add_argument('--build-root', type=Path)
    p.add_argument('--controls', type=Path)
    p.add_argument('--trace-dir', type=Path)
    p.add_argument('--freeze', type=Path)
    p.add_argument('--profile', type=Path)
    p.add_argument('--comparison', type=Path)
    p.add_argument('--output', type=Path)
    a = p.parse_args()
    if a.output:
        require(not a.output.exists(), 'output exists')
    if a.command == 'controls':
        result = controls(a.build_root, a.output, a.trace_dir)
    elif a.command == 'freeze':
        result = freeze(a.build_root, a.controls, a.output)
    elif a.command == 'profile':
        result = profile(a.build_root, a.freeze, a.output)
    elif a.command == 'compare':
        result = compare(a.build_root, a.freeze, a.profile, a.output)
    else:
        result = audit(a.freeze, a.controls, a.profile, a.comparison)
        if a.output:
            write(a.output, result)
    print(canonical(result))


if __name__ == '__main__':
    main()
