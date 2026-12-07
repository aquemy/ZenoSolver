"""Synthetic ECM runner/audit controls. Never executes a native binary or timer."""
import argparse
from collections import Counter
from contextlib import redirect_stdout
from copy import deepcopy
import hashlib
import io
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from unittest.mock import patch

import factoring_ecm_native_experiment as runner


def require(ok, message='synthetic control failed'):
    if not ok:
        raise ValueError(message)


def outcome(row, mode=0, whole=10000, fault=0, variant='baseline'):
    phases = dict(stage2=5000, roots_f=300, roots_f_prepare=100,
                  roots_g_init=30, roots_g_emit=60, roots_g_clear=10)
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
    return dict(n=row['n'], status=0, first_status=-1 if fault == 2 else 2 if fault else 0,
                factor=None, returned_gcd='1', ecm_version='synthetic', gmp_version='synthetic',
                whole_call_ns=whole if mode else None,
                whole_call_cpu_ns=whole//2 if mode else None,
                peak_rss_bytes=1024 if mode else None,
                phase_ns={k: v if mode == 2 else None for k, v in phases.items()},
                calls=dict(stage2=1, roots_f=1, roots_g_init=1, roots_g_emit=row['k'], roots_g_clear=1),
                roots=dict(f=degree, g=degree*row['k']), fd_points=dict(f=f_points, g=g_points),
                schedule=dict(f_before=f_before, f_after=f_after, g_before=g_before, g_after=g_after),
                parameters=dict(d1=d1, d2=d2, d=degree, k=row['k'], i0=i0,
                                S=row['S'], repr=2 if base2 else 3, ntt=row['ntt']),
                override_applied=changed, fallbacks=int(bool(fault)), fault_triggered=int(bool(fault)))


def successful(row, mode=0, whole=10000, fault=0, variant='baseline'):
    return dict(censored=False, failed=False, exit_code=0,
                outcome=outcome(row, mode, whole, fault, variant), stdout_prefix='', stderr='')


def reject(function):
    try:
        function()
    except (ValueError, KeyError, TypeError, IndexError):
        return
    raise ValueError('corruption was accepted')


def run():
    counts, evidence = Counter(), hashlib.sha256()
    def record(value):
        evidence.update(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()+b'\n')
    rows = runner.inputs()
    row = rows[0]
    with TemporaryDirectory(prefix='factoring-ecm-runner-') as directory:
        base = Path(directory)
        # Exercise the actual invoke parser while subprocess execution is mocked.
        valid = json.dumps(outcome(row, 1))
        bad_time = outcome(row, 1); bad_time['whole_call_ns'] = -1
        invalid_factor = outcome(row, 1); invalid_factor['factor'] = '3'; invalid_factor['status'] = 1
        examples = [(-11, '', 'crash'), (2, 'not json', 'failure'),
                    (0, '{"n":1,"n":2}', ''), (0, json.dumps(bad_time), ''),
                    (0, json.dumps(invalid_factor), ''), (1, valid, '')]
        for code, output, error in examples:
            completed = subprocess.CompletedProcess([], code, output, error)
            with patch.object(runner.subprocess, 'run', return_value=completed):
                value = runner.invoke(base, row, 'candidate', mode=1)
            require(value['failed'] and not value['censored'] and value['exit_code'] == code)
            require(value['stdout'] == output and value['stderr'] == error)
            counts['retained_child_failures'] += 1
        with patch.object(runner.subprocess, 'run', side_effect=OSError('synthetic missing binary')):
            require(runner.invoke(base, row, 'candidate')['failed'])
            counts['retained_os_failures'] += 1
        for limit, reason in ((60, 'call_limit'), (.125, 'phase_limit')):
            with patch.object(runner.subprocess, 'run', side_effect=subprocess.TimeoutExpired('synthetic', limit)):
                value = runner.invoke(base, row, 'baseline', timeout_limit=limit)
            require(value == dict(censored=True, reason=reason, limit_seconds=limit))
            counts['retained_timeout_kinds'] += 1
        completed = subprocess.CompletedProcess([], 0, 'upstream diagnostic\n'+valid+'\n', '')
        with patch.object(runner.subprocess, 'run', return_value=completed):
            value = runner.invoke(base, row, 'untouched', mode=1)
        require(not value['failed'] and value['stdout_prefix'] == 'upstream diagnostic')
        counts['successful_parser_cases'] += 1

        # Run the actual controls orchestration with tiny synthetic root arrays.
        # Root bytes are deliberately identical across baseline/candidate calls.
        def fake_native(build, data, variant, mode=0, trace=None, fault=0, timeout_limit=60):
            require(mode == 0)
            answer = successful(data, fault=fault, variant=variant)
            if trace is not None:
                parameters = answer['outcome']['parameters']
                lines = ['PARAM 1 '+' '.join(str(parameters[key]) for key in ('d1', 'd2', 'd', 'k', 'i0', 'S', 'repr', 'ntt'))]
                lines += [f'F 1 {i} {i+1}' for i in range(parameters['d'])]
                lines += [f'G 1 {i} {i+3}' for i in range(parameters['d']*data['k'])]
                Path(trace).write_text('\n'.join(lines)+'\n')
            counts['mocked_untimed_native_calls'] += 1
            return answer
        controls_path = base/'controls.json'
        with patch.object(runner, 'invoke', side_effect=fake_native), redirect_stdout(io.StringIO()):
            control = runner.controls(base, controls_path, base/'traces')
        require(control['status'] == 'passed' and len(control['roots']) == 24
                and len(control['composites']) == 40 and len(control['faults']) == 4)
        counts['root_trace_pairs'] = 24
        counts['composite_outcome_triplets'] = 40
        counts['synthetic_retry_controls'] = 4

        frozen = dict(schema='ecm_native_freeze_v1', before_timing=True,
                      source_sha256=runner.source_hashes(), inputs=rows,
                      composite_inputs=runner.inputs(True), controls_sha256=runner.digest(controls_path))
        freeze_path = base/'freeze.json'; runner.write(freeze_path, frozen)
        def bad_control(change):
            bad = deepcopy(control); change(bad)
            index = counts['rejected_control_corruptions']
            path = base/f'bad-control-{index}.json'; runner.write(path, bad)
            changed_freeze = deepcopy(frozen); changed_freeze['controls_sha256'] = runner.digest(path)
            fp = base/f'bad-control-freeze-{index}.json'; runner.write(fp, changed_freeze)
            reject(lambda: runner.audit(fp, path))
            counts['rejected_control_corruptions'] += 1
        bad_control(lambda p: p['faults'].__setitem__(1, deepcopy(p['faults'][0])))
        bad_control(lambda p: p['faults'].reverse())
        bad_control(lambda p: p['faults'][0]['baseline'].__setitem__('failed', True))
        bad_control(lambda p: p['faults'][0]['candidate'].__setitem__('exit_code', 1))
        bad_control(lambda p: p['roots'][0]['variants']['candidate']['outcome'].__setitem__('override_applied', 0))
        bad_control(lambda p: p['roots'][0]['variants']['candidate']['outcome']['schedule'].__setitem__('f_after', 30))
        calls = Counter()
        def fake_timed(build, data, variant, mode=0, trace=None, fault=0, timeout_limit=60):
            require(trace is None and fault == 0 and 0 < timeout_limit <= 60)
            key = data['id'], variant, mode
            calls[key] += 1
            if mode == 2:
                whole = 10000+(calls[key]-2)*100
            else:
                whole = 10400 if variant == 'untouched' and data['representation'] == 'base2' else 9800 if variant == 'untouched' else 10000
                if mode == 1:
                    whole += (calls[key]-4)*10
            return successful(data, mode, whole, variant=variant)
        profile_path, comparison_path = base/'profile.json', base/'comparison.json'
        with patch.object(runner, 'check_freeze', return_value=frozen), \
             patch.object(runner, 'invoke', side_effect=fake_timed), \
             patch.object(runner.time, 'monotonic', return_value=0), redirect_stdout(io.StringIO()):
            profile = runner.profile(base, freeze_path, profile_path)
            comparison = runner.compare(base, freeze_path, profile_path, comparison_path)
        require(profile['summary']['A']['eligible'] and not profile['summary']['B']['eligible'])
        require(len(profile['records']) == 72 and len(comparison['warmups']) == 24
                and len(comparison['records']) == 168)
        summary = comparison['summary']['A']
        require(summary['survives'] and summary['base2_wins'] == 6)
        for value in summary['base2_geomean_speedup_by_exponent'].values():
            require(abs(value-1.04) < 1e-12)
        require(all(abs(c['speedup']-(1.04 if c['representation'] == 'base2' else .98)) < 1e-12
                    for c in summary['configurations']))
        require(runner.audit(freeze_path, controls_path, profile_path, comparison_path)['status'] == 'passed')
        counts['profile_samples'] = 72
        counts['paired_timed_samples'] = 168
        counts['untimed_warmups'] = 24
        counts['accepted_complete_audits'] += 1
        record(dict(eligible=comparison['eligible_cells'], summary=summary))

        # Headroom is inclusive at 2%; one censored sample disqualifies a cell.
        for share, expected in ((199, False), (200, True), (201, True)):
            trial = deepcopy(profile['records'])
            for item in trial:
                if item['input_id'].startswith('A-'):
                    item['result']['outcome']['whole_call_ns'] = 10000
                    item['result']['outcome']['phase_ns']['roots_f'] = share
            require(runner.profile_summary(trial)['A']['eligible'] is expected)
            counts['headroom_boundaries'] += 1
        trial = deepcopy(profile['records'])
        trial[0]['result'] = dict(censored=True, reason='call_limit', limit_seconds=60)
        require(not runner.profile_summary(trial)['A']['eligible'])
        counts['censored_summary_gates'] += 1
        trial = deepcopy(profile['records'])
        for item in trial:
            if item['input_id'].startswith('A-'):
                item['result']['outcome']['whole_call_ns'] = 10000
                item['result']['outcome']['phase_ns']['roots_f'] = 100 if '-base2-' in item['input_id'] else 9000
        require(not runner.profile_summary(trial)['A']['eligible'])
        for item in trial:
            if item['input_id'] == rows[0]['id']:
                item['result']['outcome']['phase_ns']['roots_f'] = 200
        require(runner.profile_summary(trial)['A']['eligible'])
        counts['representation_headroom_gates'] = 2

        base_ids = [r['id'] for r in rows if r['cell'] == 'A' and r['representation'] == 'base2']
        for ratios, expected in (([103]*6, True), ([101]*3+[110]*3, False),
                                 ([99, 99]+[120]*4, False), ([99]+[110]*5, True),
                                 ([99]*6, False)):
            trial = deepcopy(comparison['records'])
            for item in trial:
                if item['input_id'] in base_ids:
                    target = ratios[base_ids.index(item['input_id'])]*100 if item['variant'] == 'untouched' else 10000
                else:
                    target = 100000 if item['variant'] == 'untouched' else 10000
                item['result']['outcome']['whole_call_ns'] = target
            require(runner.comparison_summary(trial, ['A'])['A']['survives'] is expected)
            counts['practical_lead_gates'] += 1

        serial = 0
        def audit_trial(prof, comp=None):
            nonlocal serial
            serial += 1
            pp = base/f'trial-profile-{serial}.json'
            runner.write(pp, prof)
            if comp is None:
                return runner.audit(freeze_path, controls_path, pp)
            comp['profile_sha256'] = runner.digest(pp)
            cp = base/f'trial-comparison-{serial}.json'; runner.write(cp, comp)
            return runner.audit(freeze_path, controls_path, pp, cp)
        def profile_bad(change):
            trial = deepcopy(profile); change(trial)
            trial['summary'] = runner.profile_summary(trial['records'])
            reject(lambda: audit_trial(trial)); counts['rejected_profile_corruptions'] += 1
        profile_bad(lambda p: p['records'].pop())
        profile_bad(lambda p: p['records'].append(deepcopy(p['records'][0])))
        profile_bad(lambda p: p['records'].__setitem__(slice(0, 2), list(reversed(p['records'][:2]))))
        profile_bad(lambda p: p['records'][0].__setitem__('repetition', False))
        profile_bad(lambda p: p.__setitem__('stopped_cells', ['A']))
        profile_bad(lambda p: p['records'][0]['result']['outcome'].__setitem__('whole_call_cpu_ns', -1))
        profile_bad(lambda p: p['records'][0]['result'].__setitem__('failed', True))
        def comparison_bad(change):
            trial = deepcopy(comparison); change(trial)
            trial['summary'] = runner.comparison_summary(trial['records'], trial['eligible_cells'])
            reject(lambda: audit_trial(deepcopy(profile), trial)); counts['rejected_comparison_corruptions'] += 1
        comparison_bad(lambda p: p['records'].pop())
        comparison_bad(lambda p: p['records'].__setitem__(slice(0, 2), list(reversed(p['records'][:2]))))
        comparison_bad(lambda p: p['warmups'].pop())
        comparison_bad(lambda p: p['warmups'].reverse())
        comparison_bad(lambda p: p['records'].append(deepcopy(p['records'][0])))
        comparison_bad(lambda p: p['records'][0].__setitem__('repetition', True))
        comparison_bad(lambda p: p.__setitem__('stopped_cells', ['A']))
        comparison_bad(lambda p: p['records'][0]['result'].__setitem__('exit_code', 1))
        comparison_bad(lambda p: p['records'][0]['result']['outcome'].__setitem__('whole_call_ns', -1))
        comparison_bad(lambda p: p['records'][0]['result']['outcome'].__setitem__('factor', '3'))

        # The exact stream audit accepts justified prefixes, including a
        # censored warmup, but rejects invalid reasons/limits/census.
        censor = dict(censored=True, reason='call_limit', limit_seconds=60)
        trial = deepcopy(profile)
        trial['records'] = [dict(input_id=rows[0]['id'], repetition=0, result=censor)] + [r for r in trial['records'] if r['input_id'].startswith('B-')]
        trial['stopped_cells'] = ['A']; trial['summary'] = runner.profile_summary(trial['records'])
        require(audit_trial(trial)['status'] == 'passed'); counts['accepted_censored_audits'] += 1
        for target in ('warmup', 'timed'):
            trial = deepcopy(comparison)
            trial['warmups'] = trial['warmups'][:1 if target == 'warmup' else 2]
            trial['records'] = [] if target == 'warmup' else trial['records'][:1]
            location = trial['warmups'] if target == 'warmup' else trial['records']
            location[-1]['result'] = deepcopy(censor)
            trial['stopped_cells'] = ['A']
            trial['summary'] = runner.comparison_summary(trial['records'], ['A'])
            require(audit_trial(deepcopy(profile), trial)['status'] == 'passed')
            counts['accepted_censored_audits'] += 1
            for key, value in (('reason', 'ignored'), ('limit_seconds', 0), ('limit_seconds', 1)):
                bad = deepcopy(trial)
                (bad['warmups'] if target == 'warmup' else bad['records'])[-1]['result'][key] = value
                reject(lambda: audit_trial(deepcopy(profile), bad))
                counts['rejected_censor_corruptions'] += 1

        # A failed real invocation must be journaled before the phase stops.
        failure = dict(censored=False, failed=True, exit_code=-11, error='synthetic crash', stdout='', stderr='trace')
        failure_path = base/'failed-profile.json'
        with patch.object(runner, 'check_freeze', return_value=frozen), \
             patch.object(runner, 'invoke', return_value=failure), \
             patch.object(runner.time, 'monotonic', return_value=0), redirect_stdout(io.StringIO()):
            reject(lambda: runner.profile(base, freeze_path, failure_path))
        retained = [json.loads(line) for line in Path(str(failure_path)+'.jsonl').read_text().splitlines()]
        require(len(retained) == 1 and retained[0]['result'] == failure and not failure_path.exists())
        counts['failed_phase_journal_checks'] += 1

        # Remaining aggregate budget becomes the actual subprocess limit.
        observed = []
        def timed_out(*args, **kwargs):
            observed.append(kwargs['timeout_limit'])
            return dict(censored=True, reason='phase_limit', limit_seconds=kwargs['timeout_limit'])
        ticks = iter([0]+[1199.5]*20)
        with patch.object(runner, 'check_freeze', return_value=frozen), \
             patch.object(runner, 'invoke', side_effect=timed_out), \
             patch.object(runner.time, 'monotonic', side_effect=lambda: next(ticks)), redirect_stdout(io.StringIO()):
            limited = runner.profile(base, freeze_path, base/'budget.json')
        require(observed == [.5, .5] and limited['stopped_cells'] == ['A', 'B'])
        counts['remaining_budget_checks'] += 1
        record(dict(counts=dict(counts), failure_retained=True, remaining_limits=observed))

    return dict(schema_version=1, status='passed', counts=dict(counts),
                evidence_sha256=evidence.hexdigest(), runner_sha256=runner.digest(Path(runner.__file__)),
                scope='synthetic process, trace, aggregation, order, censor, and saved-audit controls; no native execution or performance observations')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    text = json.dumps(run(), sort_keys=True, indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    else:
        print(text, end='')
