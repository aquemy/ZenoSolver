"""Frozen development timing of exact form union, including all preparation."""
import argparse
import ast
from hashlib import sha256
import json
from math import isfinite
from pathlib import Path
import platform
import signal
from statistics import median
import subprocess
from time import perf_counter

from factoring_form_cohort import load
from factoring_form_compression import factor as fine_factor
from factoring_screened_search import factor as coarse_factor

BASE = Path(__file__).resolve().parent
ROOT = BASE.parents[2]
FREEZE = BASE / 'factoring_form_compression_freeze.json'
TIMINGS = BASE / 'factoring_form_compression_timings.json'
RAW = BASE / 'factoring_form_compression_timings_raw.jsonl'
METHODS = ('fine', 'merged_fine', 'coarse')
REPETITIONS, DEADLINE = 3, 30


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def footprint():
    pending = [Path(__file__), BASE/'factoring_form_compression.py', BASE/'factoring_screened_search.py']
    found = {}
    while pending:
        path = pending.pop().resolve()
        key = str(path.relative_to(ROOT))
        if key in found:
            continue
        found[key] = digest(path)
        for node in ast.walk(ast.parse(path.read_text())):
            names = ([node.module] if isinstance(node, ast.ImportFrom)
                     else [item.name for item in node.names] if isinstance(node, ast.Import) else [])
            for name in names:
                local = BASE/(str(name)+'.py')
                if local.exists():
                    pending.append(local)
    for path in (BASE/'factoring_form_compression_manifest.json',
                 ROOT/'doc/theory/factoring-form-compression-protocol.md'):
        found[str(path.relative_to(ROOT))] = digest(path)
    return dict(sorted(found.items()))


def freeze():
    if FREEZE.exists():
        raise FileExistsError('refusing to replace freeze')
    sources = footprint()
    head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    for path, checksum in sources.items():
        blob = subprocess.check_output(['git', 'show', head+':'+path], cwd=ROOT)
        if sha256(blob).hexdigest() != checksum:
            raise ValueError('freeze requires committed source: '+path)
    value = dict(sources=sources, methods=METHODS, repetitions=REPETITIONS,
                 deadline_seconds=DEADLINE, python=platform.python_version(),
                 platform=platform.platform(), git_head=head)
    FREEZE.write_text(json.dumps(value, indent=2, sort_keys=True)+'\n')
    return dict(frozen_sources=len(value['sources']))


def search(n, method):
    if method == 'coarse':
        return coarse_factor(n, screen=True)
    return fine_factor(n, merge=method == 'merged_fine')


def valid(n, result):
    d = result.get('factor')
    return (type(d) is int and 1 < d < n and n % d == 0
            and type(result.get('cofactor')) is int and result['cofactor'] == n//d)


def timeout(signum, frame):
    raise TimeoutError('query exceeded fixed 30-second deadline')


def summarize(rows, inputs):
    expected = {(rep, row['id'], method) for rep in range(REPETITIONS)
                for row in inputs for method in METHODS}
    actual = [(row['rep'], row['id'], row['method']) for row in rows]
    order = []
    for rep in range(REPETITIONS):
        for index, row in enumerate(inputs):
            start = (rep+index) % len(METHODS)
            order.extend((rep, row['id'], method) for method in METHODS[start:]+METHODS[:start])
    if actual != order:
        raise ValueError('raw query order differs from frozen rotation')
    for row in rows:
        if type(row['seconds']) not in (int, float) or not isfinite(row['seconds']) or row['seconds'] < 0:
            raise ValueError('invalid query duration')
        if row['status'] == 'ok' and row['seconds'] > DEADLINE:
            raise ValueError('successful query exceeded deadline')
    stable = {}
    for row in rows:
        if row['status'] == 'ok':
            key = row['id'], row['method']
            value = row['factor'], row['reason'], row['work']
            if key in stable and stable[key] != value:
                raise ValueError('successful repeated result changed')
            stable[key] = value
    if len(actual) != len(set(actual)) or set(actual) != expected:
        raise ValueError('missing, extra or duplicate timing rows')
    successful = all(row['status'] == 'ok' for row in rows)
    output = dict(complete_success=successful, queries=len(rows),
                  failures=[row for row in rows if row['status'] != 'ok'])
    if not successful:
        return output
    totals = {method: [sum(row['seconds'] for row in rows if row['method'] == method
                          and row['rep'] == rep) for rep in range(REPETITIONS)] for method in METHODS}
    medians = {method: median(values) for method, values in totals.items()}
    per_input = []
    for item in inputs:
        times = {method: median(row['seconds'] for row in rows
                                if row['id'] == item['id'] and row['method'] == method) for method in METHODS}
        per_input.append(dict(id=item['id'], n=item['n'], medians_seconds=times,
                              fine_over_merged=times['fine']/times['merged_fine'],
                              merged_over_coarse=times['merged_fine']/times['coarse']))
    wins = sum(row['medians_seconds']['merged_fine'] < row['medians_seconds']['fine'] for row in per_input)
    coarse_wins = sum(row['medians_seconds']['merged_fine'] < row['medians_seconds']['coarse'] for row in per_input)
    output.update(workload_seconds=totals, median_workload_seconds=medians,
                  per_input=per_input, merged_wins_over_fine=wins,
                  merged_wins_over_coarse=coarse_wins,
                  promotion_pass=medians['merged_fine'] <= .9*medians['fine'] and wins >= 16,
                  aggregate_beats_coarse=medians['merged_fine'] < medians['coarse'])
    return output


def run():
    if RAW.exists() or TIMINGS.exists():
        raise FileExistsError('refusing to replace recorded timings')
    frozen = json.loads(FREEZE.read_text())
    if (frozen['sources'] != footprint() or frozen['methods'] != list(METHODS)
            or frozen['repetitions'] != REPETITIONS or frozen['deadline_seconds'] != DEADLINE):
        raise ValueError('timed source or protocol differs from freeze')
    inputs, rows = load(), []
    previous = signal.signal(signal.SIGALRM, timeout)
    try:
        with RAW.open('x') as stream:
            for rep in range(REPETITIONS):
                for index, item in enumerate(inputs):
                    start = (rep+index) % len(METHODS)
                    for method in METHODS[start:]+METHODS[:start]:
                        record = dict(rep=rep, id=item['id'], n=item['n'], method=method)
                        signal.setitimer(signal.ITIMER_REAL, DEADLINE)
                        began = perf_counter()
                        try:
                            result = search(item['n'], method)
                            if not valid(item['n'], result):
                                raise ValueError('missing or invalid proper factor')
                            elapsed = perf_counter()-began
                            signal.setitimer(signal.ITIMER_REAL, 0)
                            if elapsed > DEADLINE:
                                raise TimeoutError('query completed beyond fixed deadline')
                            record.update(status='ok', seconds=elapsed, factor=result['factor'],
                                          reason=result['reason'], work=result['work'])
                        except Exception as exc:
                            elapsed = perf_counter()-began
                            signal.setitimer(signal.ITIMER_REAL, 0)
                            record.update(status=type(exc).__name__, error=str(exc), seconds=elapsed)
                        rows.append(record)
                        stream.write(json.dumps(record, sort_keys=True)+'\n')
                        stream.flush()
                    print(json.dumps(dict(rep=rep, input=item['id'], done=len(rows))), flush=True)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, previous)
    output = dict(freeze_sha256=digest(FREEZE), raw_sha256=digest(RAW),
                  summary=summarize(rows, inputs))
    TIMINGS.write_text(json.dumps(output, indent=2, sort_keys=True)+'\n')
    return output['summary']


def audit(replay=False):
    frozen, measured = json.loads(FREEZE.read_text()), json.loads(TIMINGS.read_text())
    if (frozen['methods'] != list(METHODS) or frozen['repetitions'] != REPETITIONS
            or frozen['deadline_seconds'] != DEADLINE):
        raise ValueError('frozen method settings changed')
    if frozen['sources'] != footprint() or measured['freeze_sha256'] != digest(FREEZE) or measured['raw_sha256'] != digest(RAW):
        raise ValueError('frozen provenance mismatch')
    for path, checksum in frozen['sources'].items():
        blob = subprocess.check_output(['git', 'show', frozen['git_head']+':'+path], cwd=ROOT)
        if sha256(blob).hexdigest() != checksum:
            raise ValueError('source differs from pinned commit: '+path)
    inputs, records = load(), [json.loads(line) for line in RAW.read_text().splitlines()]
    by_id = {row['id']: row['n'] for row in inputs}
    for row in records:
        if row['n'] != by_id[row['id']] or row['seconds'] < 0:
            raise ValueError('wrong timing identity')
        if row['status'] == 'ok' and not (type(row['factor']) is int and 1 < row['factor'] < row['n'] and row['n'] % row['factor'] == 0):
            raise ValueError('invalid recorded factor')
    if summarize(records, inputs) != measured['summary']:
        raise ValueError('summary differs from raw records')
    if replay:
        for item in inputs:
            for method in METHODS:
                result = search(item['n'], method)
                if not valid(item['n'], result):
                    raise ValueError('replay failed')
                for row in records:
                    if row['n'] == item['n'] and row['method'] == method and row['status'] == 'ok':
                        if (row['factor'], row['reason'], row['work']) != (result['factor'], result['reason'], result['work']):
                            raise ValueError('deterministic replay mismatch')
    return dict(audited_queries=len(records), replayed_queries=len(inputs)*len(METHODS) if replay else 0,
                source_files=len(frozen['sources']))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--freeze', action='store_true')
    parser.add_argument('--run', action='store_true')
    parser.add_argument('--audit', action='store_true')
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    if sum((args.freeze, args.run, args.audit)) != 1:
        parser.error('choose exactly one of --freeze, --run or --audit')
    print(json.dumps(freeze() if args.freeze else run() if args.run else audit(args.replay), indent=2, sort_keys=True))
