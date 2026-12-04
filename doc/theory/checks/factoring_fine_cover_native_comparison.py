"""Prospectively frozen complete CF/native gate, with separate optimistic diagnostics.

Importing, manifest validation and --check-manifest perform no factoring query.
The actual run refuses untracked or changed method/protocol/manifest sources.
"""
import argparse
import ast
from hashlib import sha256
import json
from pathlib import Path
import platform
import signal
from statistics import median
import subprocess
from time import perf_counter

from factoring_fine_cover_native_cohort import cohort, generate, load, MANIFEST, SIZES
from factoring_fine_cover_native_search import (factor as cf_factor, prepare as cf_prepare,
                                               finish_prepared, verify_result as verify_cf)
from factoring_native_baseline import factor as brent_factor, setup as brent_setup
from factoring_native_search import factor as native_factor, setup as native_setup
from factoring_screened_search import verify_result as verify_coarse

METHODS = ('cf_raw', 'cf_coalesced', 'coarse_native', 'coarse_coalesced', 'flint_brent')
DIAGNOSTICS = ('cf_raw_zero_prep', 'cf_coalesced_zero_prep')
ALL_METHODS = METHODS+DIAGNOSTICS
REPETITIONS, TIMEOUT_SECONDS = 5, 30
PROTOCOL = 'doc/theory/factoring-fine-cover-native-protocol.md'
BASE = Path(__file__).resolve().parent
ROOT = BASE.parents[2]
NATIVE_SOURCES = ('native/factoring_common.hpp', 'native/factoring_geometry.hpp',
                  'native/factoring_kernel.hpp', 'native/factoring_native.cpp')
STAGES = ('search', 'verify', 'total')


def ensure(condition, message):
    if not condition:
        raise ValueError(message)


def fingerprint(value):
    return sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def search(n, method, prepared=None):
    # No family, size, sample or known factor reaches a search entry point.
    if method in ('cf_raw', 'cf_coalesced', 'coarse_coalesced'):
        ensure(prepared is None, 'complete method cannot reuse a preparation')
        return cf_factor(n, method)
    if method == 'coarse_native':
        ensure(prepared is None, 'complete method cannot reuse a preparation')
        return native_factor(n, screen=True)
    if method == 'flint_brent':
        ensure(prepared is None, 'complete method cannot reuse a preparation')
        return brent_factor(n)
    if method in DIAGNOSTICS:
        ensure(type(prepared) is dict and prepared['policy'] == method.removesuffix('_zero_prep'),
               'diagnostic requires its fixed preparation')
        return finish_prepared(n, prepared)
    raise ValueError('unknown frozen method')


def check_result(n, result, method):
    """Identical strict positive boundary; independently checked research negatives."""
    if type(result) is not dict or type(result.get('n')) is not int or result['n'] != n:
        return False
    factor = result.get('factor')
    if factor is not None:
        cofactor = result.get('cofactor')
        return (type(factor) is int and type(cofactor) is int and 1 < factor < n
                and 1 < cofactor < n and n % factor == 0 and factor*cofactor == n)
    if method == 'flint_brent':
        return False
    if method == 'coarse_native':
        return verify_coarse(n, result)
    return verify_cf(n, result)


def _git(*arguments):
    return subprocess.check_output(['git', *arguments], cwd=ROOT)


def _named_inputs(value):
    found = set()
    if type(value) is dict:
        for key, item in value.items():
            if key.lower() in ('n', 'number'):
                if type(item) is int and item >= 2:
                    found.add(item)
                elif type(item) is str and item and all('0' <= c <= '9' for c in item):
                    parsed = int(item)
                    if parsed >= 2:
                        found.add(parsed)
            if key == 'panel' and type(item) is list and len(item) == 8 and type(item[0]) is int:
                found.add(item[0])
            found.update(_named_inputs(item))
    elif type(value) is list:
        for item in value:
            found.update(_named_inputs(item))
    return found


def prior_artifacts(ref='HEAD'):
    """Conservative recorded corpus: all identifiable N in prior factoring JSON."""
    names = _git('ls-tree', '-r', '-z', '--name-only', ref, '--', 'doc/theory/checks').decode().split('\0')
    documents, values = {}, set()
    for name in sorted(names):
        path = Path(name)
        if (path.suffix != '.json' or not path.name.startswith('factoring_')
                or path.name.startswith('factoring_fine_cover_native_')):
            continue
        data = _git('show', ref+':'+name)
        labelled = _named_inputs(json.loads(data))
        values.update(labelled)
        documents[name] = dict(sha256=sha256(data).hexdigest(), labelled_inputs=len(labelled))
    return dict(reference=ref, artifacts=documents, inputs=sorted(values),
                inputs_sha256=fingerprint(sorted(values)))


def check_manifest(ref='HEAD'):
    document = load()
    ensure(generate() == document, 'manifest differs from fixed regeneration')
    inputs = {row['n'] for row in document['rows']}
    ensure(len(inputs) == 24, 'manifest must contain 24 distinct semiprimes')
    ensure(all(row['n'].bit_length() == row['size'] and row['p']*row['q'] == row['n']
               and row['p'] != row['q'] for row in document['rows']), 'invalid semiprime labels')
    previous = prior_artifacts(ref)
    ensure(not inputs.intersection(previous['inputs']), 'fresh cohort overlaps a prior recorded input')
    return document


def source_hashes():
    pending, found = [Path(__file__).stem], {}
    while pending:
        module = pending.pop()
        relative = module.replace('.', '/')+'.py'
        if relative in found or not (BASE/relative).is_file():
            continue
        data = (BASE/relative).read_bytes()
        found[relative] = sha256(data).hexdigest()
        for node in ast.walk(ast.parse(data)):
            if isinstance(node, ast.ImportFrom) and node.module:
                pending.append(node.module)
            elif isinstance(node, ast.Import):
                pending.extend(alias.name for alias in node.names)
    for relative in NATIVE_SOURCES:
        found[relative] = sha256((BASE/relative).read_bytes()).hexdigest()
    return dict(sorted(found.items()))


def require_committed_sources(hashes):
    paths = sorted({*(str((BASE/name).relative_to(ROOT)) for name in hashes),
                    PROTOCOL, str(MANIFEST.relative_to(ROOT))})
    tracked = set(_git('ls-files', '-z', '--', *paths).decode().split('\0'))
    ensure(set(paths) <= tracked, 'method closure, protocol and manifest must be tracked')
    for args in (('diff', '--quiet', '--'), ('diff', '--cached', '--quiet', '--')):
        value = subprocess.run(['git', *args, *paths], cwd=ROOT, capture_output=True)
        ensure(value.returncode == 0, 'frozen method closure has staged or unstaged changes')
    commit = _git('rev-parse', 'HEAD').decode().strip()
    for path in paths:
        ensure(_git('show', commit+':'+path) == (ROOT/path).read_bytes(),
               'frozen source does not match recorded HEAD: '+path)
    return commit


def _setup(function):
    try:
        return dict(available=True, metadata=function())
    except Exception as exc:
        return dict(available=False, error=f'{type(exc).__name__}: {exc}')


def dependency_hashes(native):
    """Fingerprint existing binaries, sidecar and recorded dependencies afresh."""
    output = {}
    for kind, setup in native.items():
        if not setup['available']:
            continue
        metadata = setup['metadata']
        library = Path(metadata['library_path'])
        paths = [library]
        if kind == 'search':
            paths.append(Path(str(library)+'.json'))
            build = metadata['build']
            paths += [Path(item['path']) for item in build['headers'].values()]
            paths += [Path(item['path']) for item in build['dependencies']]
        else:
            paths += [library.parent/item['name'] for item in metadata['dependencies']]
        for path in paths:
            output[str(path)] = sha256(path.read_bytes()).hexdigest()
    return dict(sorted(output.items()))


class Deadline(Exception):
    pass


def alarm_handler(signum, frame):
    raise Deadline('fixed checked-query deadline exceeded')


def timed_query(source, method, repetition, native, prepared=None, preparation_error=None):
    group = 'optimistic_diagnostic' if method in DIAGNOSTICS else 'complete'
    prefix = dict(**source, method=method, repetition=repetition, comparison_group=group)
    available = native['brent' if method == 'flint_brent' else 'search']['available']
    if not available or preparation_error is not None:
        return (dict(**prefix, status='unavailable' if not available else 'preparation_error',
                     search_seconds=None, verify_seconds=None, total_seconds=None,
                     failed_phase='setup' if not available else 'diagnostic_preparation',
                     error='native dependency unavailable' if not available else preparation_error), None)
    outcome, phase = None, 'search'
    search_seconds = verify_seconds = None
    started = perf_counter()
    try:
        signal.setitimer(signal.ITIMER_REAL, TIMEOUT_SECONDS)
        outcome = search(source['n'], method, prepared)
        boundary = perf_counter()
        search_seconds = boundary-started
        phase = 'verify'
        accepted = check_result(source['n'], outcome, method)
        ended = perf_counter()
        verify_seconds = ended-boundary
    except Exception as exc:
        ended = perf_counter()
        if phase == 'search':
            search_seconds = ended-started
        else:
            verify_seconds = ended-started-search_seconds
        status = 'timeout' if isinstance(exc, Deadline) else 'error'
        error = f'{type(exc).__name__}: {exc}'
    else:
        if accepted:
            status, error = 'completed', None
        elif method == 'flint_brent' and type(outcome) is dict and outcome.get('factor') is None:
            status, error = 'unresolved', 'bounded native search returned no factor'
        else:
            status, error = 'verification_failed', 'independent result check rejected outcome'
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    total = search_seconds+(verify_seconds or 0.0)
    if total > TIMEOUT_SECONDS:
        status, error = 'timeout', 'native call or checked query exceeded fixed deadline'
    record = dict(**prefix, status=status, search_seconds=search_seconds,
                  verify_seconds=verify_seconds, total_seconds=total)
    if status != 'completed':
        record.update(failed_phase=phase, error=error)
    retained = None
    if type(outcome) is dict:
        try:
            retained = json.loads(json.dumps(outcome, sort_keys=True, separators=(',', ':')))
            record['result_sha256'] = fingerprint(retained)
            ensure(type(retained.get('work')) is dict, 'returned outcome has no work dictionary')
            record['work'] = retained['work']
            record.update({key: retained[key] for key in ('factor', 'cofactor', 'reason') if key in retained})
        except Exception as exc:
            record.update(status='diagnostic_error', failed_phase='serialization',
                          error=f'{type(exc).__name__}: {exc}')
    return record, retained


def summarize(records, inputs, methods=METHODS):
    ids = {row['n'] for row in inputs}
    raw = {method: {stage: [] for stage in STAGES} for method in methods}
    for method in methods:
        for repetition in range(REPETITIONS):
            rows = [row for row in records if row['method'] == method and row['n'] in ids
                    and row['repetition'] == repetition]
            valid = (len(rows) == len(ids) and {row['n'] for row in rows} == ids
                     and all(row['status'] == 'completed' for row in rows))
            for stage in STAGES:
                raw[method][stage].append(sum(row[stage+'_seconds'] for row in rows) if valid else None)
    return dict(inputs=len(ids), raw_seconds=raw,
                median_seconds={method: {stage: median(values) if all(v is not None for v in values) else None
                                         for stage, values in parts.items()}
                                for method, parts in raw.items()})


def summarize_per_input(records, inputs):
    output = []
    for source in inputs:
        parts = {}
        for method in ALL_METHODS:
            rows = [row for row in records if row['n'] == source['n'] and row['method'] == method]
            by_rep = {row['repetition']: row for row in rows}
            valid = (len(rows) == REPETITIONS and set(by_rep) == set(range(REPETITIONS))
                     and all(row['status'] == 'completed' for row in rows))
            times = {stage: [by_rep[r][stage+'_seconds'] if r in by_rep else None
                             for r in range(REPETITIONS)] for stage in STAGES}
            parts[method] = dict(statuses=[by_rep[r]['status'] if r in by_rep else 'not_recorded'
                                          for r in range(REPETITIONS)], raw_seconds=times,
                                 median_seconds={stage: median(values) if valid else None
                                                 for stage, values in times.items()})
        output.append(dict(**source, methods=parts))
    return output


def freeze_metadata():
    check_manifest()
    inputs, hashes = cohort(), source_hashes()
    commit = require_committed_sources(hashes)
    native = dict(search=_setup(native_setup), brent=_setup(brent_setup))
    dependencies = dependency_hashes(native)
    previous = prior_artifacts(commit)
    metadata = dict(schema_version=1, protocol=PROTOCOL, python=platform.python_version(),
                    platform=platform.platform(), methods=list(METHODS), diagnostics=list(DIAGNOSTICS),
                    repetitions=REPETITIONS, timeout_seconds=TIMEOUT_SECONDS,
                    planned_complete_queries=24*len(METHODS)*REPETITIONS,
                    planned_diagnostic_queries=24*len(DIAGNOSTICS)*REPETITIONS,
                    cohort=inputs, native=native, native_metadata_sha256=fingerprint(native),
                    dependency_sha256=dependencies,
                    manifest_sha256=sha256(MANIFEST.read_bytes()).hexdigest(),
                    protocol_sha256=sha256((ROOT/PROTOCOL).read_bytes()).hexdigest(),
                    source_sha256=hashes, method_commit=commit, method_closure_clean=True,
                    prior_artifacts=previous['artifacts'], prior_inputs_sha256=previous['inputs_sha256'],
                    prior_distinct_inputs=len(previous['inputs']))
    return metadata


def run(raw_path, freeze_path):
    metadata = freeze_metadata()
    frozen_bytes = Path(freeze_path).read_bytes()
    ensure(json.loads(frozen_bytes) == metadata, 'current source/input/build metadata differs from prospective freeze')
    inputs, hashes, commit, native = (metadata['cohort'], metadata['source_sha256'],
                                    metadata['method_commit'], metadata['native'])
    dependencies = metadata['dependency_sha256']
    outcome_path = Path(raw_path).with_suffix('.outcomes.jsonl')
    ensure(not outcome_path.exists(), 'refusing to overwrite outcome journal')
    records, outcomes, repeated, diagnostic_preparations = [], {}, {}, []
    old_handler = signal.signal(signal.SIGALRM, alarm_handler)
    try:
        with Path(raw_path).open('x') as stream, outcome_path.open('x') as outcome_stream:
            for repetition in range(REPETITIONS):
                diagnostic_cache = {}
                complete_order = METHODS[repetition:]+METHODS[:repetition]
                rotation = repetition % len(DIAGNOSTICS)
                diagnostic_order = DIAGNOSTICS[rotation:]+DIAGNOSTICS[:rotation]
                for method in complete_order+diagnostic_order:
                    for source in inputs:
                        prepared, prep_error = None, None
                        if method in DIAGNOSTICS and native['search']['available']:
                            key = method, source['n']
                            if key not in diagnostic_cache:
                                try:
                                    prepared = cf_prepare(source['n'], method.removesuffix('_zero_prep'))
                                    diagnostic_cache[key] = prepared, None
                                    diagnostic_preparations.append(dict(n=source['n'], method=method,
                                        repetition=repetition, prepared_sha256=fingerprint(prepared)))
                                except Exception as exc:
                                    diagnostic_cache[key] = None, f'{type(exc).__name__}: {exc}'
                            prepared, prep_error = diagnostic_cache[key]
                        record, outcome = timed_query(source, method, repetition, native, prepared, prep_error)
                        if outcome is not None and 'result_sha256' in record:
                            digest = record['result_sha256']
                            ensure(digest not in outcomes or outcomes[digest] == outcome, 'result digest collision')
                            if digest not in outcomes:
                                outcome_stream.write(json.dumps(dict(result_sha256=digest, outcome=outcome), sort_keys=True)+'\n')
                                outcome_stream.flush()
                            outcomes[digest] = outcome
                            if record['status'] == 'completed':
                                key = method.removesuffix('_zero_prep'), source['n']
                                if key in repeated and repeated[key] != digest:
                                    record.update(status='nondeterministic', failed_phase='diagnostics',
                                                  error='repeat or prepared-path outcome changed')
                                else:
                                    repeated[key] = digest
                        records.append(record)
                        stream.write(json.dumps(record, sort_keys=True)+'\n')
                        stream.flush()
                    print(f'repetition {repetition+1}/{REPETITIONS}: {method} saved', flush=True)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, old_handler)
    ensure(source_hashes() == hashes and require_committed_sources(hashes) == commit,
           'frozen method closure changed; raw evidence retained')
    ensure(dependency_hashes(native) == dependencies, 'native dependencies changed; raw evidence retained')
    ensure(sha256(MANIFEST.read_bytes()).hexdigest() == metadata['manifest_sha256']
           and sha256((ROOT/PROTOCOL).read_bytes()).hexdigest() == metadata['protocol_sha256'],
           'manifest or protocol changed; raw evidence retained')
    ensure(Path(freeze_path).read_bytes() == frozen_bytes, 'freeze artifact changed during run')
    return dict(**metadata, raw_jsonl=Path(raw_path).name, outcome_jsonl=outcome_path.name,
                freeze_json=Path(freeze_path).name, freeze_sha256=sha256(frozen_bytes).hexdigest(),
                queries=records, outcomes=outcomes,
                diagnostic_preparations=diagnostic_preparations,
                overall=summarize(records, inputs), optimistic_diagnostics=summarize(records, inputs, DIAGNOSTICS),
                per_input=summarize_per_input(records, inputs),
                strata={f'{size}_{family}': summarize(records, [row for row in inputs
                          if row['size'] == size and row['family'] == family])
                        for size in SIZES for family in ('balanced', 'unbalanced')})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--raw-output', type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--check-manifest', action='store_true')
    mode.add_argument('--freeze-only', action='store_true')
    parser.add_argument('--freeze-input', type=Path)
    args = parser.parse_args()
    ensure(not args.output.exists(), 'refusing to overwrite summary')
    if args.check_manifest:
        ensure(args.freeze_input is None, 'manifest check does not take a freeze')
        result = check_manifest()
    elif args.freeze_only:
        ensure(args.freeze_input is None, 'freeze capture does not take a prior freeze')
        result = freeze_metadata()
    else:
        ensure(args.freeze_input is not None, 'timing requires --freeze-input from prior --freeze-only capture')
        raw = args.raw_output or args.output.with_suffix('.raw.jsonl')
        ensure(raw.resolve() != args.output.resolve() and not raw.exists(), 'invalid or existing raw path')
        result = run(raw, args.freeze_input)
    with args.output.open('x') as stream:
        json.dump(result, stream, sort_keys=True, indent=2)
        stream.write('\n')


if __name__ == '__main__':
    main()
