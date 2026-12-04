"""Frozen native/preparation ablation comparison; no method tuning or hidden restarts.

All per-query search, bridge transport, fallback and strict factor verification
are clocked. Imports, setup, corpus checks, hashing and diagnostic serialization
are outside the query clock. A failed/missing query never contributes a zero
or a partial-workload ranking. This driver does not compile native dependencies.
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

from factoring_confirmation_controls import ensure, positive_valid
from factoring_native_cohort import cohort, generate, load, MANIFEST, SIZES
from factoring_native_baseline import factor as brent_factor, setup as brent_setup
from factoring_native_search import (batch as native_batch, factor as native_factor,
                                     prepare as native_prepare, setup as native_setup)
from factoring_screened_search import factor as screened_factor
from factoring_sparse_search import factor as split_factor

METHODS = ('split_original', 'python_refactored', 'python_screen',
           'native_geometry', 'native_kernel', 'native_full', 'native_screen',
           'native_brent')
NATIVE_SEARCH_METHODS = ('native_geometry', 'native_kernel', 'native_full', 'native_screen')
REPETITIONS, TIMEOUT_SECONDS = 5, 30
PROTOCOL = 'doc/theory/factoring-native-protocol.md'
BASE = Path(__file__).resolve().parent
ROOT = BASE.parents[2]
NATIVE_SOURCES = ('native/factoring_common.hpp', 'native/factoring_geometry.hpp',
                  'native/factoring_kernel.hpp', 'native/factoring_native.cpp')
STAGES = ('search', 'verify', 'total')


def fingerprint(value):
    return sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def semantic_value(value):
    """Remove exactly the geometry diagnostic subtree, leaving every other field."""
    ensure(type(value) is dict and type(value.get('work')) is dict,
           'semantic result must have a work dictionary')
    normalized = dict(value)
    normalized['work'] = dict(value['work'])
    normalized['work'].pop('geometry', None)
    return normalized


def search(n, method):
    # Every branch receives N alone and fixed protocol settings, never cohort labels.
    if method == 'split_original':
        return split_factor(n, policy='split_hyperbola')
    if method == 'python_refactored':
        return screened_factor(n, screen=False)
    if method == 'python_screen':
        return screened_factor(n, screen=True)
    if method == 'native_geometry':
        return screened_factor(n, screen=False, preparation=native_prepare)
    if method == 'native_kernel':
        return screened_factor(n, screen=False, kernel=native_batch)
    if method == 'native_full':
        return native_factor(n, screen=False)
    if method == 'native_screen':
        return native_factor(n, screen=True)
    if method == 'native_brent':
        return brent_factor(n)
    raise ValueError('unknown frozen method')


def _git(*arguments):
    return subprocess.check_output(['git', *arguments], cwd=ROOT)


def _integers_named_n(value):
    """Conservatively include every labelled N in a saved timing document."""
    found = set()
    if type(value) is dict:
        for name, item in value.items():
            if name.lower() in ('n', 'number') and type(item) is int and item >= 2:
                found.add(item)
            if name == 'panel' and type(item) is list and len(item) == 8 and type(item[0]) is int:
                found.add(item[0])
            found.update(_integers_named_n(item))
    elif type(value) is list:
        for item in value:
            found.update(_integers_named_n(item))
    return found


def prior_timing_cohorts(ref='HEAD'):
    """Read a fixed Git ref, not mutable artifacts, for every prior timing JSON."""
    names = _git('ls-tree', '-r', '-z', '--name-only', ref, '--', 'doc/theory/checks').decode().split('\0')
    companions = {
        'factoring_geometry_local_timings.json': 'factoring_geometry_results.json',
        'factoring_hybrid_local_timings.json': 'factoring_hybrid_results.json',
        'factoring_relation_local_timings.json': 'factoring_relation_results.json',
        'factoring_signature_local_timings.json': 'factoring_signature_results.json',
        'factoring_line_peeling_timings.json': 'factoring_line_peeling_results.json',
    }
    found = {}
    for name in sorted(names):
        path = Path(name)
        if path.suffix != '.json' or 'timings' not in path.name:
            continue
        # This study's own result may be committed when an audit runs later.
        if path.name.startswith('factoring_native_timings'):
            continue
        data = _git('show', ref+':'+name)
        values = _integers_named_n(json.loads(data))
        evidence = {}
        if path.name in companions:
            companion = str(path.with_name(companions[path.name]))
            labels = _git('show', ref+':'+companion)
            evidence[companion] = sha256(labels).hexdigest()
            values.update(_integers_named_n(json.loads(labels)))
        if path.name == 'factoring_line_peeling_timings.json':
            # This old generator constructs only panel descriptors, without search or counting.
            from factoring_line_peeling_controls import panels as old_panels
            values.update(panel.n for panel in old_panels())
            source = str(path.with_name('factoring_line_peeling_controls.py'))
            evidence[source] = sha256(_git('show', ref+':'+source)).hexdigest()
        ensure(values, 'prior timing document has no identifiable input N: '+name)
        found[name] = dict(sha256=sha256(data).hexdigest(), inputs=sorted(values), evidence=evidence)
    return found


def check_manifest(ref='HEAD'):
    document = load()
    ensure(generate() == document, 'frozen manifest differs from regeneration')
    values = {row['n'] for row in document['rows']}
    ensure(len(values) == 80, 'native manifest must have 80 distinct inputs')
    for name, previous in prior_timing_cohorts(ref).items():
        ensure(not values.intersection(previous['inputs']), 'new cohort overlaps '+name)
    return document


def source_hashes():
    """Exact static local Python import closure, including lazy imports, plus C++ sources."""
    pending = [Path(__file__).stem]
    found = {}
    while pending:
        module = pending.pop()
        relative = module.replace('.', '/')+'.py'
        if relative in found:
            continue
        path = BASE/relative
        if not path.is_file():
            continue
        data = path.read_bytes()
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
    """Reject untracked, staged or unstaged method/protocol/manifest changes only."""
    paths = [str((BASE/name).relative_to(ROOT)) for name in hashes]
    paths += [PROTOCOL, str(MANIFEST.relative_to(ROOT))]
    paths = sorted(set(paths))
    tracked = set(_git('ls-files', '-z', '--', *paths).decode().split('\0'))
    ensure(set(paths) <= tracked, 'method closure, protocol and manifest must all be tracked')
    for arguments in (('diff', '--quiet', '--'), ('diff', '--cached', '--quiet', '--')):
        completed = subprocess.run(['git', *arguments, *paths], cwd=ROOT,
                                   stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        ensure(completed.returncode == 0, 'method closure, protocol or manifest has uncommitted changes')
    commit = _git('rev-parse', 'HEAD').decode().strip()
    for name, digest in hashes.items():
        path = str((BASE/name).relative_to(ROOT))
        ensure(sha256(_git('show', commit+':'+path)).hexdigest() == digest,
               'method source differs from recorded HEAD: '+name)
    # A staged addition can be tracked without existing at HEAD.
    for path in (PROTOCOL, str(MANIFEST.relative_to(ROOT))):
        ensure(_git('show', commit+':'+path) == (ROOT/path).read_bytes(),
               'protocol or manifest differs from recorded HEAD')
    return commit


class Deadline(Exception):
    pass


def alarm_handler(signum, frame):
    raise Deadline('fixed checked-query deadline exceeded')


def _available(method, native):
    if method in NATIVE_SEARCH_METHODS:
        return native['search']['available']
    if method == 'native_brent':
        return native['brent']['available']
    return True


def timed_query(row, method, repetition, native):
    """Return a raw record and its optional complete result, with diagnostics untimed."""
    if not _available(method, native):
        return (dict(**row, method=method, repetition=repetition, status='unavailable',
                     search_seconds=None, verify_seconds=None, total_seconds=None,
                     failed_phase='setup', error='native dependency unavailable'), None)
    outcome, phase = None, 'search'
    search_seconds = verify_seconds = None
    accepted = False
    start = perf_counter()
    try:
        signal.setitimer(signal.ITIMER_REAL, TIMEOUT_SECONDS)
        outcome = search(row['n'], method)
        boundary = perf_counter()
        search_seconds = boundary-start
        phase = 'verify'
        accepted = positive_valid(row['n'], outcome)
        end = perf_counter()
        # The adjacent phase boundaries include all intervening query bookkeeping.
        verify_seconds = end-boundary
    except Exception as exc:
        end = perf_counter()
        if phase == 'search':
            search_seconds = end-start
        else:
            verify_seconds = end-start-search_seconds
        status = 'timeout' if isinstance(exc, Deadline) else 'error'
        error = f'{type(exc).__name__}: {exc}'
    else:
        if accepted:
            status, error = 'completed', None
        elif method == 'native_brent' and type(outcome) is dict and outcome.get('factor') is None:
            status, error = 'unresolved', 'bounded native search returned no proper factor'
        else:
            status, error = 'verification_failed', 'strict factor multiplication check rejected result'
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    total = search_seconds+(verify_seconds or 0.0)
    if total > TIMEOUT_SECONDS:
        status, error = 'timeout', 'native call or query exceeded fixed wall deadline'
    record = dict(**row, method=method, repetition=repetition, status=status,
                  search_seconds=search_seconds, verify_seconds=verify_seconds, total_seconds=total)
    if status != 'completed':
        record.update(failed_phase=phase, error=error)
    retained = None
    if type(outcome) is dict:
        try:
            exact = fingerprint(outcome)
            semantic = fingerprint(semantic_value(outcome))
            # Round-trip once outside the clock for immutable, JSON-exact saved evidence.
            retained = json.loads(json.dumps(outcome, sort_keys=True, separators=(',', ':')))
            record.update(result_sha256=exact, semantic_sha256=semantic, work=retained['work'])
            for key in ('factor', 'cofactor', 'reason'):
                if key in retained:
                    record[key] = retained[key]
        except Exception as exc:
            retained = None
            record.update(status='diagnostic_error', failed_phase='diagnostics',
                          error=f'{type(exc).__name__}: {exc}')
    return record, retained


def summarize(rows, inputs):
    ids = {row['n'] for row in inputs}
    raw = {method: {stage: [] for stage in STAGES} for method in METHODS}
    for method in METHODS:
        for repetition in range(REPETITIONS):
            selected = [row for row in rows if row['method'] == method
                        and row['repetition'] == repetition and row['n'] in ids]
            complete = (len(selected) == len(ids) and {row['n'] for row in selected} == ids
                        and all(row['status'] == 'completed' for row in selected))
            for stage in STAGES:
                raw[method][stage].append(sum(row[stage+'_seconds'] for row in selected)
                                          if complete else None)
    return dict(inputs=len(ids), raw_seconds=raw,
                median_seconds={method: {stage: median(values) if all(x is not None for x in values) else None
                                         for stage, values in stages.items()}
                                for method, stages in raw.items()})


def summarize_per_input(rows, inputs):
    results = []
    for source in inputs:
        methods = {}
        for method in METHODS:
            selected = [row for row in rows if row['method'] == method and row['n'] == source['n']]
            by_repetition = {row['repetition']: row for row in selected}
            complete = (len(selected) == REPETITIONS and set(by_repetition) == set(range(REPETITIONS))
                        and all(row['status'] == 'completed' for row in selected))
            statuses = [by_repetition[r]['status'] if r in by_repetition else 'not_recorded'
                        for r in range(REPETITIONS)]
            raw = {stage: [by_repetition[r][stage+'_seconds'] if r in by_repetition else None
                           for r in range(REPETITIONS)] for stage in STAGES}
            methods[method] = dict(statuses=statuses, raw_seconds=raw,
                                   median_seconds={stage: median(raw[stage]) if complete else None
                                                   for stage in STAGES})
        results.append(dict(**source, methods=methods))
    return results


def _setup(function):
    try:
        return dict(available=True, metadata=function())
    except Exception as exc:
        return dict(available=False, error=f'{type(exc).__name__}: {exc}')


def run(raw_path):
    check_manifest()
    inputs = cohort()
    hashes = source_hashes()
    commit = require_committed_sources(hashes)
    native = dict(search=_setup(native_setup), brent=_setup(brent_setup))
    previous = prior_timing_cohorts(commit)
    metadata = dict(schema_version=1, protocol=PROTOCOL, python=platform.python_version(),
                    platform=platform.platform(), methods=list(METHODS), repetitions=REPETITIONS,
                    timeout_seconds=TIMEOUT_SECONDS, planned_queries=len(inputs)*len(METHODS)*REPETITIONS,
                    cohort=inputs, native=native, native_metadata_sha256=fingerprint(native),
                    manifest_sha256=sha256(MANIFEST.read_bytes()).hexdigest(),
                    protocol_sha256=sha256((ROOT/PROTOCOL).read_bytes()).hexdigest(),
                    source_sha256=hashes, method_commit=commit, method_closure_clean=True,
                    prior_timing_sha256={name: item['sha256'] for name, item in previous.items()},
                    prior_cohort_evidence_sha256={name: digest for item in previous.values()
                                                 for name, digest in item['evidence'].items()},
                    prior_distinct_inputs=len(set().union(*(set(item['inputs']) for item in previous.values()))))
    records, signatures, semantics, outcomes = [], {}, {}, {}
    old_handler = signal.signal(signal.SIGALRM, alarm_handler)
    try:
        with Path(raw_path).open('x') as stream:
            for repetition in range(REPETITIONS):
                order = METHODS[repetition:]+METHODS[:repetition]
                for method in order:
                    for source in inputs:
                        record, outcome = timed_query(source, method, repetition, native)
                        if outcome is not None:
                            digest = record['result_sha256']
                            if digest in outcomes:
                                ensure(outcomes[digest] == outcome, 'result digest collision')
                            outcomes[digest] = outcome
                        if record['status'] == 'completed':
                            key = method, source['n']
                            digest = record['result_sha256']
                            if key in signatures and signatures[key] != digest:
                                record.update(status='nondeterministic', failed_phase='diagnostics',
                                              error='fixed result changed across repetitions')
                            else:
                                signatures[key] = digest
                            if method != 'native_brent':
                                semantic = record['semantic_sha256']
                                if source['n'] in semantics and semantics[source['n']] != semantic:
                                    record.update(status='semantic_mismatch', failed_phase='diagnostics',
                                                  error='algorithm paths differ beyond geometry counters')
                                else:
                                    semantics[source['n']] = semantic
                        records.append(record)
                        stream.write(json.dumps(record, sort_keys=True)+'\n')
                        stream.flush()
                    print(f'repetition {repetition+1}/{REPETITIONS}: {method} saved', flush=True)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, old_handler)
    # If concurrent changes happened, retain the raw run but do not publish a valid summary.
    ensure(source_hashes() == hashes, 'method closure changed during the frozen run; raw evidence retained')
    ensure(require_committed_sources(hashes) == commit,
           'method HEAD changed during the frozen run; raw evidence retained')
    ensure(sha256(MANIFEST.read_bytes()).hexdigest() == metadata['manifest_sha256']
           and sha256((ROOT/PROTOCOL).read_bytes()).hexdigest() == metadata['protocol_sha256'],
           'manifest/protocol changed during the frozen run; raw evidence retained')
    return dict(**metadata, raw_jsonl=Path(raw_path).name, queries=records, outcomes=outcomes,
                overall=summarize(records, inputs), per_input=summarize_per_input(records, inputs),
                strata={f'{size}_{family}': summarize(records, [row for row in inputs
                          if row['size'] == size and row['family'] == family])
                        for size in SIZES for family in ('balanced', 'unbalanced')})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--raw-output', type=Path)
    parser.add_argument('--check-manifest', action='store_true')
    arguments = parser.parse_args()
    ensure(not arguments.output.exists(), 'refusing to overwrite artifact')
    if arguments.check_manifest:
        result = check_manifest()
    else:
        raw = arguments.raw_output or arguments.output.with_suffix('.raw.jsonl')
        ensure(raw.resolve() != arguments.output.resolve(), 'summary and raw paths must differ')
        ensure(not raw.exists(), 'refusing to overwrite raw evidence')
        result = run(raw)
    with arguments.output.open('x') as stream:
        json.dump(result, stream, sort_keys=True, indent=2)
        stream.write('\n')


if __name__ == '__main__':
    main()
