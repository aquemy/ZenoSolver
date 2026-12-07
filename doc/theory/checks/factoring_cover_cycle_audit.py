"""Post-run supplement for two immutable development cover experiments.

The manifest was captured AFTER both runs. It records a complete static local
Python import closure and attests, at capture time, that pre-existing closure
files matched the named base commit. It is not a prospective timing freeze.
Normal auditing needs no Git and makes no new timing measurements. Exact cover
replay and complete incumbent replay include all negative outcomes.
"""
import argparse
import ast
from copy import deepcopy
import hashlib
import json
from math import isfinite
from pathlib import Path
from statistics import median

BASE = Path(__file__).resolve().parent
REPO = BASE.parents[2]
BASE_COMMIT = '73f0377b6e235421f5ef8cd7b8c067d6674ab4a7'
ENTRYPOINTS = ('factoring_global_cover_experiment.py',
               'factoring_global_cover_fast_experiment.py')
PROTOCOLS = ('../factoring-global-cover-protocol.md',
             '../factoring-global-cover-fast-protocol.md')
RESULTS = ('factoring_global_cover_results.json',
           'factoring_global_cover_fast_experiment_results.json')
MANIFEST = BASE / 'factoring_cover_cycle_manifest.json'
AUDITOR = 'factoring_cover_cycle_audit.py'
ORIGINAL_SOURCE_KEYS = (
    ('factoring_global_cover.py', 'factoring_global_cover_controls.py',
     'factoring_global_cover_experiment.py', 'factoring_screened_search.py',
     'factoring_form_compression.py', 'factoring_global_batching.py',
     'factoring_sparse_search.py', 'factoring_symbolic.py',
     'factoring_line_peeling.py', 'factoring_width_closure.py', PROTOCOLS[0]),
    ('factoring_global_cover.py', 'factoring_global_cover_fast.py',
     'factoring_global_cover_fast_controls.py', ENTRYPOINTS[1],
     'factoring_screened_search.py', 'factoring_form_compression.py',
     'factoring_global_batching.py', 'factoring_sparse_search.py',
     'factoring_symbolic.py', 'factoring_line_peeling.py',
     'factoring_width_closure.py', PROTOCOLS[1]),
)
METHODS = (('coarse', 'coalesced', 'exact', 'reach'),
           ('reach', 'fast_fixed', 'fast_adaptive', 'coalesced'))
DATA_KEYS = {'schema_version', 'seed', 'repetitions', 'python', 'platform',
             'status', 'rows', 'source_sha256', 'summary'}
ROW_KEYS = {'id', 'bits', 'n', 'records', 'construction_seconds',
            'baseline_complete_seconds', 'baseline_factor', 'baseline_reason'}
MANIFEST_KEYS = {'schema_version', 'kind', 'captured_after_runs', 'scope',
                 'base_commit', 'entrypoints', 'source_sha256',
                 'protocol_sha256', 'data_sha256', 'auditor_sha256',
                 'base_commit_verification'}


def require(test, message='audit condition failed'):
    if not test:
        raise ValueError(message)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False)


def same(left, right):
    return canonical(left) == canonical(right)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def unique_object(items):
    result = {}
    for key, value in items:
        require(key not in result, 'duplicate JSON key: '+key)
        result[key] = value
    return result


def read_json(path):
    return json.loads(path.read_text(), object_pairs_hook=unique_object)


def local_module_paths(parts):
    """Resolve ordinary local modules/packages, including package initializers."""
    paths = []
    for i in range(1, len(parts)+1):
        package = BASE.joinpath(*parts[:i], '__init__.py')
        if package.is_file():
            paths.append(package.relative_to(BASE).as_posix())
    module = BASE.joinpath(*parts).with_suffix('.py') if parts else None
    if module is not None and module.is_file():
        paths.append(module.relative_to(BASE).as_posix())
    return paths


def import_closure():
    """All syntactic local imports, including imports inside functions/branches."""
    todo, found = list(ENTRYPOINTS), set()
    while todo:
        name = todo.pop()
        if name in found:
            continue
        found.add(name)
        relative = Path(name)
        package = list(relative.parent.parts)
        for node in ast.walk(ast.parse((BASE/name).read_text(), filename=name)):
            targets = []
            if isinstance(node, ast.Import):
                targets = [alias.name.split('.') for alias in node.names]
            elif isinstance(node, ast.ImportFrom):
                prefix = package[:len(package)-node.level+1] if node.level else []
                require(not node.level or node.level <= len(package)+1,
                        'relative import leaves source root')
                parts = prefix+(node.module.split('.') if node.module else [])
                targets = [parts]+[parts+[alias.name] for alias in node.names
                                   if alias.name != '*']
            for parts in targets:
                todo.extend(local_module_paths(parts))
    return sorted(found)


def source_hashes():
    return {p: digest(BASE/p) for p in import_closure()}


def hash_mapping(names):
    return {p: digest(BASE/p) for p in names}


def capture():
    """Git is used only here, never by audit(). No tracked file is changed."""
    import subprocess
    def git(*args):
        return subprocess.check_output(['git', '-C', str(REPO), *args])
    commit = git('rev-parse', BASE_COMMIT+'^{commit}').decode().strip()
    require(commit == BASE_COMMIT, 'unexpected base commit')
    paths = set(git('ls-tree', '-r', '--name-only', commit).decode().splitlines())
    hashes, verified, absent = source_hashes(), {}, []
    for name, current in hashes.items():
        relative = (BASE/name).relative_to(REPO).as_posix()
        if relative not in paths:
            absent.append(name)
            continue
        original = hashlib.sha256(git('show', commit+':'+relative)).hexdigest()
        require(original == current, 'pre-existing dependency changed: '+name)
        verified[name] = original
    return dict(schema_version=1, kind='post_run_cover_cycle_provenance',
                captured_after_runs=True,
                scope='post-run source and saved-evidence supplement; not a prospective timing freeze',
                base_commit=commit, entrypoints=list(ENTRYPOINTS),
                source_sha256=hashes, protocol_sha256=hash_mapping(PROTOCOLS),
                data_sha256=hash_mapping(RESULTS), auditor_sha256=digest(BASE/AUDITOR),
                base_commit_verification=dict(verified_sha256=verified,
                                              absent_from_base=absent,
                                              verified_at_capture_only=True))


def validate_manifest(manifest):
    require(type(manifest) is dict and set(manifest) == MANIFEST_KEYS,
            'wrong manifest key set')
    require(type(manifest['schema_version']) is int and manifest['schema_version'] == 1)
    require(manifest['kind'] == 'post_run_cover_cycle_provenance')
    require(manifest['captured_after_runs'] is True)
    require(manifest['scope'] == 'post-run source and saved-evidence supplement; not a prospective timing freeze')
    require(manifest['base_commit'] == BASE_COMMIT)
    require(manifest['entrypoints'] == list(ENTRYPOINTS))
    require(manifest['source_sha256'] == source_hashes(), 'source closure or hash mismatch')
    require(manifest['protocol_sha256'] == hash_mapping(PROTOCOLS), 'protocol key/hash mismatch')
    require(manifest['data_sha256'] == hash_mapping(RESULTS), 'saved data key/hash mismatch')
    require(manifest['auditor_sha256'] == digest(BASE/AUDITOR), 'changed supplemental auditor')
    verification = manifest['base_commit_verification']
    require(type(verification) is dict and set(verification) == {
        'verified_sha256', 'absent_from_base', 'verified_at_capture_only'})
    require(verification['verified_at_capture_only'] is True)
    verified, absent = verification['verified_sha256'], verification['absent_from_base']
    require(type(verified) is dict and type(absent) is list)
    require(absent == sorted(set(absent)) and not set(verified).intersection(absent))
    require(set(verified).union(absent) == set(manifest['source_sha256']),
            'base verification does not partition the complete closure')
    require(all(manifest['source_sha256'][p] == h for p, h in verified.items()),
            'base attestation contradicts current source hashes')


def validate_data(data, index, cohort):
    require(type(data) is dict and set(data) == DATA_KEYS, 'wrong data keys')
    require(type(data['schema_version']) is int and data['schema_version'] == 1)
    require(type(data['seed']) is int and data['seed'] == 2026120401+index)
    require(type(data['repetitions']) is int and data['repetitions'] == 3)
    require(data['status'] == ('development_only', 'development_followup_only')[index])
    require(type(data['python']) is str and type(data['platform']) is str)
    require(type(data['rows']) is list and len(data['rows']) == len(cohort))
    require(set(data['source_sha256']) == set(ORIGINAL_SOURCE_KEYS[index]),
            'wrong original source map key set')
    require(data['source_sha256'] == hash_mapping(ORIGINAL_SOURCE_KEYS[index]),
            'changed originally pinned source')
    for row, item in zip(data['rows'], cohort):
        require(type(row) is dict and set(row) == ROW_KEYS, 'wrong row keys')
        require(same({k: row[k] for k in ('id', 'bits', 'n')}, item),
                'cohort identity/order mismatch')
        require(type(row['records']) is dict and set(row['records']) == set(METHODS[index]))
        require(type(row['construction_seconds']) is dict and
                set(row['construction_seconds']) == set(METHODS[index]))
        for values in list(row['construction_seconds'].values())+[row['baseline_complete_seconds']]:
            require(type(values) is list and len(values) == 3 and all(
                type(v) in (int, float) and isfinite(v) and v > 0 for v in values),
                'invalid timing sample')
        divisor = row['baseline_factor']
        require(divisor is None or type(divisor) is int and
                1 < divisor < row['n'] and row['n'] % divisor == 0,
                'invalid saved factor')
        require(type(row['baseline_reason']) is str)
    return True


def first_summary(rows):
    out = {}
    for method in METHODS[0]:
        out[method] = dict(
            proxy_total=sum(r['records'][method]['proxy'] for r in rows),
            median_construction_workload=sum(median(r['construction_seconds'][method]) for r in rows),
            proxy_wins_over_coarse=sum(r['records'][method]['proxy'] < r['records']['coarse']['proxy'] for r in rows),
            construction_faster_than_complete=sum(median(r['construction_seconds'][method]) < median(r['baseline_complete_seconds']) for r in rows),
            direction_evaluations=sum(r['records'][method]['work']['oracle'].get('direction_evaluations', 0) for r in rows))
    out['baseline_complete_workload'] = sum(median(r['baseline_complete_seconds']) for r in rows)
    return out


def corruption_checks(data, cohort):
    """Exercise structural checks without re-running any solver or timing."""
    checks = []
    def rejected(label, mutate):
        copy = deepcopy(data)
        mutate(copy)
        try:
            validate_data(copy, 0, cohort)
        except (ValueError, TypeError, KeyError):
            checks.append(label)
        else:
            raise ValueError('corruption accepted: '+label)
    rejected('dropped_row', lambda d: d['rows'].pop())
    rejected('duplicate_row', lambda d: d['rows'].__setitem__(1, deepcopy(d['rows'][0])))
    rejected('reordered_rows', lambda d: d['rows'].reverse())
    rejected('boolean_time', lambda d: d['rows'][0]['baseline_complete_seconds'].__setitem__(0, True))
    rejected('negative_time', lambda d: d['rows'][0]['baseline_complete_seconds'].__setitem__(0, -1))
    rejected('nonfinite_time', lambda d: d['rows'][0]['baseline_complete_seconds'].__setitem__(0, float('inf')))
    rejected('changed_factor', lambda d: d['rows'][0].__setitem__('baseline_factor', 1))
    rejected('missing_source', lambda d: d['source_sha256'].pop(next(iter(d['source_sha256']))))
    rejected('changed_source', lambda d: d['source_sha256'].__setitem__('factoring_global_cover.py', '0'*64))
    rejected('extra_method', lambda d: d['rows'][0]['records'].__setitem__('extra', {}))
    return checks


def audit(manifest_path):
    manifest = read_json(manifest_path)
    validate_manifest(manifest)
    # Only import measured code after the complete current source closure is checked.
    import factoring_global_cover_experiment as first
    import factoring_global_cover_fast_experiment as second
    from factoring_screened_search import factor, verify_result
    modules = (first, second)
    datasets = [read_json(BASE/p) for p in RESULTS]
    for i, (data, module) in enumerate(zip(datasets, modules)):
        validate_data(data, i, module.cohort())
    checks = corruption_checks(datasets[0], first.cohort())
    require(same(datasets[0]['summary'], first_summary(datasets[0]['rows'])), 'wrong first summary')
    require(same(datasets[1]['summary'], second.aggregate(datasets[1]['rows'])), 'wrong second summary')
    require(all(r['records']['exact']['proxy'] <= r['records']['coarse']['proxy']
                for r in datasets[0]['rows']))
    # Existing replay validates every generated record plus its independent cover checker.
    first_replay = first.replay(BASE/RESULTS[0])
    second_replay = second.audit(BASE/RESULTS[1])
    outcomes = []
    for i, data in enumerate(datasets):
        for row in data['rows']:
            outcome = factor(row['n'])
            require(verify_result(row['n'], outcome), 'incumbent failed independent verification')
            require(same(outcome['factor'], row['baseline_factor']) and
                    outcome['reason'] == row['baseline_reason'],
                    'incumbent differs from saved factor/reason')
            outcomes.append(dict(dataset=RESULTS[i], n=row['n'], factor=outcome['factor'],
                                 reason=outcome['reason'],
                                 result_sha256=hashlib.sha256(canonical(outcome).encode()).hexdigest()))
    return dict(schema_version=1, status='passed', captured_after_runs=True,
                manifest_sha256=digest(manifest_path), source_files=len(manifest['source_sha256']),
                base_commit=BASE_COMMIT,
                base_files_verified_at_capture=len(manifest['base_commit_verification']['verified_sha256']),
                new_source_files=len(manifest['base_commit_verification']['absent_from_base']),
                protocols_checked=len(PROTOCOLS), saved_datasets_checked=len(RESULTS),
                cover_records_replayed=first_replay['records']+second_replay['replayed_records'],
                incumbents_replayed=len(outcomes),
                positive_incumbents=sum(r['factor'] is not None for r in outcomes),
                negative_incumbents=sum(r['factor'] is None for r in outcomes),
                incumbent_outcomes=outcomes, corruption_checks=checks,
                limitations=[
                    'Post-run capture supplements incomplete original source maps; it cannot establish a prospective freeze.',
                    'Base Git history was checked at capture only; ordinary audit uses the recorded attestation without Git.',
                    'Saved timing samples are checked, not remeasured; no wall-time claim is independently reproduced.',
                    'Saved incumbent records retain factor and reason only; full replay outcomes are newly fingerprinted here.'])


def write_once(path, value):
    with path.open('x') as stream:
        stream.write(json.dumps(value, indent=2, sort_keys=True, allow_nan=False)+'\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--capture', action='store_true', help='create post-run manifest once; requires Git')
    parser.add_argument('--manifest', type=Path, default=MANIFEST)
    parser.add_argument('--output', type=Path, help='write deterministic audit report once')
    args = parser.parse_args()
    require(not args.capture or not args.manifest.exists(), 'refusing to overwrite manifest')
    require(args.output is None or not args.output.exists(), 'refusing to overwrite report')
    if args.capture:
        write_once(args.manifest, capture())
    report = audit(args.manifest)
    if args.output:
        write_once(args.output, report)
    print(json.dumps(report, sort_keys=True, allow_nan=False))
