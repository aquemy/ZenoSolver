"""Independent saved-record audit of the complete CF/native gate.

No factor search, backend setup, benchmark or timing is performed. Stored
negative certificates and stored positive preparations are checked outside the
original clocks. Default validation uses historical Git blobs. --skip-git checks
recorded files in an archive but cannot establish the historical artifact census.
--check-runtime additionally hashes the original host's recorded native files;
it does not load those libraries or claim a cross-platform runtime replay.
"""
import argparse
import ast
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
from math import isfinite, isqrt
from pathlib import Path
import re
from statistics import median
import subprocess

BASE = Path(__file__).resolve().parent
ROOT = BASE.parents[2]
PROTOCOL = 'doc/theory/factoring-fine-cover-native-protocol.md'
MANIFEST = 'doc/theory/checks/factoring_fine_cover_native_manifest.json'
SEED = 'zenosolver-cf-native-v1-2026-12-04'
METHODS = ('cf_raw', 'cf_coalesced', 'coarse_native', 'coarse_coalesced', 'flint_brent')
DIAGNOSTICS = ('cf_raw_zero_prep', 'cf_coalesced_zero_prep')
ALL_METHODS = METHODS + DIAGNOSTICS
SIZES = (24, 28, 32, 36, 40, 44)
STAGES = ('search', 'verify', 'total')
REPETITIONS, DEADLINE = 5, 30
STATUSES = frozenset(('completed', 'unavailable', 'preparation_error', 'timeout',
                      'error', 'unresolved', 'verification_failed', 'diagnostic_error',
                      'nondeterministic'))
NATIVE_FILES = ('factoring_common.hpp', 'factoring_geometry.hpp',
                'factoring_kernel.hpp', 'factoring_native.cpp')
META_KEYS = frozenset(('schema_version', 'protocol', 'python', 'platform', 'methods',
    'diagnostics', 'repetitions', 'timeout_seconds', 'planned_complete_queries',
    'planned_diagnostic_queries', 'cohort', 'native', 'native_metadata_sha256',
    'dependency_sha256', 'manifest_sha256', 'protocol_sha256', 'source_sha256',
    'method_commit', 'method_closure_clean', 'prior_artifacts', 'prior_inputs_sha256',
    'prior_distinct_inputs'))
RESULT_KEYS = frozenset(('raw_jsonl', 'outcome_jsonl', 'freeze_json', 'freeze_sha256',
    'queries', 'outcomes', 'diagnostic_preparations', 'overall',
    'optimistic_diagnostics', 'per_input', 'strata'))
LABELS = ('size', 'family', 'sample', 'n')


def need(condition, message):
    if not condition:
        raise ValueError(message)


def fingerprint(value):
    return sha256(json.dumps(value, sort_keys=True, separators=(',', ':'),
                             allow_nan=False).encode()).hexdigest()


def same(first, second):
    # Python equality alone accepts True in place of 1 and False in place of 0.
    return fingerprint(first) == fingerprint(second)


def digest(value):
    return type(value) is str and re.fullmatch('[0-9a-f]{64}', value) is not None


def strict_json(data):
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, 'duplicate JSON object key: '+key)
            result[key] = value
        return result
    def constant(value):
        raise ValueError('nonfinite JSON constant: '+value)
    return json.loads(data, object_pairs_hook=pairs, parse_constant=constant)


def json_lines(path):
    data = path.read_bytes()
    need(data.endswith(b'\n') or not data, 'journal has an unfinished final line')
    need(all(line.strip() for line in data.splitlines()), 'journal contains an empty row')
    return [strict_json(line) for line in data.splitlines()]


def prime(n):
    if n == 2:
        return True
    if n < 2 or n % 2 == 0:
        return False
    return all(n % divisor for divisor in range(3, isqrt(n)+1, 2))


def regenerated_manifest():
    counter = 0
    def draw(bits):
        nonlocal counter
        while True:
            block = sha256((SEED+':'+str(counter)).encode('ascii')).digest()
            counter += 1
            value = int.from_bytes(block, 'big') % (1 << bits)
            value |= (1 << (bits-1)) | 1
            if prime(value):
                return value
    rows, seen = [], set()
    for size in SIZES:
        for family in ('balanced', 'unbalanced'):
            bits = size//(2 if family == 'balanced' else 4)
            for sample in range(2):
                while True:
                    p, q = draw(bits), draw(size-bits)
                    number = p*q
                    if p != q and number.bit_length() == size and number not in seen:
                        break
                seen.add(number)
                rows.append(dict(size=size, family=family, sample=sample, n=number,
                                 p=min(p, q), q=max(p, q)))
    return dict(schema_version=1, seed=SEED, sizes=list(SIZES), samples_per_family=2,
                candidates_drawn=counter, rows=rows)


def source_closure():
    """Traverse imports and native quoted includes without importing the driver."""
    pending = ['factoring_fine_cover_native_comparison.py', 'native/factoring_native.cpp']
    found = {}
    while pending:
        name = pending.pop()
        if name in found:
            continue
        path = BASE/name
        need(path.resolve().is_relative_to(BASE.resolve()), 'source escapes checks directory')
        if not path.is_file():
            continue
        data = path.read_bytes()
        found[name] = sha256(data).hexdigest()
        if path.suffix == '.py':
            for node in ast.walk(ast.parse(data)):
                if isinstance(node, ast.Import):
                    pending.extend(item.name.replace('.', '/')+'.py' for item in node.names)
                elif isinstance(node, ast.ImportFrom) and node.module:
                    need(node.level == 0, 'relative local import requires an explicit audit rule')
                    pending.append(node.module.replace('.', '/')+'.py')
        else:
            for include in re.findall(rb'^\s*#\s*include\s*"([^"\n]+)"', data, re.M):
                pending.append(str((path.parent/include.decode()).relative_to(BASE)))
    return dict(sorted(found.items()))


def git(*arguments):
    return subprocess.check_output(['git', *arguments], cwd=ROOT)


def blob(commit, name, use_git):
    path = ROOT/name
    need(path.resolve().is_relative_to(ROOT.resolve()), 'historical path escapes repository')
    return git('show', commit+':'+name) if use_git else path.read_bytes()


def named_inputs(value):
    values, pending = set(), [value]
    while pending:
        item = pending.pop()
        if type(item) is list:
            pending.extend(item)
        elif type(item) is dict:
            for key, child in item.items():
                if key.lower() in ('n', 'number'):
                    number = None
                    if type(child) is int:
                        number = child
                    elif type(child) is str and re.fullmatch('[0-9]+', child):
                        number = int(child)
                    if number is not None and number >= 2:
                        values.add(number)
                if (key == 'panel' and type(child) is list and len(child) == 8
                        and type(child[0]) is int):
                    values.add(child[0])
                pending.append(child)
    return values


def verify_provenance(doc, frozen, use_git):
    need(set(frozen) == META_KEYS and set(doc) == META_KEYS | RESULT_KEYS,
         'metadata/result key set changed')
    need(same({key: doc[key] for key in META_KEYS}, frozen), 'run metadata differs from prospective freeze')
    need(type(doc['schema_version']) is int and doc['schema_version'] == 1,
         'unsupported result schema')
    need(doc['protocol'] == PROTOCOL and doc['method_closure_clean'] is True,
         'protocol path or clean-freeze declaration changed')
    need(type(doc['python']) is str and doc['python'] and type(doc['platform']) is str,
         'missing runtime identity')
    commit = doc['method_commit']
    need(type(commit) is str and re.fullmatch('[0-9a-f]{40}', commit), 'invalid method commit')
    closure = source_closure()
    need(same(doc['source_sha256'], closure), 'source closure changed or is incomplete')
    need(all(digest(value) for value in closure.values()), 'invalid source digest')
    for name, expected in closure.items():
        if use_git:
            relative = str((BASE/name).relative_to(ROOT))
            need(sha256(blob(commit, relative, True)).hexdigest() == expected,
                 'source absent or different at method commit: '+name)
    for name, key in ((PROTOCOL, 'protocol_sha256'), (MANIFEST, 'manifest_sha256')):
        need(digest(doc[key]) and sha256((ROOT/name).read_bytes()).hexdigest() == doc[key],
             'current protocol/manifest changed: '+name)
        if use_git:
            need(sha256(blob(commit, name, True)).hexdigest() == doc[key],
                 'protocol/manifest differs from method commit')
    manifest = regenerated_manifest()
    need(same(strict_json((ROOT/MANIFEST).read_bytes()), manifest),
         'manifest differs from independent generation/primality checks')
    inputs = [{key: row[key] for key in LABELS} for row in manifest['rows']]
    need(same(inputs, doc['cohort']) and len({row['n'] for row in inputs}) == 24,
         'cohort changed or contains duplicates')
    prior = doc['prior_artifacts']
    need(type(prior) is dict and prior, 'missing historical artifact census')
    def eligible(name):
        path = Path(name)
        return (name.startswith('doc/theory/checks/') and path.suffix == '.json'
                and path.name.startswith('factoring_')
                and not path.name.startswith('factoring_fine_cover_native_'))
    need(all(eligible(name) for name in prior), 'unexpected historical artifact path')
    if use_git:
        names = git('ls-tree', '-r', '-z', '--name-only', commit, '--',
                    'doc/theory/checks').decode().split('\0')
        need(set(prior) == {name for name in names if eligible(name)},
             'historical artifact census omitted or added a file')
    previous = set()
    for name, record in prior.items():
        data = blob(commit, name, use_git)
        found = named_inputs(strict_json(data))
        expected = dict(sha256=sha256(data).hexdigest(), labelled_inputs=len(found))
        need(same(record, expected), 'historical artifact hash/count changed: '+name)
        previous.update(found)
    need(type(doc['prior_distinct_inputs']) is int and doc['prior_distinct_inputs'] == len(previous)
         and doc['prior_inputs_sha256'] == fingerprint(sorted(previous)),
         'historical input digest/count changed')
    need(not previous.intersection(row['n'] for row in inputs), 'cohort overlaps previous labelled input')
    return inputs, dict(source_files=len(closure), historical_artifacts=len(prior),
                        historical_inputs=len(previous), historical_commit_checked=use_git,
                        historical_artifact_census_checked=use_git,
                        source_closure_sha256=fingerprint(closure),
                        prior_inputs_sha256=fingerprint(sorted(previous)))


def verify_backends(doc, check_runtime):
    native = doc['native']
    need(type(native) is dict and set(native) == {'search', 'brent'}
         and doc['native_metadata_sha256'] == fingerprint(native), 'backend metadata fingerprint changed')
    expected = {}
    def add(path, value):
        need(type(path) is str and Path(path).is_absolute() and digest(value), 'invalid dependency entry')
        need(path not in expected or expected[path] == value, 'conflicting dependency digests')
        expected[path] = value
    for backend, entry in native.items():
        need(type(entry) is dict and type(entry.get('available')) is bool, 'invalid backend availability')
        if not entry['available']:
            need(type(entry.get('error')) is str and entry['error'], 'missing dependency error')
            continue
        meta = entry['metadata']
        path = meta['library_path']
        if backend == 'search':
            build, runtime = meta['build'], meta['runtime']
            need(same({key: runtime[key] for key in ('abi_version', 'ulong_bits', 'gmp')},
                      dict(abi_version=1, ulong_bits=64, gmp='6.3.0')), 'native arithmetic ABI changed')
            need(type(build['schema_version']) is int and build['schema_version'] == 1,
                 'native build schema changed')
            need(same(build['source_sha256'], {name: doc['source_sha256']['native/'+name]
                                             for name in NATIVE_FILES}), 'native build sources differ')
            command = build['command']
            need(type(command) is list and all(type(token) is str for token in command)
                 and len(command) >= 11 and command[1:6] == ['-std=c++17', '-O3', '-DNDEBUG', '-fPIC', '-shared']
                 and Path(command[6]).name == 'factoring_native.cpp'
                 and command[7:9] == ['-o', path] and '-lgmpxx' in command and '-lgmp' in command
                 and not any(token.startswith(('-march', '-mtune', '-mcpu')) for token in command),
                 'native compiler policy changed')
            need(type(build['compiler']) is str and build['compiler'], 'missing compiler identity')
            need(set(build['headers']) == {'gmp.h', 'gmpxx.h'}
                 and len(build['dependencies']) >= 2, 'missing GMP header/library provenance')
            add(path, build['library_sha256'])
            # The frozen build helper writes this exact sidecar serialization.
            sidecar = (json.dumps(build, sort_keys=True, indent=2)+'\n').encode()
            add(path+'.json', sha256(sidecar).hexdigest())
            for item in list(build['headers'].values())+build['dependencies']:
                add(item['path'], item['sha256'])
        else:
            contract = dict(library_version='3.3.1', api='n_factor_pollard_brent', adapter_version=1,
                            max_tries=8, max_iters=2**20, seeds=[1234567, 89101112], word_bits=64)
            need(same({key: meta[key] for key in contract}, contract), 'FLINT bounded-search policy changed')
            add(path, meta['library_sha256'])
            for item in meta['dependencies']:
                need(type(item['name']) is str and Path(item['name']).name == item['name'],
                     'invalid FLINT dependency filename')
                add(str(Path(path).parent/item['name']), item['sha256'])
            need(any(item['sha256'] == meta['library_sha256'] for item in meta['dependencies']),
                 'FLINT dependency inventory omits loaded library')
            origin = meta['build_origin']
            need(type(origin) is dict and type(origin.get('installation')) is str,
                 'missing FLINT build origin')
            if origin.get('package') == 'python-flint':
                need(origin.get('version') == '0.8.0' and all(digest(origin.get(key)) for key in
                     ('metadata_sha256', 'record_sha256', 'wheel_metadata_sha256')),
                     'FLINT wheel provenance changed')
    need(same(doc['dependency_sha256'], dict(sorted(expected.items()))),
         'dependency map omitted, added or changed a pinned file')
    if check_runtime:
        for path, expected_hash in expected.items():
            need(sha256(Path(path).read_bytes()).hexdigest() == expected_hash,
                 'recorded host dependency changed: '+path)
    return dict(availability={key: value['available'] for key, value in native.items()},
                metadata_sha256=fingerprint(native), dependency_files=len(expected),
                original_host_files_checked=check_runtime)


def expected_order(inputs):
    return [(repetition, method, row) for repetition in range(REPETITIONS)
            for method in (METHODS[repetition:]+METHODS[:repetition]
                           +DIAGNOSTICS[repetition % 2:]+DIAGNOSTICS[:repetition % 2])
            for row in inputs]


def validate_rows(doc, rows, inputs):
    need(same(doc['queries'], rows), 'raw journal differs from summary queries')
    need(same(doc['methods'], list(METHODS)) and same(doc['diagnostics'], list(DIAGNOSTICS))
         and type(doc['repetitions']) is int and doc['repetitions'] == REPETITIONS
         and type(doc['timeout_seconds']) is int and doc['timeout_seconds'] == DEADLINE
         and type(doc['planned_complete_queries']) is int and doc['planned_complete_queries'] == 600
         and type(doc['planned_diagnostic_queries']) is int and doc['planned_diagnostic_queries'] == 240,
         'fixed method census or budget changed')
    expected = expected_order(inputs)
    need(len(rows) == len(expected) == 840, 'incomplete or duplicated query census')
    outcomes = doc['outcomes']
    need(type(outcomes) is dict, 'missing retained outcome dictionary')
    for key, outcome in outcomes.items():
        need(digest(key) and type(outcome) is dict and fingerprint(outcome) == key,
             'retained outcome hash changed')
    referenced, first_seen, repeated = set(), [], {}
    for index, (row, (repetition, method, source)) in enumerate(zip(rows, expected)):
        need(type(row) is dict and same({key: row[key] for key in LABELS}, source)
             and type(row['repetition']) is int and row['repetition'] == repetition
             and row['method'] == method, 'query order/identity changed at row '+str(index))
        group = 'optimistic_diagnostic' if method in DIAGNOSTICS else 'complete'
        need(row['comparison_group'] == group, 'diagnostic mixed into complete query group')
        status = row['status']
        need(status in STATUSES, 'unknown query status')
        available = doc['native']['brent' if method == 'flint_brent' else 'search']['available']
        if status in ('unavailable', 'preparation_error'):
            need(all(row[stage+'_seconds'] is None for stage in STAGES), 'unmeasured failure has timing')
            need(status == 'unavailable' and not available or
                 status == 'preparation_error' and available and method in DIAGNOSTICS,
                 'unavailable/preparation failure contradicts method setup')
        else:
            need(available, 'query ran despite unavailable backend')
            for stage in ('search', 'total'):
                value = row[stage+'_seconds']
                need(type(value) is float and isfinite(value) and value > 0, 'invalid positive query duration')
            value = row['verify_seconds']
            need(value is None or type(value) is float and isfinite(value) and value > 0,
                 'invalid verification duration')
            need(row['total_seconds'] == row['search_seconds']+(value or 0.0), 'stage times do not reconcile')
            if status == 'completed':
                need(value is not None and row['total_seconds'] <= DEADLINE, 'completed query exceeds budget')
            if row['total_seconds'] > DEADLINE:
                need(status in ('timeout', 'diagnostic_error'), 'late native return was not a timeout')
        if status == 'completed':
            need('failed_phase' not in row and 'error' not in row, 'completed row has failure diagnostics')
        else:
            need(type(row.get('failed_phase')) is str and type(row.get('error')) is str
                 and row['error'], 'failure lacks retained diagnostics')
        key = row.get('result_sha256')
        if key is None:
            need(status not in ('completed', 'nondeterministic', 'unresolved'),
                 'returned outcome omitted')
            continue
        need(key in outcomes, 'query references absent outcome')
        outcome = outcomes[key]
        if key not in referenced:
            first_seen.append(dict(result_sha256=key, outcome=outcome))
        referenced.add(key)
        if type(outcome.get('work')) is dict:
            need('work' in row and same(row['work'], outcome['work']), 'work projection changed')
            for field in ('factor', 'cofactor', 'reason'):
                need((field in row) == (field in outcome)
                     and (field not in outcome or same(row[field], outcome[field])),
                     'returned outcome projection changed: '+field)
        else:
            need(status == 'diagnostic_error' and row.get('failed_phase') == 'serialization',
                 'malformed outcome was not retained as a diagnostic failure')
        normalized = method.removesuffix('_zero_prep'), source['n']
        if status == 'completed':
            need(normalized not in repeated or repeated[normalized] == key,
                 'unstable repeated/diagnostic outcome labelled completed')
            repeated[normalized] = key
        elif status == 'nondeterministic':
            need(normalized in repeated and repeated[normalized] != key,
                 'nondeterminism status has no preceding conflicting outcome')
        if status == 'unresolved':
            need(method == 'flint_brent' and outcome.get('factor') is None,
                 'unresolved status contradicts bounded FLINT outcome')
    need(referenced == set(outcomes), 'unreferenced or omitted retained outcome')
    return first_seen


def proper(n, result):
    factor, cofactor = result.get('factor'), result.get('cofactor')
    return (type(factor) is int and type(cofactor) is int and 1 < factor < n
            and 1 < cofactor < n and factor*cofactor == n and n % factor == 0)


def verify_outcomes(doc, rows):
    # Imports happen only after source closure and historical provenance checks.
    from factoring_fine_cover_native_search import verify_prepared, verify_result as verify_cf
    from factoring_screened_search import verify_result as verify_coarse
    cache, structural, counts = {}, set(), Counter()
    for row in rows:
        key = row.get('result_sha256')
        if key is None:
            continue
        result, n, method = doc['outcomes'][key], row['n'], row['method']
        identity = key, n, method.removesuffix('_zero_prep')
        if identity not in cache:
            valid_identity = type(result.get('n')) is int and result['n'] == n
            positive = valid_identity and proper(n, result)
            negative = False
            if valid_identity and result.get('factor') is None and method != 'flint_brent':
                negative = verify_coarse(n, result) if method == 'coarse_native' else verify_cf(n, result)
                counts['negative_certificate_checks'] += 1
            if positive and method == 'coarse_native':
                need(verify_coarse(n, result), 'native positive result checker rejected a valid factor')
            cache[identity] = positive or negative
            counts['unique_outcomes_checked'] += 1
            counts['proper_factor_outcomes'] += positive
            counts['accepted_negative_outcomes'] += negative
        accepted = cache[identity]
        if row['status'] in ('completed', 'nondeterministic'):
            need(accepted, 'completed/nondeterministic outcome is mathematically invalid')
            # Every frozen input has two independently verified distinct prime labels.
            need(proper(n, result), 'semiprime cohort returned an accepted negative certificate')
        if row['status'] == 'verification_failed':
            need(not accepted, 'verification failure contradicts independent result check')
        if (proper(n, result) and method != 'flint_brent'
                and method != 'coarse_native' and key not in structural):
            need(result.get('policy') == method.removesuffix('_zero_prep')
                 and verify_prepared(n, result.get('prepared')), 'stored positive preparation is invalid')
            structural.add(key)
    counts['positive_preparation_checks'] = len(structural)
    return dict(sorted(counts.items()))


def workload(rows, inputs, methods):
    selected_numbers = {row['n'] for row in inputs}
    totals = {method: {stage: [] for stage in STAGES} for method in methods}
    for method in methods:
        for repetition in range(REPETITIONS):
            subset = [row for row in rows if row['method'] == method and row['repetition'] == repetition
                      and row['n'] in selected_numbers]
            complete = (len(subset) == len(selected_numbers)
                        and {row['n'] for row in subset} == selected_numbers
                        and all(row['status'] == 'completed' for row in subset))
            for stage in STAGES:
                totals[method][stage].append(sum(row[stage+'_seconds'] for row in subset) if complete else None)
    medians = {method: {stage: median(values) if all(value is not None for value in values) else None
                         for stage, values in parts.items()} for method, parts in totals.items()}
    return dict(inputs=len(selected_numbers), raw_seconds=totals, median_seconds=medians)


def input_summary(rows, inputs):
    output = []
    for source in inputs:
        methods = {}
        for method in ALL_METHODS:
            parts = [row for row in rows if row['n'] == source['n'] and row['method'] == method]
            need(len(parts) == REPETITIONS, 'per-input census changed')
            parts.sort(key=lambda row: row['repetition'])
            good = all(row['status'] == 'completed' for row in parts)
            raw = {stage: [row[stage+'_seconds'] for row in parts] for stage in STAGES}
            methods[method] = dict(statuses=[row['status'] for row in parts], raw_seconds=raw,
                                  median_seconds={stage: median(values) if good else None
                                                  for stage, values in raw.items()})
        output.append(dict(**source, methods=methods))
    return output


def summaries(doc, rows, inputs):
    complete = workload(rows, inputs, METHODS)
    optimistic = workload(rows, inputs, DIAGNOSTICS)
    individual = input_summary(rows, inputs)
    strata = {f'{size}_{family}': workload(rows, [row for row in inputs
              if row['size'] == size and row['family'] == family], METHODS)
              for size in SIZES for family in ('balanced', 'unbalanced')}
    for key, expected in (('overall', complete), ('optimistic_diagnostics', optimistic),
                          ('per_input', individual), ('strata', strata)):
        need(same(doc[key], expected), 'saved summary changed: '+key)
    def comparison(candidate, comparator):
        first = (complete if candidate in METHODS else optimistic)['median_seconds'][candidate]['total']
        second = complete['median_seconds'][comparator]['total']
        wins = losses = ties = available = 0
        for item in individual:
            a = item['methods'][candidate]['median_seconds']['total']
            b = item['methods'][comparator]['median_seconds']['total']
            if a is None or b is None:
                continue
            available += 1
            wins += a < b
            losses += a > b
            ties += a == b
        paired = [(next(row for row in rows if row['n'] == item['n'] and row['method'] == candidate and row['repetition'] == rep),
                   next(row for row in rows if row['n'] == item['n'] and row['method'] == comparator and row['repetition'] == rep))
                  for item in inputs for rep in range(REPETITIONS)]
        paired = [(a['total_seconds'], b['total_seconds']) for a, b in paired
                  if a['status'] == b['status'] == 'completed']
        return dict(candidate=candidate, comparator=comparator, comparable_inputs=available,
                    comparable_query_pairs=len(paired), paired_query_wins=sum(a < b for a, b in paired),
                    paired_query_losses=sum(a > b for a, b in paired), paired_query_ties=sum(a == b for a, b in paired),
                    per_input_wins=wins, per_input_losses=losses, per_input_ties=ties,
                    whole_workload_ratio=None if first is None or second is None else second/first,
                    whole_workload_win=None if first is None or second is None else first < second,
                    gate_passed=(first is not None and second is not None and first < second
                                 and available == 24 and wins >= 13))
    comparisons = [comparison(candidate, comparator) for candidate in ('cf_raw', 'cf_coalesced')
                   for comparator in ('coarse_native', 'flint_brent')]
    diagnostic_comparisons = [comparison(candidate, comparator) for candidate in DIAGNOSTICS
                             for comparator in ('coarse_native', 'flint_brent')]
    # The diagnostic comparison has no authority to pass either complete-method gate.
    for item in diagnostic_comparisons:
        item.pop('gate_passed')
    practical = any(item['gate_passed'] for item in comparisons if item['comparator'] == 'coarse_native')
    competitive = any(all(next(item['gate_passed'] for item in comparisons
                                 if item['candidate'] == candidate and item['comparator'] == comparator)
                         for comparator in ('coarse_native', 'flint_brent'))
                      for candidate in ('cf_raw', 'cf_coalesced'))
    return dict(complete=complete, optimistic=optimistic, comparisons=comparisons,
                diagnostic_comparisons=diagnostic_comparisons,
                practical_gate_passed=practical, competitive_gate_passed=competitive)


def verify_diagnostic_preparations(doc, rows):
    expected = []
    for row in rows:
        if row['method'] not in DIAGNOSTICS or row['status'] in ('unavailable', 'preparation_error'):
            continue
        result = doc['outcomes'].get(row.get('result_sha256'))
        expected.append(dict(n=row['n'], method=row['method'], repetition=row['repetition'],
                             prepared_sha256=None if result is None or 'prepared' not in result
                             else fingerprint(result['prepared'])))
    recorded = doc['diagnostic_preparations']
    need(type(recorded) is list and len(recorded) == len(expected), 'diagnostic preparation census changed')
    unverifiable = 0
    for actual, wanted in zip(recorded, expected):
        need(type(actual) is dict and set(actual) == set(wanted) and digest(actual['prepared_sha256']),
             'invalid diagnostic preparation record')
        need(same({key: actual[key] for key in ('n', 'method', 'repetition')},
                  {key: wanted[key] for key in ('n', 'method', 'repetition')}),
             'diagnostic preparation order changed')
        if wanted['prepared_sha256'] is None:
            unverifiable += 1
        else:
            need(actual['prepared_sha256'] == wanted['prepared_sha256'], 'prepared outcome digest changed')
    return dict(preparation_records=len(recorded), without_returned_preparation=unverifiable)


def self_checks(doc, rows, inputs):
    """Corrupt evidence in memory. Never invoke a solver or modify a saved record."""
    mutations = []
    def row_change(label, function):
        candidate = [dict(row) for row in rows]
        function(candidate)
        changed = dict(doc, queries=candidate)
        mutations.append((label, lambda: validate_rows(changed, candidate, inputs)))
    row_change('dropped_query', lambda values: values.pop())
    row_change('duplicated_query', lambda values: values.__setitem__(-1, dict(values[-2])))
    row_change('reordered_queries', lambda values: values.__setitem__(slice(0, 2), values[1::-1]))
    index = next((i for i, row in enumerate(rows) if row['status'] == 'completed'), None)
    if index is not None:
        for label, field, value in (('nonfinite_time', 'search_seconds', float('nan')),
                                   ('negative_time', 'search_seconds', -1.0),
                                   ('zero_time', 'search_seconds', 0.0),
                                   ('changed_factor', 'factor', 1),
                                   ('changed_status', 'status', 'unavailable'),
                                   ('changed_outcome_hash', 'result_sha256', '0'*64)):
            row_change(label, lambda values, field=field, value=value: values[index].__setitem__(field, value))
        def late(values):
            values[index]['search_seconds'] = 31.0
            values[index]['total_seconds'] = 31.0+values[index]['verify_seconds']
        row_change('completed_over_deadline', late)
    altered = deepcopy(doc)
    altered['overall']['inputs'] += 1
    mutations.append(('changed_summary', lambda: summaries(altered, rows, inputs)))
    altered_backend = dict(doc, native_metadata_sha256='0'*64)
    mutations.append(('changed_backend_fingerprint', lambda: verify_backends(altered_backend, False)))
    altered_group = [dict(row) for row in rows]
    first_diagnostic = next(i for i, row in enumerate(rows) if row['method'] in DIAGNOSTICS)
    altered_group[first_diagnostic]['comparison_group'] = 'complete'
    mutations.append(('diagnostic_ranking_confusion', lambda: validate_rows(
        dict(doc, queries=altered_group), altered_group, inputs)))
    names = []
    for label, check in mutations:
        try:
            check()
        except (ArithmeticError, AssertionError, KeyError, TypeError, ValueError):
            names.append(label)
        else:
            raise ValueError('audit corruption escaped detection: '+label)
    return dict(rejected=len(names), cases=names)


def audit(path, use_git=True, check_runtime=False):
    path = Path(path)
    raw_summary = path.read_bytes()
    doc = strict_json(raw_summary)
    def sibling(name):
        need(type(name) is str and Path(name).name == name, 'unsafe artifact filename')
        return path.parent/name
    freeze_path, raw_path, outcome_path = [sibling(doc[key]) for key in
                                          ('freeze_json', 'raw_jsonl', 'outcome_jsonl')]
    frozen_bytes = freeze_path.read_bytes()
    need(digest(doc['freeze_sha256']) and sha256(frozen_bytes).hexdigest() == doc['freeze_sha256'],
         'prospective freeze bytes changed')
    frozen = strict_json(frozen_bytes)
    inputs, provenance = verify_provenance(doc, frozen, use_git)
    backends = verify_backends(doc, check_runtime)
    rows, journal = json_lines(raw_path), json_lines(outcome_path)
    first_seen = validate_rows(doc, rows, inputs)
    need(same(journal, first_seen), 'full-outcome journal differs from first-reference census')
    checked = verify_outcomes(doc, rows)
    aggregate = summaries(doc, rows, inputs)
    preparations = verify_diagnostic_preparations(doc, rows)
    tests = self_checks(doc, rows, inputs)
    return dict(schema_version=1, status='passed',
        scope='saved records, source provenance and stored certificate verification only; no searches or timings',
        source_commit=doc['method_commit'], total_queries=len(rows),
        complete_queries=sum(row['method'] in METHODS for row in rows),
        optimistic_queries=sum(row['method'] in DIAGNOSTICS for row in rows),
        distinct_method_inputs=len({(row['method'], row['n']) for row in rows}),
        statuses=dict(sorted(Counter(row['status'] for row in rows).items())),
        outcomes=len(doc['outcomes']), provenance=provenance, backends=backends,
        outcome_checks=checked, diagnostic_preparations=preparations, corruption_checks=tests,
        complete_median_seconds=aggregate['complete']['median_seconds'],
        optimistic_median_seconds=aggregate['optimistic']['median_seconds'],
        complete_comparisons=aggregate['comparisons'],
        optimistic_comparisons=aggregate['diagnostic_comparisons'],
        practical_gate_passed=aggregate['practical_gate_passed'],
        competitive_gate_passed=aggregate['competitive_gate_passed'],
        artifacts_sha256={path.name: sha256(raw_summary).hexdigest(),
                          freeze_path.name: sha256(frozen_bytes).hexdigest(),
                          raw_path.name: sha256(raw_path.read_bytes()).hexdigest(),
                          outcome_path.name: sha256(outcome_path.read_bytes()).hexdigest()},
        limitations=['Elapsed-time measurements cannot be independently reproduced from saved records.',
                     'Positive preparation verification is outside the recorded query time.',
                     'Optimistic rows omit acquisition and merging and are not complete algorithms.',
                     'Without --check-runtime, backend files are validated by recorded fingerprints only.',
                     'Without Git, the historical artifact universe and method-commit blobs are not independently established.']
                     if not use_git else
                    ['Elapsed-time measurements cannot be independently reproduced from saved records.',
                     'Positive preparation verification is outside the recorded query time.',
                     'Optimistic rows omit acquisition and merging and are not complete algorithms.',
                     'Without --check-runtime, backend files are validated by recorded fingerprints only.'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input', type=Path, default=BASE/'factoring_fine_cover_native_results.json')
    parser.add_argument('--output', type=Path)
    parser.add_argument('--skip-git', action='store_true')
    parser.add_argument('--check-runtime', action='store_true')
    args = parser.parse_args()
    need(args.output is None or not args.output.exists(), 'refusing to overwrite audit result')
    result = audit(args.input, not args.skip_git, args.check_runtime)
    text = json.dumps(result, sort_keys=True, indent=2, allow_nan=False)+'\n'
    if args.output:
        with args.output.open('x') as stream:
            stream.write(text)
    else:
        print(text, end='')


if __name__ == '__main__':
    main()
