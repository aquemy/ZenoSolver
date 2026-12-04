"""Independently audit saved native-study evidence, without collecting timings.

Default execution only checks metadata, saved outcomes and aggregates. --replay
executes each unique query without a clock and additionally checks fresh native
preparation against the old exact geometry and literal modular masks. A rebuilt
platform binary is distinguished from validation of the recorded runtime.
"""
import argparse
import ast
from collections import Counter, defaultdict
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
PROTOCOL = 'doc/theory/factoring-native-protocol.md'
MANIFEST_SHA256 = '4daf2e8c6975376dbe4b52a0384a926ea2a57eb932efdcc79430ed8f42c8e8fe'
SEED = 'zenosolver-native-v1-2026-12-04'
METHODS = ('split_original', 'python_refactored', 'python_screen', 'native_geometry',
           'native_kernel', 'native_full', 'native_screen', 'native_brent')
NATIVE_METHODS = frozenset(('native_geometry', 'native_kernel', 'native_full', 'native_screen'))
SIZES = (32, 40, 48, 56, 64)
STAGES = ('search', 'verify', 'total')
REPETITIONS = 5
FAILURES = frozenset(('unavailable', 'unresolved', 'verification_failed', 'timeout',
                      'error', 'diagnostic_error', 'nondeterministic', 'semantic_mismatch'))
NATIVE_FILES = frozenset(('factoring_common.hpp', 'factoring_geometry.hpp',
                         'factoring_kernel.hpp', 'factoring_native.cpp'))
HISTORICAL_COMPANIONS = {
    'factoring_geometry_local_timings.json': 'factoring_geometry_results.json',
    'factoring_hybrid_local_timings.json': 'factoring_hybrid_results.json',
    'factoring_relation_local_timings.json': 'factoring_relation_results.json',
    'factoring_signature_local_timings.json': 'factoring_signature_results.json',
    'factoring_line_peeling_timings.json': 'factoring_line_peeling_results.json',
}


def need(condition, message):
    if not condition:
        raise ValueError(message)


def fingerprint(value):
    return sha256(json.dumps(value, sort_keys=True, separators=(',', ':'),
                             allow_nan=False).encode()).hexdigest()


def hash_string(value):
    return type(value) is str and re.fullmatch('[0-9a-f]{64}', value) is not None


def normalized(value):
    need(type(value) is dict and type(value.get('work')) is dict, 'outcome has no work dictionary')
    result = dict(value)
    result['work'] = dict(value['work'])
    result['work'].pop('geometry', None)
    return result


def proper(n, result):
    p, q = result.get('factor'), result.get('cofactor')
    return type(p) is int and type(q) is int and 1 < p < n and 1 < q < n and p*q == n


def trial_prime(n):
    """Independent trial division using only possible prime residues modulo six."""
    if n in (2, 3):
        return True
    if n < 2 or n % 2 == 0 or n % 3 == 0:
        return False
    limit = isqrt(n)
    divisor = 5
    while divisor <= limit:
        if n % divisor == 0 or (divisor + 2 <= limit and n % (divisor + 2) == 0):
            return False
        divisor += 6
    return True


def regenerated_manifest():
    counter = 0
    def next_prime(bits):
        nonlocal counter
        while True:
            block = sha256((SEED + ':' + str(counter)).encode('ascii')).digest()
            counter += 1
            candidate = (int.from_bytes(block, 'big') % (1 << bits)) | (1 << (bits - 1)) | 1
            if trial_prime(candidate):
                return candidate
    rows, seen = [], set()
    for size in SIZES:
        for family in ('balanced', 'unbalanced'):
            small_bits = size // (2 if family == 'balanced' else 4)
            for sample in range(8):
                while True:
                    first, second = next_prime(small_bits), next_prime(size - small_bits)
                    n = first * second
                    if first != second and n not in seen:
                        break
                seen.add(n)
                rows.append(dict(size=size, family=family, sample=sample, n=n,
                                 p=min(first, second), q=max(first, second)))
    return dict(schema_version=1, seed=SEED, sizes=list(SIZES), samples_per_family=8,
                candidates_drawn=counter, rows=rows)


def _git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT)


def git_blob(commit, name):
    return _git('show', commit + ':' + name)


def source_closure():
    """Independent import/include traversal; never imports the timing driver."""
    found, pending = {}, ['factoring_native_comparison.py', 'native/factoring_native.cpp']
    while pending:
        relative = pending.pop()
        if relative in found:
            continue
        path = BASE / relative
        need(path.resolve().is_relative_to(BASE.resolve()), 'source escaped checks directory')
        if not path.is_file():
            continue
        data = path.read_bytes()
        found[relative] = sha256(data).hexdigest()
        if path.suffix == '.py':
            for node in ast.walk(ast.parse(data)):
                names = []
                if isinstance(node, ast.Import):
                    names = [alias.name for alias in node.names]
                elif isinstance(node, ast.ImportFrom) and node.module:
                    need(node.level == 0, 'relative import needs an explicit closure rule')
                    names = [node.module]
                pending.extend(name.replace('.', '/') + '.py' for name in names)
        else:
            for name in re.findall(rb'^\s*#\s*include\s*"([^"\n]+)"', data, re.MULTILINE):
                dependency = path.parent / name.decode('ascii')
                pending.append(str(dependency.relative_to(BASE)))
    return dict(sorted(found.items()))


def verify_sources(doc, current):
    need(doc.get('source_sha256') == current, 'measured source closure changed or incomplete')
    commit = doc.get('method_commit')
    need(type(commit) is str and re.fullmatch('[0-9a-f]{40}', commit), 'invalid method commit')
    need(doc.get('method_closure_clean') is True, 'measurement did not pin a clean method closure')
    need(_git('rev-parse', commit + '^{commit}').decode().strip() == commit, 'method commit unavailable')
    for name, expected in current.items():
        relative = str((BASE / name).relative_to(ROOT))
        need(sha256(git_blob(commit, relative)).hexdigest() == expected,
             'source was not committed at measurement: ' + name)
    for relative, expected in ((PROTOCOL, doc['protocol_sha256']),
                               ('doc/theory/checks/factoring_native_manifest.json', MANIFEST_SHA256)):
        need(sha256(git_blob(commit, relative)).hexdigest() == expected,
             'committed protocol/manifest differs from measurement')


def labelled_inputs(value):
    found = set()
    if type(value) is dict:
        for key, item in value.items():
            if key.lower() in ('n', 'number') and type(item) is int and item >= 2:
                found.add(item)
            elif key == 'panel' and type(item) is list and len(item) == 8 and all(type(v) is int for v in item):
                found.add(item[0])
            found.update(labelled_inputs(item))
    elif type(value) is list:
        for item in value:
            found.update(labelled_inputs(item))
    return found


def historical_inputs(doc, new_inputs):
    commit = doc['method_commit']
    names = _git('ls-tree', '-r', '-z', '--name-only', commit, '--', 'doc/theory/checks').decode().split('\0')
    names = sorted(name for name in names if name.endswith('.json') and 'timings' in Path(name).name
                   and not Path(name).name.startswith('factoring_native_timings'))
    records, all_numbers = {}, set()
    for name in names:
        data = git_blob(commit, name)
        numbers = labelled_inputs(json.loads(data))
        evidence = {name: sha256(data).hexdigest()}
        companion = HISTORICAL_COMPANIONS.get(Path(name).name)
        if companion:
            relative = 'doc/theory/checks/' + companion
            companion_bytes = git_blob(commit, relative)
            evidence[relative] = sha256(companion_bytes).hexdigest()
            numbers.update(labelled_inputs(json.loads(companion_bytes)))
        if Path(name).name == 'factoring_line_peeling_timings.json':
            # This saved timing reports only a panel count. Reconstruct its old
            # bounded input generator, never a collector or factoring search.
            from factoring_line_peeling_controls import panels
            generator = 'doc/theory/checks/factoring_line_peeling_controls.py'
            committed = git_blob(commit, generator)
            need(committed == (ROOT/generator).read_bytes(), 'historical panel generator changed')
            evidence[generator] = sha256(committed).hexdigest()
            old_panels = panels()
            need(len(old_panels) == json.loads(data)['panels'], 'historical panel count changed')
            numbers.update(panel.n for panel in old_panels)
        need(numbers, 'unidentified prior timing cohort: ' + name)
        need(not numbers.intersection(new_inputs), 'new cohort overlaps prior timing: ' + name)
        all_numbers.update(numbers)
        records[name] = dict(sha256=sha256(data).hexdigest(), distinct_inputs=len(numbers), evidence=evidence)
    need(names, 'no historical timing provenance found')
    need(doc.get('prior_timing_sha256') == {name: row['sha256'] for name, row in records.items()},
         'recorded prior timing provenance differs from method commit')
    companion_hashes = {path: digest for name, row in records.items()
                        for path, digest in row['evidence'].items() if path != name}
    need(doc.get('prior_cohort_evidence_sha256') == companion_hashes,
         'historical companion evidence differs from method commit')
    need(doc.get('prior_distinct_inputs') == len(all_numbers), 'prior distinct input count changed')
    # The independently audited union includes historical companion labels and
    # complete old panel inputs, not only identifiers present in timing JSON.
    return dict(timing_documents=len(records), distinct_inputs=len(all_numbers),
                evidence_sha256=fingerprint(records), records=records)


def verify_native_metadata(doc):
    native = doc.get('native')
    need(type(native) is dict and set(native) == {'search', 'brent'}, 'missing native setup provenance')
    need(doc.get('native_metadata_sha256') == fingerprint(native), 'native metadata fingerprint changed')
    result = {}
    for name in ('search', 'brent'):
        entry = native[name]
        need(type(entry) is dict and type(entry.get('available')) is bool, 'invalid native availability')
        if not entry['available']:
            need(type(entry.get('error')) is str and entry['error'], 'missing setup failure')
            result[name] = dict(available=False)
            continue
        meta = entry['metadata']
        if name == 'search':
            runtime, build = meta['runtime'], meta['build']
            need(runtime['abi_version'] == 1 and runtime['ulong_bits'] == 64 and runtime['gmp'] == '6.3.0',
                 'native search arithmetic contract changed')
            need(build['schema_version'] == 1 and hash_string(build['library_sha256']), 'invalid native build digest')
            expected_sources = {name: doc['source_sha256']['native/' + name] for name in NATIVE_FILES}
            need(build['source_sha256'] == expected_sources, 'native build used different sources')
            command = build['command']
            need(type(command) is list and all(type(token) is str for token in command), 'invalid compiler command')
            need(command[1:6] == ['-std=c++17', '-O3', '-DNDEBUG', '-fPIC', '-shared'], 'compiler policy changed')
            need(len(command) >= 11 and Path(command[6]).name == 'factoring_native.cpp'
                 and command[7] == '-o' and command[8] == meta['library_path'], 'compiler input/output changed')
            need('-lgmpxx' in command and '-lgmp' in command and
                 not any(token.startswith(('-march', '-mtune', '-mcpu')) for token in command),
                 'native link or CPU-tuning policy changed')
            need(type(build.get('compiler')) is str and build['compiler'], 'missing compiler identity')
            need(set(build['headers']) == {'gmp.h', 'gmpxx.h'}, 'missing GMP headers')
            dependencies = [*build['headers'].values(), *build['dependencies']]
            need(len(build['dependencies']) >= 2 and len({d['path'] for d in build['dependencies']}) == len(build['dependencies']),
                 'missing or duplicate GMP libraries')
            for item in dependencies:
                need(type(item.get('path')) is str and hash_string(item.get('sha256')), 'invalid GMP provenance')
            result[name] = dict(available=True, library_sha256=build['library_sha256'],
                                headers_sha256=fingerprint(build['headers']),
                                dependencies_sha256=fingerprint(build['dependencies']))
        else:
            need(meta['library_version'] == '3.3.1' and meta['api'] == 'n_factor_pollard_brent'
                 and meta['max_tries'] == 8 and meta['max_iters'] == 2**20
                 and meta['seeds'] == [1234567, 89101112] and meta['word_bits'] == 64,
                 'native Brent contract changed')
            need(hash_string(meta['library_sha256']), 'missing Brent binary hash')
            for dependency in meta['dependencies']:
                need(type(dependency.get('name')) is str and hash_string(dependency.get('sha256')),
                     'invalid Brent dependency provenance')
            need(any(d['sha256'] == meta['library_sha256'] for d in meta['dependencies']), 'Brent dependency list omits binary')
            origin = meta.get('build_origin')
            need(type(origin) is dict and type(origin.get('installation')) is str, 'missing Brent build origin')
            if origin.get('package') == 'python-flint':
                need(origin['version'] == '0.8.0', 'pinned FLINT wheel version changed')
                for key in ('metadata_sha256', 'record_sha256', 'wheel_metadata_sha256'):
                    need(hash_string(origin.get(key)), 'missing wheel provenance: ' + key)
            result[name] = dict(available=True, library_sha256=meta['library_sha256'],
                                dependencies_sha256=fingerprint(meta['dependencies']))
    return result


def recomputed_summary(rows, inputs):
    numbers = {item['n'] for item in inputs}
    raw = {method: {stage: [] for stage in STAGES} for method in METHODS}
    for method in METHODS:
        for repetition in range(REPETITIONS):
            selected = [row for row in rows if row['method'] == method and
                        row['repetition'] == repetition and row['n'] in numbers]
            complete = len(selected) == len(numbers) and all(row['status'] == 'completed' for row in selected)
            for stage in STAGES:
                raw[method][stage].append(sum(row[stage + '_seconds'] for row in selected) if complete else None)
    return dict(inputs=len(numbers), raw_seconds=raw,
                median_seconds={method: {stage: median(values) if None not in values else None
                                         for stage, values in stages.items()} for method, stages in raw.items()})


def verify_records(doc, rows, inputs):
    need(doc.get('queries') == rows, 'raw/summary query mismatch')
    need(len(rows) == 3200 and doc.get('planned_queries') == 3200, 'missing or duplicate queries')
    need(doc.get('methods') == list(METHODS) and doc.get('repetitions') == 5 and
         doc.get('timeout_seconds') == 30, 'fixed methods or budgets changed')
    need(doc.get('cohort') == inputs, 'cohort order or labels changed')
    expected = [(rep, method, item) for rep in range(5)
                for method in METHODS[rep:] + METHODS[:rep] for item in inputs]
    got = [(row['repetition'], row['method'], {k: row[k] for k in ('size', 'family', 'sample', 'n')}) for row in rows]
    need(got == expected, 'query order differs from fixed rotation')
    outcomes = doc.get('outcomes')
    need(type(outcomes) is dict, 'missing full outcome dictionary')
    for exact, outcome in outcomes.items():
        need(hash_string(exact) and fingerprint(outcome) == exact, 'full outcome fingerprint mismatch')
        normalized(outcome)
    grouped, referenced, signatures, semantics = defaultdict(list), set(), {}, {}
    for row in rows:
        method, n, status = row['method'], row['n'], row['status']
        need(status == 'completed' or status in FAILURES, 'unknown query status')
        backend = 'search' if method in NATIVE_METHODS else ('brent' if method == 'native_brent' else None)
        available = backend is None or doc['native'][backend]['available']
        if status == 'unavailable':
            need(not available and all(row[stage + '_seconds'] is None for stage in STAGES),
                 'unavailable dependency counted as measured work')
        else:
            need(available, 'query ran despite unavailable dependency')
            for stage in ('search', 'total'):
                value = row[stage + '_seconds']
                need(type(value) is float and isfinite(value) and value >= 0, 'invalid duration')
            value = row['verify_seconds']
            need((type(value) is float and isfinite(value) and value >= 0) or
                 (value is None and status != 'completed'), 'invalid verification duration')
            need(row['total_seconds'] == row['search_seconds'] + (value or 0.0), 'phase durations do not reconcile')
            if row['total_seconds'] > 30:
                need(status in ('timeout', 'diagnostic_error'), 'deadline failure not retained')
        if status == 'completed':
            need(proper(n, row) and row['verify_seconds'] is not None and row['total_seconds'] <= 30,
                 'completed query has no checked proper factor')
            need('error' not in row and 'failed_phase' not in row, 'completed query retains failure diagnostics')
        else:
            need(type(row.get('error')) is str and bool(row['error']) and
                 row.get('failed_phase') in ('setup', 'search', 'verify', 'diagnostics'), 'failure lost its explanation')
        if 'result_sha256' in row:
            exact = row['result_sha256']
            need(exact in outcomes, 'row refers to missing full outcome')
            referenced.add(exact)
            outcome = outcomes[exact]
            need(row.get('semantic_sha256') == fingerprint(normalized(outcome)), 'normalized fingerprint mismatch')
            need(row.get('work') == outcome['work'], 'work projection changed')
            for key in ('factor', 'cofactor', 'reason'):
                need((key in row) == (key in outcome) and (key not in row or row[key] == outcome[key]),
                     'outcome projection changed: ' + key)
            if 'n' in outcome:
                need(type(outcome['n']) is int and outcome['n'] == n, 'outcome belongs to another input')
            if status in ('completed', 'nondeterministic', 'semantic_mismatch'):
                need(proper(n, outcome), 'successful outcome is not a proper factor')
                expected_status = 'completed'
                key = method, n
                if key in signatures and signatures[key] != exact:
                    expected_status = 'nondeterministic'
                else:
                    signatures[key] = exact
                if method != 'native_brent':
                    semantic = row['semantic_sha256']
                    if n in semantics and semantics[n] != semantic:
                        expected_status = 'semantic_mismatch'
                    else:
                        semantics[n] = semantic
                need(status == expected_status, 'unreported or spurious deterministic/semantic failure')
        else:
            need(status not in ('completed', 'nondeterministic', 'semantic_mismatch'), 'successful query has no full outcome')
        if status == 'unresolved':
            need(method == 'native_brent' and row.get('factor') is None, 'invalid unresolved status')
        grouped[method, n].append(row)
    need(set(outcomes) == referenced, 'unreferenced or missing full outcomes')
    need(len(grouped) == 640, 'distinct query coverage changed')
    for records in grouped.values():
        need(len(records) == 5 and {r['repetition'] for r in records} == set(range(5)), 'missing input repetition')
    summaries = {'overall': recomputed_summary(rows, inputs)}
    for size in SIZES:
        for family in ('balanced', 'unbalanced'):
            summaries[f'{size}_{family}'] = recomputed_summary(rows, [r for r in inputs if r['size'] == size and r['family'] == family])
    need(doc.get('overall') == summaries['overall'], 'incorrect complete-only workload summary')
    need(doc.get('strata') == {k: v for k, v in summaries.items() if k != 'overall'}, 'incorrect complete-only stratum summary')
    per_input = []
    for item in inputs:
        methods = {}
        for method in METHODS:
            records = sorted(grouped[method, item['n']], key=lambda r: r['repetition'])
            raw = {stage: [r[stage + '_seconds'] for r in records] for stage in STAGES}
            complete = all(r['status'] == 'completed' for r in records)
            methods[method] = dict(statuses=[r['status'] for r in records], raw_seconds=raw,
                                   median_seconds={stage: median(values) if complete else None for stage, values in raw.items()})
        per_input.append(dict(**item, methods=methods))
    need(doc.get('per_input') == per_input, 'incorrect complete-only per-input medians')
    equality = []
    for item in inputs:
        related = [r for method in METHODS[:-1] for r in grouped[method, item['n']]]
        complete = all(r['status'] == 'completed' for r in related)
        hashes = {r.get('semantic_sha256') for r in related if 'semantic_sha256' in r}
        need(not complete or len(hashes) == 1, 'completed algorithm paths disagree')
        equality.append(dict(n=item['n'], complete_all_paths=complete, distinct_semantics=len(hashes),
                             equal_all_paths=complete and len(hashes) == 1))
    return grouped, summaries, per_input, equality


def decision_gates(summaries, per_input):
    def compare(key, method, reference):
        medians = summaries[key]['median_seconds']
        first, second = medians[method]['total'], medians[reference]['total']
        subset = per_input if key == 'overall' else [r for r in per_input if key == str(r['size']) + '_' + r['family']]
        eligible = [r for r in subset if r['methods'][method]['median_seconds']['total'] is not None
                    and r['methods'][reference]['median_seconds']['total'] is not None]
        wins = sum(r['methods'][method]['median_seconds']['total'] < r['methods'][reference]['median_seconds']['total'] for r in eligible)
        return dict(method=method, reference=reference, ratio=first/second if first is not None and second is not None and second > 0 else None,
                    paired_wins=wins, paired_eligible=len(eligible), complete=first is not None and second is not None)
    overall = compare('overall', 'native_screen', 'native_brent')
    whole = overall['complete'] and overall['ratio'] is not None and overall['ratio'] <= 1
    strata = {}
    for key in summaries:
        if key == 'overall':
            continue
        values = compare(key, 'native_screen', 'native_brent')
        values['gate_passes'] = (values['complete'] and values['ratio'] is not None
                                 and values['ratio'] <= 0.9 and values['paired_eligible'] == 8 and values['paired_wins'] >= 6)
        strata[key] = values
    pairs = [('native_geometry', 'python_refactored'), ('native_kernel', 'python_refactored'),
             ('native_full', 'python_refactored'), ('python_screen', 'python_refactored'),
             ('native_screen', 'native_full')]
    return dict(whole_cohort=dict(**overall, gate_passes=whole), useful_strata=strata,
                primary_comparisons=[compare('overall', a, b) for a, b in pairs])


def exact_runtime_validation(doc):
    """Validate the original recorded files and API, not an alternative build."""
    from factoring_native_search import setup as search_setup
    from factoring_native_baseline import setup as brent_setup
    verified = {}
    for key, setup in (('search', search_setup), ('brent', brent_setup)):
        entry = doc['native'][key]
        if not entry['available']:
            verified[key] = dict(recorded_available=False)
            continue
        recorded = entry['metadata']
        active = setup(recorded['library_path'])
        if key == 'search':
            need(active['build'] == recorded['build'] and active['runtime'] == recorded['runtime'], 'recorded native search runtime differs')
            verified[key] = dict(library_sha256=active['build']['library_sha256'], exact_recorded_runtime=True)
        else:
            for field in ('library_version', 'api', 'max_tries', 'max_iters', 'seeds', 'word_bits',
                          'library_sha256', 'dependencies', 'build_origin'):
                need(active[field] == recorded[field], 'recorded Brent runtime differs: ' + field)
            verified[key] = dict(library_sha256=active['library_sha256'], exact_recorded_runtime=True)
    return verified


def replay(doc, grouped, inputs):
    """Untimed execution, only after the experiment owner releases the frozen run."""
    from factoring_native_search import setup as search_setup, prepare as native_prepare
    from factoring_native_baseline import setup as brent_setup
    from factoring_native_comparison import search
    from factoring_screened_search import prepare as exact_prepare
    from factoring_progressive_batching import _checked_layer
    from factoring_symbolic import lattice_for_residue
    active = dict(search=search_setup(), brent=brent_setup())
    contracts = {}
    for name in ('search', 'brent'):
        recorded = doc['native'][name]
        if name == 'search':
            need(active[name]['runtime']['gmp'] == '6.3.0' and active[name]['runtime']['ulong_bits'] == 64,
                 'replay search arithmetic contract changed')
            need(active[name]['build']['source_sha256'] == {f: doc['source_sha256']['native/' + f] for f in NATIVE_FILES},
                 'replay search sources changed')
            actual_hash = active[name]['build']['library_sha256']
            original_hash = recorded['metadata']['build']['library_sha256'] if recorded['available'] else None
        else:
            for key, expected in dict(library_version='3.3.1', api='n_factor_pollard_brent', max_tries=8,
                                      max_iters=2**20, seeds=[1234567, 89101112], word_bits=64).items():
                need(active[name][key] == expected, 'replay Brent contract changed')
            actual_hash = active[name]['library_sha256']
            original_hash = recorded['metadata']['library_sha256'] if recorded['available'] else None
        contracts[name] = dict(library_sha256=actual_hash, recorded_binary_match=actual_hash == original_hash)
    replayed, preparation = [], []
    for item in inputs:
        n = item['n']
        # No width optimizer or modular mask helper from the native generator is
        # trusted: compare the old exact preparation, then independently check
        # all physical rows and build the masks by four literal unit pairs.
        old = exact_prepare(n, screen=False)
        native = native_prepare(n, screen=True)
        need(fingerprint(normalized(old)) == fingerprint(normalized(native)), 'native preparation differs from old exact preparation')
        need(not old['terminal'], 'unexpected fresh semiprime precheck exit')
        bounds, left, limit = [], 2, isqrt(n)
        while left <= limit:
            bounds.append((left, min(2*left-1, limit)))
            left *= 2
        need(len(bounds) == len(native['panels']), 'native panel coverage changed')
        lattice = lattice_for_residue(n, 2, 1)
        checked = []
        for panel, (left, right) in zip(native['panels'], bounds):
            layer = _checked_layer(n, lattice, panel, left, right)
            if layer is not None:
                checked.append(layer)
        need(checked == native['layers'], 'native physical layer reconstruction failed')
        selected = []
        for a, b, c0, count in checked:
            if not count:
                continue
            for residue in range(3):
                allowed = any((x*y-n) % 3 == 0 and (a*x+b*y-c0-4*residue) % 3 == 0
                              for x in (1, 2) for y in (1, 2))
                if allowed and residue < count:
                    selected.append((a, b, c0+4*residue, 1+(count-1-residue)//3))
        need(selected == native['selected'], 'native split masks/order changed')
        for method in METHODS[:-1]:
            for row in grouped[method, n]:
                if 'result_sha256' in row:
                    outcome = doc['outcomes'][row['result_sha256']]
                    need(outcome['panels'] == native['panels'], 'recorded outcome panels differ from independent reconstruction')
        preparation.append(dict(n=n, panels=len(native['panels']), physical_rows=len(checked),
                                selected_rows=len(selected), normalized_sha256=fingerprint(normalized(native))))
        for method in METHODS:
            records = grouped[method, n]
            recorded = {r['result_sha256'] for r in records if 'result_sha256' in r}
            try:
                outcome = search(n, method)
                digest = fingerprint(outcome)
                need(proper(n, outcome) or (method == 'native_brent' and outcome.get('factor') is None),
                     'replay returned invalid factor result')
                need(not recorded or digest in recorded, 'replay differs from every saved outcome')
                replayed.append(dict(method=method, n=n, result_sha256=digest,
                                     comparison='matched' if recorded else 'no_recorded_outcome'))
            except Exception as exc:
                if recorded:
                    raise
                replayed.append(dict(method=method, n=n, comparison='unrecorded_failure', error_type=type(exc).__name__))
    return dict(queries=len(replayed), queries_sha256=fingerprint(replayed),
                comparisons=dict(Counter(r['comparison'] for r in replayed)),
                independently_checked_preparations=len(preparation),
                preparation_sha256=fingerprint(preparation), runtime=contracts,
                scope='untimed correctness replay of fixed sources/API; different platform binaries do not revalidate original runtime provenance')


def corruption_controls(doc, rows, inputs, current_sources):
    """Audit failure modes using saved evidence only; no factoring calls."""
    rejected = []
    def reject(label, mutate):
        damaged = deepcopy(doc)
        mutate(damaged)
        try:
            verify_records(damaged, damaged['queries'], inputs)
        except (ValueError, KeyError, TypeError):
            rejected.append(label)
        else:
            raise ValueError('audit corruption was accepted: ' + label)
    reject('dropped_query', lambda d: d['queries'].pop())
    reject('duplicate_query', lambda d: d['queries'].__setitem__(1, deepcopy(d['queries'][0])))
    reject('reordered_query', lambda d: d['queries'].__setitem__(slice(0, 2), d['queries'][1::-1]))
    position = next((i for i, r in enumerate(rows) if r['status'] == 'completed'), None)
    if position is not None:
        reject('changed_factor', lambda d: d['queries'][position].__setitem__('factor', 1))
        reject('changed_status', lambda d: d['queries'][position].__setitem__('status', 'verification_failed'))
        reject('changed_normalized_digest', lambda d: d['queries'][position].__setitem__('semantic_sha256', '0'*64))
        reject('changed_exact_digest', lambda d: d['queries'][position].__setitem__('result_sha256', '0'*64))
        for label, value in (('negative_time', -1.0), ('infinite_time', float('inf')), ('nan_time', float('nan'))):
            reject(label, lambda d, value=value: d['queries'][position].__setitem__('search_seconds', value))
        reject('nonreconciling_time', lambda d: d['queries'][position].__setitem__('total_seconds', 0.0))
    reject('changed_summary', lambda d: d['overall'].__setitem__('inputs', 79))
    reject('changed_stratum', lambda d: d['strata']['32_balanced'].__setitem__('inputs', 7))
    reject('changed_per_input', lambda d: d['per_input'][0].__setitem__('n', 1))
    damaged = deepcopy(doc)
    name = next(iter(damaged['source_sha256']))
    damaged['source_sha256'][name] = '0'*64
    try:
        verify_sources(damaged, current_sources)
    except ValueError:
        rejected.append('changed_source_hash')
    else:
        raise ValueError('changed source fingerprint was accepted')
    return dict(rejected=len(rejected), cases=rejected)


def audit(summary_path=None, raw_path=None, *, do_replay=False, verify_runtime=False, self_test=False):
    summary_path = BASE/'factoring_native_timings.json' if summary_path is None else Path(summary_path)
    raw_path = summary_path.with_suffix('.raw.jsonl') if raw_path is None else Path(raw_path)
    manifest_bytes = (BASE/'factoring_native_manifest.json').read_bytes()
    need(sha256(manifest_bytes).hexdigest() == MANIFEST_SHA256, 'frozen manifest changed')
    manifest = json.loads(manifest_bytes)
    need(manifest == regenerated_manifest(), 'independent manifest regeneration failed')
    inputs = [{key: row[key] for key in ('size', 'family', 'sample', 'n')} for row in manifest['rows']]
    need(len(inputs) == 80 and len({r['n'] for r in inputs}) == 80, 'manifest coverage changed')
    summary_bytes, raw_bytes = summary_path.read_bytes(), raw_path.read_bytes()
    doc = json.loads(summary_bytes)
    rows = [json.loads(line) for line in raw_bytes.splitlines()]
    need(doc.get('schema_version') == 1 and doc.get('protocol') == PROTOCOL, 'wrong timing schema/protocol')
    need(doc.get('manifest_sha256') == MANIFEST_SHA256, 'timing used another manifest')
    need(doc.get('raw_jsonl') == raw_path.name, 'raw evidence filename changed')
    need(doc.get('protocol_sha256') == sha256((ROOT/PROTOCOL).read_bytes()).hexdigest(), 'protocol changed after measurement')
    sources = source_closure()
    verify_sources(doc, sources)
    history = historical_inputs(doc, {r['n'] for r in inputs})
    native = verify_native_metadata(doc)
    grouped, summaries, per_input, equality = verify_records(doc, rows, inputs)
    failures = [{key: row[key] for key in ('method', 'n', 'repetition', 'status', 'failed_phase')}
                for row in rows if row['status'] != 'completed']
    result = dict(schema_version=1, status='passed' if not failures else 'consistent_with_query_failures',
                  raw_rows=len(rows), distinct_queries=len(grouped), failures=failures,
                  status_counts=dict(Counter(row['status'] for row in rows)),
                  manifest_sha256=MANIFEST_SHA256, raw_sha256=sha256(raw_bytes).hexdigest(),
                  summary_sha256=sha256(summary_bytes).hexdigest(), protocol_sha256=doc['protocol_sha256'],
                  method_commit=doc['method_commit'], measured_source_files=len(sources),
                  measured_sources_sha256=fingerprint(sources), prior_cohorts=history, native_provenance=native,
                  full_outcomes=len(doc['outcomes']), semantic_equality=equality,
                  decisions=decision_gates(summaries, per_input),
                  scope='saved evidence audit; timing values are recomputed but never remeasured',
                  recorded_runtime_validation=None, replay=None, corruption_controls=None)
    if self_test:
        result['corruption_controls'] = corruption_controls(doc, rows, inputs, sources)
    if verify_runtime:
        result['recorded_runtime_validation'] = exact_runtime_validation(doc)
    if do_replay:
        result['replay'] = replay(doc, grouped, inputs)
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--summary', type=Path)
    parser.add_argument('--raw', type=Path)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--replay', action='store_true', help='execute untimed correctness replay after the frozen run')
    parser.add_argument('--verify-runtime', action='store_true', help='validate the original recorded binaries, GMP headers and dependencies')
    parser.add_argument('--self-test', action='store_true', help='reject deliberate corruptions of saved evidence')
    options = parser.parse_args()
    result = audit(options.summary, options.raw, do_replay=options.replay,
                   verify_runtime=options.verify_runtime, self_test=options.self_test)
    encoded = json.dumps(result, sort_keys=True, indent=2, allow_nan=False) + '\n'
    if options.output:
        options.output.write_text(encoded)
    else:
        print(encoded, end='')
