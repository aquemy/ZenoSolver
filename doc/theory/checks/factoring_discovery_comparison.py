"""Frozen random-semiprime comparison, with complete costs and native Brent."""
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

from factoring_confirmation_controls import bounded_rho_trial, ensure, positive_valid
from factoring_discovery_cohort import cohort, generate, load, MANIFEST
from factoring_early_recovery import factor as early_factor
from factoring_native_baseline import factor as native_factor, setup as native_setup
from factoring_sparse_search import factor as split_factor

METHODS = ('split_hyperbola', 'terminal_width16', 'terminal_fermat16',
           'bounded_rho_trial', 'native_brent')
REPETITIONS, TIMEOUT_SECONDS = 5, 30
PROTOCOL = 'doc/theory/factoring-discovery-protocol.md'
BASE = Path(__file__).resolve().parent


def fingerprint(value):
    return sha256(json.dumps(value,sort_keys=True,separators=(',',':')).encode()).hexdigest()


def search(n, method):
    if method == 'split_hyperbola':
        return split_factor(n, policy='split_hyperbola')
    if method in ('terminal_width16','terminal_fermat16'):
        return early_factor(n, policy=method)
    if method == 'bounded_rho_trial':
        return bounded_rho_trial(n)
    if method == 'native_brent':
        return native_factor(n)
    raise ValueError('unknown method')


def check_manifest():
    document = load()
    ensure(generate() == document, 'frozen manifest differs from independent regeneration')
    # Older cohorts are only disjointness checks, never search inputs here.
    from factoring_sparse_comparison import cohort as previous
    from factoring_sieved_comparison import cohort as sieved
    from factoring_inexpensive_controls import cohort as inexpensive
    from factoring_global_search_controls import cohort as global_cohort
    from factoring_batching_controls import cohort as batching
    from factoring_confirmation_controls import cohort as confirmation, old_cohort, selection_cohort
    ns={r['n'] for r in document['rows']}
    for old in (previous,sieved,inexpensive,global_cohort,batching,confirmation,old_cohort,selection_cohort):
        ensure(not ns.intersection(r['n'] for r in old()), 'new cohort overlaps an older cohort')
    return document


class Deadline(Exception):
    pass


def alarm_handler(signum, frame):
    raise Deadline('fixed checked-query deadline exceeded')


def timed_query(row,method,repetition,native_available):
    if method == 'native_brent' and not native_available:
        return dict(**row,method=method,repetition=repetition,status='unavailable',
                    search_seconds=0.0,verify_seconds=None,total_seconds=0.0,
                    failed_phase='setup',error='native dependency unavailable')
    outcome, phase = None, 'search'
    search_seconds = verify_seconds = None
    start = perf_counter()
    signal.setitimer(signal.ITIMER_REAL,TIMEOUT_SECONDS)
    try:
        outcome=search(row['n'],method)
        search_seconds=perf_counter()-start
        phase='verify'
        verify_start=perf_counter()
        accepted=positive_valid(row['n'],outcome)
        verify_seconds=perf_counter()-verify_start
        signal.setitimer(signal.ITIMER_REAL,0)
        if accepted:
            status,error='completed',None
        elif method=='native_brent' and outcome.get('factor') is None:
            status,error='unresolved','bounded native search returned no proper factor'
        else:
            status,error='verification_failed','strict factor multiplication check rejected result'
        if search_seconds+verify_seconds>TIMEOUT_SECONDS:
            status,error='timeout','native call or query exceeded fixed wall deadline'
    except Exception as exc:
        signal.setitimer(signal.ITIMER_REAL,0)
        elapsed=perf_counter()-start
        if phase=='search':
            search_seconds=elapsed
        else:
            verify_seconds=elapsed-search_seconds
        status='timeout' if isinstance(exc,Deadline) else 'error'
        error=f'{type(exc).__name__}: {exc}'
    finally:
        signal.setitimer(signal.ITIMER_REAL,0)
    record=dict(**row,method=method,repetition=repetition,status=status,
                search_seconds=search_seconds,verify_seconds=verify_seconds,
                total_seconds=search_seconds+(verify_seconds or 0.0))
    if status!='completed':
        record.update(failed_phase=phase,error=error)
    if type(outcome) is dict:
        for key in ('factor','cofactor','reason'):
            if key in outcome:
                record[key]=outcome[key]
        try:
            record.update(result_sha256=fingerprint(outcome),work=outcome.get('work',{}))
        except Exception as exc:
            record.update(status='diagnostic_error',failed_phase='diagnostics',error=str(exc))
    return record


def summarize(rows, inputs):
    ids={r['n'] for r in inputs}
    raw={m:{stage:[] for stage in ('search','verify','total')} for m in METHODS}
    for method in METHODS:
        for repetition in range(REPETITIONS):
            selected=[r for r in rows if r['method']==method and r['repetition']==repetition and r['n'] in ids]
            complete=len(selected)==len(ids) and all(r['status']=='completed' for r in selected)
            for stage in raw[method]:
                raw[method][stage].append(sum(r[stage+'_seconds'] for r in selected) if complete else None)
    return dict(inputs=len(ids),raw_seconds=raw,
                median_seconds={m:{s:median(v) if all(x is not None for x in v) else None
                                   for s,v in stages.items()} for m,stages in raw.items()})


def source_hashes():
    # Freeze the driver's static local import closure, including lazy imports.
    pending=[Path(__file__).stem]
    found={}
    while pending:
        name=pending.pop()
        if name in found:continue
        path=BASE/(name+'.py')
        if not path.exists():continue
        data=path.read_bytes()
        found[name]=sha256(data).hexdigest()
        for node in ast.walk(ast.parse(data)):
            if isinstance(node,ast.ImportFrom) and node.module:
                pending.append(node.module)
            elif isinstance(node,ast.Import):
                pending.extend(alias.name for alias in node.names)
    return {name+'.py':found[name] for name in sorted(found)}


def run(raw_path):
    check_manifest()
    prepared=cohort()
    try:
        native=dict(available=True,metadata=native_setup())
    except (OSError,ImportError,ValueError,RuntimeError) as exc:
        native=dict(available=False,error=f'{type(exc).__name__}: {exc}')
    metadata=dict(schema_version=1,protocol=PROTOCOL,python=platform.python_version(),
                  platform=platform.platform(),methods=list(METHODS),repetitions=REPETITIONS,
                  timeout_seconds=TIMEOUT_SECONDS,cohort=prepared,native=native,
                  manifest_sha256=sha256(MANIFEST.read_bytes()).hexdigest(),
                  protocol_sha256=sha256((BASE.parent/'factoring-discovery-protocol.md').read_bytes()).hexdigest(),
                  source_sha256=source_hashes(),
                  method_commit=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip())
    records,signatures=[],{}
    old=signal.signal(signal.SIGALRM,alarm_handler)
    try:
        with Path(raw_path).open('x') as stream:
            for repetition in range(REPETITIONS):
                for method in METHODS[repetition:]+METHODS[:repetition]:
                    for row in prepared:
                        record=timed_query(row,method,repetition,native['available'])
                        if record['status']=='completed':
                            key=(method,row['n'])
                            digest=record['result_sha256']
                            if key in signatures and signatures[key]!=digest:
                                record.update(status='nondeterministic',failed_phase='diagnostics',
                                              error='fixed-seed result changed')
                            signatures[key]=digest
                        records.append(record)
                        stream.write(json.dumps(record,sort_keys=True)+'\n')
                        stream.flush()
                    print(f'repetition {repetition+1}/{REPETITIONS}: {method} saved',flush=True)
    finally:
        signal.setitimer(signal.ITIMER_REAL,0)
        signal.signal(signal.SIGALRM,old)
    return dict(**metadata,raw_jsonl=Path(raw_path).name,queries=records,
                overall=summarize(records,prepared),
                strata={f'{size}_{family}':summarize(records,[r for r in prepared if r['size']==size and r['family']==family])
                        for size in (32,40,48) for family in ('balanced','unbalanced')})


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--raw-output',type=Path)
    parser.add_argument('--check-manifest',action='store_true')
    args=parser.parse_args()
    ensure(not args.output.exists(),'refusing to overwrite artifact')
    if args.check_manifest:
        out=check_manifest()
    else:
        raw=args.raw_output or args.output.with_suffix('.raw.jsonl')
        ensure(not raw.exists(),'refusing to overwrite raw evidence')
        out=run(raw)
    with args.output.open('x') as stream:
        json.dump(out,stream,sort_keys=True,indent=2)
        stream.write('\n')
