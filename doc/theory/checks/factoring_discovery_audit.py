"""Independent audit of saved discovery timings; never collects replacement times."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from math import isfinite, isqrt
from pathlib import Path
from statistics import median

BASE=Path(__file__).resolve().parent
METHODS=('split_hyperbola','terminal_width16','terminal_fermat16','bounded_rho_trial','native_brent')
MANIFEST_SHA256='f3bb31e6a504ec9c27ac4c58737b62f3f60269c2638437e06a5ba850203f6213'
FAILURES={'unavailable','unresolved','verification_failed','timeout','error','diagnostic_error','nondeterministic'}


def need(condition,message):
    if not condition:raise ValueError(message)


def digest(value):
    return sha256(json.dumps(value,sort_keys=True,separators=(',',':')).encode()).hexdigest()


def proper(n,record):
    p,q=record.get('factor'),record.get('cofactor')
    return type(p) is int and type(q) is int and 1<p<n and 1<q<n and p*q==n


def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))


def audit(replay_native=False):
    manifest_bytes=(BASE/'factoring_discovery_manifest.json').read_bytes()
    need(sha256(manifest_bytes).hexdigest()==MANIFEST_SHA256,'manifest changed')
    labels=json.loads(manifest_bytes)['rows']
    need(len(labels)==48 and len({r['n'] for r in labels})==48,'invalid manifest cardinality')
    for r in labels:
        need(prime(r['p']) and prime(r['q']) and r['p']!=r['q'] and r['p']*r['q']==r['n'],'bad semiprime label')
    inputs=[{k:r[k] for k in ('size','family','sample','n')} for r in labels]
    summary_bytes=(BASE/'factoring_discovery_timings.json').read_bytes()
    raw_bytes=(BASE/'factoring_discovery_timings.raw.jsonl').read_bytes()
    doc=json.loads(summary_bytes)
    rows=[json.loads(line) for line in raw_bytes.splitlines()]
    need(doc['queries']==rows and len(rows)==1200,'missing or mismatched raw records')
    need(doc['methods']==list(METHODS) and doc['repetitions']==5 and doc['timeout_seconds']==30,'fixed methods or limits changed')
    need(doc['protocol']=='doc/theory/factoring-discovery-protocol.md','wrong protocol')
    need(sha256((BASE.parent/'factoring-discovery-protocol.md').read_bytes()).hexdigest()==doc['protocol_sha256'],'protocol changed after measurement')
    if doc['native']['available']:
        meta=doc['native']['metadata']
        need(meta['library_version']=='3.3.1' and meta['max_tries']==8 and meta['max_iters']==2**20
             and meta['seeds']==[1234567,89101112],'native method changed')
    need(doc['cohort']==inputs and doc['manifest_sha256']==MANIFEST_SHA256,'input metadata changed')
    expected=[(rep,method,row) for rep in range(5) for method in METHODS[rep:]+METHODS[:rep] for row in inputs]
    need([(r['repetition'],r['method'],{k:r[k] for k in ('size','family','sample','n')}) for r in rows]==expected,'query order changed')
    from factoring_discovery_comparison import source_hashes
    need(doc['source_sha256']==source_hashes(),'measured source closure is incomplete or changed')
    for name,expected_hash in doc['source_sha256'].items():
        need(sha256((BASE/name).read_bytes()).hexdigest()==expected_hash,f'measured source changed: {name}')
    grouped=defaultdict(list)
    for row in rows:
        status=row['status']
        need(status=='completed' or status in FAILURES,'unknown query status')
        for stage in ('search','total'):
            value=row[stage+'_seconds']
            need(type(value) is float and isfinite(value) and value>=0,'bad duration')
        v=row['verify_seconds']
        need((type(v) is float and isfinite(v) and v>=0) or (v is None and status!='completed'),'bad verify duration')
        need(row['total_seconds']==row['search_seconds']+(v or 0),'incorrect total')
        if status=='completed':
            need(proper(row['n'],row),'improper factor')
            need(row['total_seconds']<=30,'completed after deadline')
            need(type(row['work']) is dict and len(row['result_sha256'])==64,'missing diagnostics')
        else:
            need(row.get('error') and row.get('failed_phase'),'missing failure explanation')
        grouped[row['method'],row['n']].append(row)
    need(len(grouped)==240,'distinct query coverage changed')
    for records in grouped.values():
        need(len(records)==5 and {r['repetition'] for r in records}==set(range(5)),'missing repetition')
        need(len({r['result_sha256'] for r in records if r['status']=='completed'})<=1,'nondeterministic completed result')
    subsets={'overall':inputs}
    subsets.update({f'{size}_{family}':[r for r in inputs if r['size']==size and r['family']==family]
                    for size in (32,40,48) for family in ('balanced','unbalanced')})
    for key,subset in subsets.items():
        ids={r['n'] for r in subset}
        claim=doc['overall'] if key=='overall' else doc['strata'][key]
        need(claim['inputs']==len(ids),'wrong aggregate size')
        for method in METHODS:
            for stage in ('search','verify','total'):
                sums=[]
                for rep in range(5):
                    selected=[r for r in rows if r['method']==method and r['repetition']==rep and r['n'] in ids]
                    complete=len(selected)==len(ids) and all(r['status']=='completed' for r in selected)
                    sums.append(sum(r[stage+'_seconds'] for r in selected) if complete else None)
                middle=median(sums) if all(x is not None for x in sums) else None
                need(claim['raw_seconds'][method][stage]==sums,'incorrect aggregate sum')
                need(claim['median_seconds'][method][stage]==middle,'incorrect aggregate median')
    from factoring_discovery_comparison import search
    native_replay_details=None
    if replay_native:
        from factoring_native_baseline import setup
        active=setup()
        expected_native=doc['native']['metadata']
        for key in ('library_version','api','max_tries','max_iters','seeds','word_bits'):
            need(active[key]==expected_native[key],'native replay contract changed')
        native_replay_details=dict(library_sha256=active['library_sha256'],
            recorded_binary_match=active['library_sha256']==expected_native['library_sha256'],
            recorded_dependencies_match=active['dependencies']==expected_native['dependencies'])
    reproduced=[]
    for (method,n),records in grouped.items():
        good=[r for r in records if r['status']=='completed']
        if not good or (method=='native_brent' and not replay_native):continue
        outcome=search(n,method)
        need(proper(n,outcome),f'replay failed {method}/{n}')
        need(all(digest(outcome)==r['result_sha256'] and outcome['work']==r['work'] for r in good),'replayed result differs')
        reproduced.append(dict(method=method,n=n,result_sha256=digest(outcome)))
    profile_bytes=(BASE/'factoring_discovery_profile_results.json').read_bytes()
    profile_doc=json.loads(profile_bytes)
    need(profile_doc['cohort_sha256']==sha256(summary_bytes).hexdigest(),'profile input changed')
    need([r['n'] for r in profile_doc['queries']]==[r['n'] for r in inputs],'profile coverage changed')
    phase_totals=Counter()
    profile_wall=profile_bookkeeping=0
    profile_failures=[]
    expected_phases={'geometry','masks','order_checks','power_table','giant_traversal',
                     'exact_recovery','polynomial','fallback','final_verification','orchestration'}
    for record in profile_doc['queries']:
        if record['status']!='completed':
            need(record.get('error'),'profile failure lost diagnostics')
            profile_failures.append(record)
            continue
        baseline=grouped['split_hyperbola',record['n']][0]
        need(record['unchanged_result'] is True and proper(record['n'],record),'invalid profiled result')
        need(record['result_sha256']==baseline['result_sha256'] and record['work']==baseline['work'],
             'profile changed original outcome or counters')
        timing=record['profile']
        need(set(timing['phase_ns'])==expected_phases,'profile phase coverage changed')
        need(all(type(x) is int and x>=0 for x in timing['phase_ns'].values()),'invalid phase time')
        need(type(timing['bookkeeping_ns']) is int and timing['bookkeeping_ns']>=0,'invalid bookkeeping')
        need(timing['reconciliation_error_ns']==0 and timing['wall_ns']==sum(timing['phase_ns'].values())+timing['bookkeeping_ns'],
             'profile times do not reconcile')
        phase_totals.update(timing['phase_ns'])
        profile_wall+=timing['wall_ns']
        profile_bookkeeping+=timing['bookkeeping_ns']
    profile_audit=dict(queries=len(profile_doc['queries']),failures=profile_failures,
                      sha256=sha256(profile_bytes).hexdigest(),phase_ns=dict(phase_totals),
                      wall_ns=profile_wall,bookkeeping_ns=profile_bookkeeping,
                      scope='instrumented attribution; wrapper dispatch overhead remains in phases')
    medians=doc['overall']['median_seconds']
    def ratio(a,b):
        x,y=medians[a]['total'],medians[b]['total']
        return x/y if x is not None and y is not None and y>0 else None
    def wins(a,b):
        total=eligible=0
        for inp in inputs:
            ar,br=grouped[a,inp['n']],grouped[b,inp['n']]
            if all(r['status']=='completed' for r in ar+br):
                eligible+=1
                total+=median(r['total_seconds'] for r in ar)<median(r['total_seconds'] for r in br)
        return dict(wins=total,eligible=eligible)
    mechanisms={m:dict(Counter(r.get('reason','native') for r in rows if r['method']==m and r['repetition']==0)) for m in METHODS}
    return dict(schema_version=1,status='passed' if all(r['status']=='completed' for r in rows) else 'consistent_with_query_failures',raw_rows=len(rows),distinct_queries=len(grouped),
                replayed_queries=len(reproduced),native_replayed=replay_native,native_replay_details=native_replay_details,
                native_replay_contract='same pinned FLINT version, API and fixed budgets; platform binaries may differ',
                failures=[{k:r[k] for k in ('method','n','repetition','status')} for r in rows if r['status']!='completed'],
                manifest_sha256=MANIFEST_SHA256,raw_sha256=sha256(raw_bytes).hexdigest(),
                summary_sha256=sha256(summary_bytes).hexdigest(),replayed_sha256=digest(reproduced),
                ratios=dict(width_over_split=ratio('terminal_width16','split_hyperbola'),
                            fermat_over_split=ratio('terminal_fermat16','split_hyperbola'),
                            split_over_python_rho=ratio('split_hyperbola','bounded_rho_trial'),
                            split_over_native=ratio('split_hyperbola','native_brent'),
                            width_over_native=ratio('terminal_width16','native_brent')),
                per_input_wins=dict(width_over_split=wins('terminal_width16','split_hyperbola'),
                                    fermat_over_split=wins('terminal_fermat16','split_hyperbola'),
                                    width_over_fermat=wins('terminal_width16','terminal_fermat16'),
                                    split_over_native=wins('split_hyperbola','native_brent')),
                exit_mechanisms=mechanisms,profile=profile_audit)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path)
    parser.add_argument('--replay-native',action='store_true')
    args=parser.parse_args()
    encoded=json.dumps(audit(args.replay_native),indent=2,sort_keys=True)+'\n'
    if args.output:args.output.write_text(encoded)
    else:print(encoded,end='')
