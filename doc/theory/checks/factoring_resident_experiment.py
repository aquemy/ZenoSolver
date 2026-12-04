"""Bounded resident-row diagnostic. Never edits historical methods or timings.

Resident primary clocks exclude row acquisition/storage and Python/text transport;
the pinned FLINT primary clock is its complete existing Python adapter call plus
strict verification. This optimistic asymmetry tests headroom, not a complete win.
"""
import argparse
import ast
import ctypes
from hashlib import sha256
import json
from math import isfinite, isqrt
import os
from pathlib import Path
import platform
import shlex
import signal
from statistics import median
import subprocess
import sys
import time

import factoring_native_baseline as brent
from factoring_fine_cover_native_search import verify_prepared
from factoring_progressive_batching import _checked_layer
from factoring_symbolic import lattice_for_residue

BASE=Path(__file__).resolve().parent
ROOT=BASE.parents[2]
PROTOCOL=BASE.parent/'factoring-resident-protocol.md'
NATIVE=BASE/'native'
METHODS=('resident','flint_brent')
REPETITIONS=5
CALL_LIMIT=2
PHASE_LIMIT=30
PHASES=('precheck','order_table','lookup_prepare','giant_traversal','polynomial','gcd_recovery','receipt_check_cleanup')
HISTORICAL=('factoring_native_manifest.json','factoring_native_timings.json',
            'factoring_fine_cover_native_manifest.json','factoring_fine_cover_native_results.json')
LIB=None
META=None


def require(ok,message='invalid diagnostic evidence'):
    if not ok:raise ValueError(message)


def canonical(value):return json.dumps(value,sort_keys=True,separators=(',',':'),allow_nan=False)
def fingerprint(value):return sha256(canonical(value).encode()).hexdigest()
def digest(path):return sha256(Path(path).read_bytes()).hexdigest()
def exact(a,b):return canonical(a)==canonical(b)
def read(path):
    def unique(items):
        result={}
        for k,v in items:
            require(k not in result,'duplicate JSON key');result[k]=v
        return result
    def bad(value):raise ValueError('nonfinite JSON constant')
    return json.loads(Path(path).read_text(),object_pairs_hook=unique,parse_constant=bad)
def write(path,value):
    with Path(path).open('x') as stream:json.dump(value,stream,sort_keys=True,indent=2,allow_nan=False);stream.write('\n')


def source_hashes():
    pending=[Path(__file__).resolve()]; seen=set()
    while pending:
        path=pending.pop()
        if path in seen:continue
        seen.add(path)
        for node in ast.walk(ast.parse(path.read_text())):
            names=[x.name for x in node.names] if isinstance(node,ast.Import) else [node.module] if isinstance(node,ast.ImportFrom) and node.module else []
            for name in names:
                child=BASE/(name.split('.')[0]+'.py')
                if child.is_file() and child not in seen:pending.append(child)
    seen.update((BASE/'factoring_resident_driver.cpp',NATIVE/'factoring_common.hpp',NATIVE/'factoring_kernel.hpp',PROTOCOL))
    return {str(p.relative_to(ROOT)):digest(p) for p in sorted(seen)}


def profile_source():
    source=(NATIVE/'factoring_kernel.hpp').read_text()
    body=source[source.index('inline KernelResult batch('):source.rindex('\n}  // namespace zf')]
    changes=(('    using namespace kernel_detail;','    fr::Guard timing_guard;\n    using namespace kernel_detail;'),
             ('    const auto size = checked_size(isqrtz(total_z - 1) + 1);','    fr::mark(1);\n    const auto size = checked_size(isqrtz(total_z - 1) + 1);'),
             ('    check_vector<std::pair<Z, std::size_t>>(babies.size());','    fr::mark(2);\n    check_vector<std::pair<Z, std::size_t>>(babies.size());'),
             ('    giants.reserve(giant_bound);','    giants.reserve(giant_bound);\n    fr::mark(3);'),
             ('    const auto polynomial = product_polynomial(giants, n, &work);','    fr::mark(4);\n    const auto polynomial = product_polynomial(giants, n, &work);'),
             ('    for (std::size_t index = 0; index < babies.size(); ++index) {','    fr::mark(5);\n    for (std::size_t index = 0; index < babies.size(); ++index) {'))
    for old,new in changes:
        require(body.count(old)==1,'frozen profile anchor changed');body=body.replace(old,new)
    return '#pragma once\nnamespace fr_profile {\nusing namespace zf;\n'+body+'\n}\n'


def build(path):
    path=Path(path).resolve(); side=Path(str(path)+'.json'); generated=path.parent/(path.name+'.profile.hpp')
    require(not path.exists() and not side.exists() and not generated.exists(),'build outputs exist')
    # The unique include directory prevents any source-tree mutation.
    include=path.parent/(path.name+'.include');include.mkdir()
    header=include/'factoring_resident_profile.hpp';header.write_text(profile_source())
    compiler=os.environ.get('CXX','c++')
    flags=shlex.split(subprocess.check_output(['pkg-config','--cflags','--libs','gmpxx'],text=True))
    command=[compiler,'-std=c++17','-O3','-DNDEBUG','-fPIC','-shared','-I'+str(BASE),'-I'+str(include),str(BASE/'factoring_resident_driver.cpp'),'-o',str(path),*flags]
    subprocess.run(command,check=True)
    cflags=shlex.split(subprocess.check_output(['pkg-config','--cflags','gmpxx'],text=True))
    deps=subprocess.check_output([compiler,'-std=c++17','-M','-x','c++','-',*cflags],input='#include <gmpxx.h>\n',text=True)
    headers={Path(x).name:Path(x).resolve() for x in shlex.split(deps.replace('\\\n',' ')) if Path(x).name in ('gmp.h','gmpxx.h') and Path(x).is_file()}
    require(set(headers)=={'gmp.h','gmpxx.h'},'GMP header discovery failed')
    libdir=Path(subprocess.check_output(['pkg-config','--variable=libdir','gmp'],text=True).strip())
    libs=sorted({p.resolve() for p in libdir.glob('libgmp*') if p.is_file() and ('.so' in p.name or p.suffix=='.dylib')})
    value=dict(schema='resident_build_v1',command=command,compiler=subprocess.check_output([compiler,'--version'],text=True).splitlines()[0],
        source_sha256={str(p.relative_to(BASE)):digest(p) for p in (BASE/'factoring_resident_driver.cpp',NATIVE/'factoring_common.hpp',NATIVE/'factoring_kernel.hpp')},
        profile_source_sha256=sha256(profile_source().encode()).hexdigest(),binary_sha256=digest(path),
        headers={k:dict(path=str(p),sha256=digest(p)) for k,p in sorted(headers.items())},
        dependencies=[dict(path=str(p),sha256=digest(p)) for p in libs])
    write(side,value);return value


def setup(path):
    global LIB,META
    path=Path(path).resolve();value=read(str(path)+'.json')
    require(value['binary_sha256']==digest(path),'native diagnostic binary changed')
    require(exact(value['source_sha256'],{name:digest(BASE/name) for name in value['source_sha256']}),'native diagnostic source changed')
    require(value['profile_source_sha256']==sha256(profile_source().encode()).hexdigest(),'derived profile changed')
    for record in [*value['headers'].values(),*value['dependencies']]:require(digest(record['path'])==record['sha256'],'GMP dependency changed')
    require(ctypes.sizeof(ctypes.c_ulong)==8 and ctypes.sizeof(ctypes.c_void_p)==8,'64-bit ABI required')
    library=ctypes.CDLL(str(path))
    for name,args,result in (('fr_create',[ctypes.c_char_p,ctypes.c_char_p],ctypes.c_void_p),
        ('fr_run',[ctypes.c_void_p,ctypes.c_int],ctypes.c_void_p),('fr_destroy',[ctypes.c_void_p],None),
        ('fr_free',[ctypes.c_void_p],None),('fr_error',[],ctypes.c_char_p)):
        f=getattr(library,name);f.argtypes=args;f.restype=result
    LIB=library;META=dict(library_path=str(path),build=value);return META


def handle(n,rows):
    require(type(n) is int and 3<=n<1<<64 and type(rows) is list,'invalid resident input')
    require(all(type(row) is list and len(row)==4 and all(type(x) is int for x in row) and (row[0] or row[1]) and row[3]>=0 for row in rows),'invalid resident row')
    text=str(len(rows))+'\n'+'\n'.join(' '.join(map(str,row)) for row in rows)
    value=LIB.fr_create(str(n).encode(),text.encode());require(value is not None,LIB.fr_error().decode());return value


def resident(pointer,mode):
    result=LIB.fr_run(pointer,mode);require(result is not None,'null native receipt')
    try:value=json.loads(ctypes.string_at(result))
    finally:LIB.fr_free(result)
    require('error' not in value,str(value));return value


def selected_rows(n,raw):
    pairs=[(x,y) for x in (1,2) for y in (1,2) if x*y%3==n%3]
    return [[a,b,c+4*r,1+(k-1-r)//3] for a,b,c,k in raw for r in range(min(3,k))
            if any((a*x+b*y-c-4*r)%3==0 for x,y in pairs)]


def _historical_outcome(document,method,n):
    rows=[r for r in document['queries'] if r['method']==method and r['n']==n]
    require(len(rows)==5 and all(r['status']=='completed' for r in rows),'historical result missing')
    require(len({r['result_sha256'] for r in rows})==1,'historical outcome unstable')
    key=rows[0]['result_sha256'];out=document['outcomes'][key]
    require(fingerprint(out)==key,'historical outcome digest changed');return out,key


def cohort():
    result=[]
    for label,manifest_name,timing_name,method,reference in (
        ('coarse','factoring_native_manifest.json','factoring_native_timings.json','native_screen','native_brent'),
        ('cf','factoring_fine_cover_native_manifest.json','factoring_fine_cover_native_results.json','cf_coalesced','flint_brent')):
        manifest=read(BASE/manifest_name);timing=read(BASE/timing_name)
        require(exact([{k:r[k] for k in ('family','n','sample','size')} for r in manifest['rows']],timing['cohort']),'historical manifest/cohort mismatch')
        for sample in manifest['rows']:
            n=sample['n'];require(type(n) is int and type(sample['p']) is int and type(sample['q']) is int and sample['p']*sample['q']==n,'invalid historical label')
            out,key=_historical_outcome(timing,method,n);baseline,bkey=_historical_outcome(timing,reference,n)
            if label=='cf':
                require(verify_prepared(n,out['prepared']),'CF geometry/mask verification failed')
                selected=out['prepared']['selected'];expected=out['kernel']
            else:
                lattice=lattice_for_residue(n,2,1);left=2;raw=[];limit=isqrt(n)
                for descriptor in out['panels']:
                    right=min(2*left-1,limit);row=_checked_layer(n,lattice,descriptor,left,right)
                    if row is not None:raw.append(row)
                    left*=2
                require(left>limit and out['fallback'] is None,'incomplete coarse panel cover')
                selected=selected_rows(n,raw)
                reason=out['reason'].removeprefix('kernel_')
                expected=dict(status='factor',factor=out['factor'],reason=None if reason=='order_gcd' else reason,work=out['work']['kernel'])
            require(expected['status']=='factor' and expected['factor']==out['factor'] and 1<out['factor']<n and n%out['factor']==0,'historical kernel outcome not positive')
            result.append(dict(id=f"{label}-{sample['size']}-{sample['family']}-{sample['sample']}",cohort=label,
                n=n,size=sample['size'],family=sample['family'],sample=sample['sample'],rows=selected,
                rows_sha256=fingerprint(selected),expected_kernel=expected,expected_brent=baseline,
                historical_outcome_sha256=key,historical_brent_sha256=bkey))
    require(len(result)==104 and len({r['n'] for r in result})==104,'development cohort is not104 distinct inputs')
    return dict(schema='resident_manifest_v1',development_reuse=True,rows=result,
                historical_sha256={name:digest(BASE/name) for name in HISTORICAL})


def controls(manifest):
    require(exact(manifest,cohort()),'resident manifest changed');combined=sha256();counts={}
    for row in manifest['rows']:
        p=handle(row['n'],row['rows'])
        try:
            plain=resident(p,0);profile=resident(p,3)
            require(exact(plain,profile),'derived profile altered arithmetic')
            require(exact(plain,dict(kernel=row['expected_kernel'],wall_ns=None,cpu_ns=None,phases_ns=None)),'resident arithmetic differs from historical result')
            combined.update(canonical(plain).encode());reason=plain['kernel']['reason'] or 'order_gcd'
            counts[(row['cohort'],reason)]=counts.get((row['cohort'],reason),0)+1
        finally:LIB.fr_destroy(p)
    invalid=0
    for n,rows in ((True,[]),(1,[]),(1<<64,[]),(77,[[0,0,1,1]]),(77,[[1,0,0,-1]]),(77,[[1,0,0,True]])):
        try:handle(n,rows)
        except ValueError:invalid+=1
        else:raise ValueError('invalid resident input accepted')
    return dict(schema='resident_controls_v1',status='passed',cases=104,profile_equivalences=104,invalid_inputs=invalid,
                outcomes_sha256=combined.hexdigest(),exits=[dict(cohort=k[0],reason=k[1],count=v) for k,v in sorted(counts.items())])


def freeze(path,manifest_path,control_path):
    manifest=read(manifest_path);require(exact(manifest,cohort()),'manifest differs from historical data')
    control=read(control_path);require(control['status']=='passed' and control['cases']==104,'controls missing')
    sources=source_hashes();commit=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    checked=dict(sources);checked[str(Path(manifest_path).resolve().relative_to(ROOT))]=digest(manifest_path)
    checked[str(Path(control_path).resolve().relative_to(ROOT))]=digest(control_path)
    for name,expected in checked.items():
        blob=subprocess.check_output(['git','show',commit+':'+name],cwd=ROOT)
        require(sha256(blob).hexdigest()==expected,'method files must be committed before freeze: '+name)
    value=dict(schema='resident_freeze_v1',before_timing=True,method_commit=commit,source_sha256=sources,
        manifest_sha256=digest(manifest_path),controls_sha256=digest(control_path),historical_sha256=manifest['historical_sha256'],
        resident=META,flint=brent.setup(),python=sys.version,platform=platform.platform(),
        primary_repetitions=REPETITIONS,profile_repetitions=1,call_limit_seconds=CALL_LIMIT,
        primary_phase_limit_seconds=PHASE_LIMIT,profile_phase_limit_seconds=PHASE_LIMIT,
        primary_planned=104*2*REPETITIONS,profile_planned=104)
    write(path,value);return value


def verify_freeze(frozen,manifest_path):
    require(frozen['schema']=='resident_freeze_v1' and frozen['before_timing'] is True,'bad freeze')
    require(exact(frozen['source_sha256'],source_hashes()) and frozen['manifest_sha256']==digest(manifest_path),'source/manifest changed')
    require(exact(frozen['resident'],META) and exact(frozen['flint'],brent.setup()),'runtime differs from freeze')
    require(exact(frozen['historical_sha256'],{name:digest(BASE/name) for name in HISTORICAL}),'historical evidence changed')


class Deadline(Exception):pass
def alarm(signum,frame):raise Deadline('soft native call deadline')


def query(row,pointer,method,mode,limit):
    old=signal.signal(signal.SIGALRM,alarm);start=time.perf_counter_ns();result=None;out=None;elapsed=None;cpu=None;phases=None
    signal.setitimer(signal.ITIMER_REAL,limit)
    try:
        if method=='resident':
            result=resident(pointer,mode);elapsed=result['wall_ns'];cpu=result['cpu_ns'];out=result['kernel'];phases=result['phases_ns']
            require(exact(out,row['expected_kernel']),'resident outcome/counters changed')
        else:
            bstart=time.perf_counter_ns();cstart=time.process_time_ns()
            out=brent.factor(row['n']);valid=brent.verify_result(row['n'],out)
            cpu=time.process_time_ns()-cstart;elapsed=time.perf_counter_ns()-bstart
            require(valid,'FLINT did not return a proper factor');result=out;phases=None
            require(exact(out,row['expected_brent']),'pinned FLINT outcome/counters changed')
        require(type(elapsed) is int and elapsed>0 and type(cpu) is int and cpu>0,'invalid elapsed time')
        status='completed' if elapsed<=limit*1e9 else 'timeout'
        return dict(status=status,wall_ns=elapsed,cpu_ns=cpu,outcome=out,phases_ns=phases,
                    result_sha256=fingerprint(out),call_limit_seconds=limit,wrapper_observed_ns=time.perf_counter_ns()-start)
    except Exception as error:
        return dict(status='timeout' if isinstance(error,Deadline) else 'error',wall_ns=elapsed,cpu_ns=cpu,
                    outcome=out,returned_receipt=result,result_sha256=None if out is None else fingerprint(out),phases_ns=phases,
                    error=type(error).__name__+': '+str(error),call_limit_seconds=limit,wrapper_observed_ns=time.perf_counter_ns()-start)
    finally:
        signal.setitimer(signal.ITIMER_REAL,0);signal.signal(signal.SIGALRM,old)


def planned(manifest):
    for repetition in range(REPETITIONS):
        for index,row in enumerate(manifest['rows']):
            for method in (METHODS if (index+repetition)%2==0 else METHODS[::-1]):
                yield row,method,repetition


def summarize(records,manifest):
    need_order=[dict(input_id=r['id'],method=m,repetition=p) for r,m,p in planned(manifest)]
    require(exact([{k:r[k] for k in ('input_id','method','repetition')} for r in records],need_order),'raw query order changed')
    by={};statuses={}
    for r in records:
        statuses[r['status']]=statuses.get(r['status'],0)+1
        if r['status']=='completed':
            require(type(r['wall_ns']) is int and r['wall_ns']>0 and type(r['cpu_ns']) is int and r['cpu_ns']>0,'bad primary time')
            require(r['wall_ns']<=r['call_limit_seconds']*1e9 and r['wall_ns']<=CALL_LIMIT*1e9,'over-budget completed row')
        by.setdefault((r['input_id'],r['method']),[]).append(r)
    per_input=[]
    for row in manifest['rows']:
        values={}
        for method in METHODS:
            samples=by[(row['id'],method)];complete=all(v['status']=='completed' for v in samples)
            require(len(samples)==REPETITIONS,'missing repetition')
            if complete:require(len({v['result_sha256'] for v in samples})==1,'nondeterministic outcomes')
            values[method]=dict(statuses=[v['status'] for v in samples],
                wall_ns=None if not complete else dict(min=min(v['wall_ns'] for v in samples),median=median(v['wall_ns'] for v in samples),max=max(v['wall_ns'] for v in samples)),
                cpu_ns=None if not complete else dict(min=min(v['cpu_ns'] for v in samples),median=median(v['cpu_ns'] for v in samples),max=max(v['cpu_ns'] for v in samples)))
        per_input.append(dict(id=row['id'],cohort=row['cohort'],n=row['n'],size=row['size'],family=row['family'],methods=values))
    groups=[]
    for key in ((),('cohort',),('cohort','size','family')):
        for identity in sorted({tuple(r[k] for k in key) for r in manifest['rows']}):
            selection=dict(zip(key,identity));subset=[r for r in per_input if all(r[k]==v for k,v in selection.items())]
            ids={r['id'] for r in subset};summary=dict(selection=selection,inputs=len(ids),methods={})
            complete=all(r['methods'][m]['wall_ns'] is not None for r in subset for m in METHODS)
            for method in METHODS:
                samples=[r for r in records if r['input_id'] in ids and r['method']==method]
                ok=all(r['status']=='completed' for r in samples)
                totals={stage:[sum(r[stage+'_ns'] for r in samples if r['repetition']==rep) for rep in range(REPETITIONS)] for stage in ('wall','cpu')} if ok else None
                summary['methods'][method]=dict(complete=ok,totals_ns=totals,
                    median_total_ns=None if not ok else {stage:median(vals) for stage,vals in totals.items()})
            summary['complete']=complete
            ratio=None if not complete else summary['methods']['resident']['median_total_ns']['wall']/summary['methods']['flint_brent']['median_total_ns']['wall']
            wins=None if not complete else sum(r['methods']['resident']['wall_ns']['median']<r['methods']['flint_brent']['wall_ns']['median'] for r in subset)
            summary.update(resident_over_flint=ratio,input_median_wins=wins,
                fused_prototype_gate=None if not complete else ratio<=.5 and 4*wins>=3*len(ids),
                interface_only_ten_percent_gate_excluded=None if not complete else ratio>.9)
            groups.append(summary)
    return dict(statuses=statuses,per_input=per_input,groups=groups)


def run(freeze_path,manifest_path,output):
    frozen=read(freeze_path);verify_freeze(frozen,manifest_path);manifest=read(manifest_path)
    require(exact(manifest,cohort()),'manifest geometry changed')
    path=Path(output);journal_path=Path(str(path)+'.jsonl');require(not path.exists() and not journal_path.exists(),'refusing to overwrite evidence')
    handles={}
    try:
        for row in manifest['rows']:handles[row['id']]=handle(row['n'],row['rows'])
        records=[];profiles=[]
        with journal_path.open('x') as journal:
            phase_start=time.monotonic()
            for row,method,repetition in planned(manifest):
                remaining=PHASE_LIMIT-(time.monotonic()-phase_start)
                result=(dict(status='budget_exhausted',wall_ns=None,cpu_ns=None,outcome=None,result_sha256=None,phases_ns=None,call_limit_seconds=None,wrapper_observed_ns=None)
                        if remaining<=0 else query(row,handles[row['id']],method,1,min(CALL_LIMIT,remaining)))
                record=dict(input_id=row['id'],cohort=row['cohort'],n=row['n'],method=method,repetition=repetition,**result)
                records.append(record);journal.write(canonical(dict(kind='primary',record=record))+'\n');journal.flush()
            phase_start=time.monotonic()
            for row in manifest['rows']:
                remaining=PHASE_LIMIT-(time.monotonic()-phase_start)
                result=(dict(status='budget_exhausted',wall_ns=None,cpu_ns=None,outcome=None,result_sha256=None,phases_ns=None,call_limit_seconds=None,wrapper_observed_ns=None)
                        if remaining<=0 else query(row,handles[row['id']],'resident',2,min(CALL_LIMIT,remaining)))
                record=dict(input_id=row['id'],cohort=row['cohort'],n=row['n'],method='resident_profile',repetition=0,**result)
                profiles.append(record);journal.write(canonical(dict(kind='profile',record=record))+'\n');journal.flush()
        result=dict(schema='resident_results_v1',freeze_sha256=digest(freeze_path),manifest_sha256=digest(manifest_path),
                    raw_sha256=digest(journal_path),records=records,profiles=profiles,summary=summarize(records,manifest))
        write(path,result);return result
    finally:
        for pointer in handles.values():LIB.fr_destroy(pointer)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--library',type=Path)
    parser.add_argument('--build',type=Path)
    parser.add_argument('--capture',action='store_true')
    parser.add_argument('--controls',action='store_true')
    parser.add_argument('--freeze',type=Path)
    parser.add_argument('--run',type=Path)
    parser.add_argument('--manifest',type=Path,default=BASE/'factoring_resident_manifest.json')
    parser.add_argument('--control-record',type=Path,default=BASE/'factoring_resident_controls_results.json')
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    require(sum(bool(v) for v in (args.build,args.capture,args.controls,args.freeze,args.run))==1,'choose one action')
    if args.build:result=build(args.build)
    elif args.capture:result=cohort();write(args.manifest,result)
    else:
        require(args.library is not None,'native diagnostic --library is required');setup(args.library)
        if args.controls:result=controls(read(args.manifest));write(args.output or args.control_record,result)
        elif args.freeze:result=freeze(args.freeze,args.manifest,args.control_record)
        else:require(args.output is not None,'run requires exclusive --output');result=run(args.run,args.manifest,args.output)
    print(canonical(dict(status='passed',action='run' if args.run else 'freeze' if args.freeze else 'controls' if args.controls else 'capture' if args.capture else 'build')))


if __name__=='__main__':main()
