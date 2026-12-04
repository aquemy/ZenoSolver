"""Independent saved-record audit for resident arithmetic; never runs a solver."""
import argparse
import ast
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
import json
from math import gcd, isqrt, isfinite
from pathlib import Path
from statistics import median
import subprocess

from factoring_fine_cover_native_search import verify_prepared

BASE=Path(__file__).resolve().parent
ROOT=BASE.parents[2]
METHODS=('resident','flint_brent')
PHASES=('precheck','order_table','lookup_prepare','giant_traversal','polynomial','gcd_recovery','receipt_check_cleanup')
HISTORICAL=('factoring_native_manifest.json','factoring_native_timings.json','factoring_fine_cover_native_manifest.json','factoring_fine_cover_native_results.json')


def require(ok,why='resident audit mismatch'):
    if not ok:raise ValueError(why)
def canonical(x):return json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False)
def same(a,b):return canonical(a)==canonical(b)
def fingerprint(x):return sha256(canonical(x).encode()).hexdigest()
def digest(p):return sha256(Path(p).read_bytes()).hexdigest()
def parse(data):
    def pairs(items):
        d={}
        for k,v in items:require(k not in d,'duplicate JSON key');d[k]=v
        return d
    def bad(x):raise ValueError('nonfinite JSON')
    return json.loads(data,object_pairs_hook=pairs,parse_constant=bad)
def read(p):return parse(Path(p).read_bytes())
def positive(x):return type(x) is int and x>0


def closure():
    queue=[BASE/'factoring_resident_experiment.py'];seen=set()
    while queue:
        path=queue.pop()
        if path in seen:continue
        seen.add(path)
        for n in ast.walk(ast.parse(path.read_text())):
            modules=[s.name for s in n.names] if isinstance(n,ast.Import) else [n.module] if isinstance(n,ast.ImportFrom) and n.module else []
            for name in modules:
                child=BASE/(name.split('.')[0]+'.py')
                if child.exists():queue.append(child)
    seen.update((BASE/'factoring_resident_driver.cpp',BASE/'native/factoring_kernel.hpp',BASE/'native/factoring_common.hpp',BASE.parent/'factoring-resident-protocol.md'))
    return {str(p.relative_to(ROOT)):digest(p) for p in sorted(seen)}



def profile_clone_sha256():
    """Check the build's derived clone against the unchanged batch function."""
    original=(BASE/'native/factoring_kernel.hpp').read_text()
    begin=original.index('inline KernelResult batch(')
    end=original.rindex('\n}  // namespace zf')
    clone=original[begin:end]
    inserts=(
        ('    using namespace kernel_detail;', '    fr::Guard timing_guard;\n    using namespace kernel_detail;'),
        ('    const auto size = checked_size(isqrtz(total_z - 1) + 1);', '    fr::mark(1);\n    const auto size = checked_size(isqrtz(total_z - 1) + 1);'),
        ('    check_vector<std::pair<Z, std::size_t>>(babies.size());', '    fr::mark(2);\n    check_vector<std::pair<Z, std::size_t>>(babies.size());'),
        ('    giants.reserve(giant_bound);', '    giants.reserve(giant_bound);\n    fr::mark(3);'),
        ('    const auto polynomial = product_polynomial(giants, n, &work);', '    fr::mark(4);\n    const auto polynomial = product_polynomial(giants, n, &work);'),
        ('    for (std::size_t index = 0; index < babies.size(); ++index) {', '    fr::mark(5);\n    for (std::size_t index = 0; index < babies.size(); ++index) {'))
    for old,new in inserts:
        require(clone.count(old)==1,'profile marker anchor changed')
        clone=clone.replace(old,new)
    return sha256(('#pragma once\nnamespace fr_profile {\nusing namespace zf;\n'+clone+'\n}\n').encode()).hexdigest()


def check_build(build):
    expected={name:digest(BASE/name) for name in ('factoring_resident_driver.cpp','native/factoring_common.hpp','native/factoring_kernel.hpp')}
    require(same(build['source_sha256'],expected),'native build source closure changed')
    require(build['profile_source_sha256']==profile_clone_sha256(),'generated profile source changed')


def old_outcome(data,method,n):
    rows=[q for q in data['queries'] if q['method']==method and q['n']==n]
    require(len(rows)==5 and all(q['status']=='completed' for q in rows),'historical query census changed')
    keys={q['result_sha256'] for q in rows};require(len(keys)==1,'unstable historical output')
    key=next(iter(keys));value=data['outcomes'][key];require(key==fingerprint(value),'historical output hash changed');return value,key


def coarse_rows(n,panels):
    # M=2,r=1 gives slope1,ybase=N mod4. No optimizer or preparation is invoked.
    left=2;limit=isqrt(n);raw=[]
    for row in panels:
        right=min(2*left-1,limit)
        require(row['left']==left and row['right']==right,'coarse cover gap')
        if left==right:
            require(row['kind']=='singleton' and n%left!=0,'bad singleton')
        else:
            a,b=row['normal'];require(type(a) is int and type(b) is int and gcd(a,b)==1,'nonprimitive normal')
            A=2*a-b;constant=A+b*(n%4)
            vertices=((Fraction(left),Fraction(n,left)),(Fraction(right),Fraction(n,right)),(Fraction(2*left*right,left+right),Fraction(2*n,left+right)))
            values=[(A*x+b*y-constant)/4 for x,y in vertices]
            low,high=min(values),max(values);lo=-((-low.numerator)//low.denominator);hi=high.numerator//high.denominator
            require(row['lower']==lo and row['upper']==hi,'coarse interval geometry changed')
            raw.append((A,b,4*lo+constant,max(0,hi-lo+1)))
        left*=2
    require(left>limit,'incomplete cover')
    units=[(x,y) for x in (1,2) for y in (1,2) if x*y%3==n%3]
    selected=[]
    for a,b,c,k in raw:
        for r in range(min(3,k)):
            if any((a*x+b*y-c-4*r)%3==0 for x,y in units):selected.append([a,b,c+4*r,(k-1-r)//3+1])
    return selected


def check_manifest(manifest):
    require(manifest['schema']=='resident_manifest_v1' and manifest['development_reuse'] is True,'bad manifest')
    require(same(manifest['historical_sha256'],{p:digest(BASE/p) for p in HISTORICAL}),'historical inputs changed')
    expected=[]
    for group,old_manifest,old_data,method,baseline in (
        ('coarse',HISTORICAL[0],HISTORICAL[1],'native_screen','native_brent'),
        ('cf',HISTORICAL[2],HISTORICAL[3],'cf_coalesced','flint_brent')):
        labels=read(BASE/old_manifest)['rows'];source=read(BASE/old_data)
        require(same([{k:r[k] for k in ('n','size','family','sample')} for r in labels],source['cohort']),'old cohort identity changed')
        for label in labels:
            n=label['n'];require(type(n) is int and label['p']*label['q']==n,'bad factor label')
            out,ohash=old_outcome(source,method,n);ref,rhash=old_outcome(source,baseline,n)
            if group=='coarse':
                rows=coarse_rows(n,out['panels']);reason=out['reason'].removeprefix('kernel_')
                k=dict(factor=out['factor'],status='factor',reason=None if reason=='order_gcd' else reason,work=out['work']['kernel'])
            else:
                require(verify_prepared(n,out['prepared']),'CF preparation invalid')
                rows=out['prepared']['selected'];k=out['kernel']
            expected.append(dict(id=f"{group}-{label['size']}-{label['family']}-{label['sample']}",cohort=group,n=n,
                size=label['size'],family=label['family'],sample=label['sample'],rows=rows,rows_sha256=fingerprint(rows),
                expected_kernel=k,expected_brent=ref,historical_outcome_sha256=ohash,historical_brent_sha256=rhash))
    require(len(expected)==104 and len({r['n'] for r in expected})==104 and same(expected,manifest['rows']),'saved row construction changed')
    return expected


def sequence(cases):
    output=[]
    for rep in range(5):
        for index,case in enumerate(cases):
            for method in (METHODS if (index+rep)%2==0 else METHODS[::-1]):
                output.append((case,method,rep))
    return output


def validate_row(row,case,method,profile=False):
    require(row['input_id']==case['id'] and row['cohort']==case['cohort'] and type(row['n']) is int and row['n']==case['n'],'query identity changed')
    expected_method='resident_profile' if profile else method
    require(row['method']==expected_method,'method label changed')
    status=row['status'];require(status in ('completed','timeout','error','budget_exhausted'),'unknown status')
    if status=='budget_exhausted':
        require(all(row[k] is None for k in ('wall_ns','cpu_ns','outcome','result_sha256','phases_ns','call_limit_seconds','wrapper_observed_ns')),'budget failure carries invented outcome')
        return
    require(type(row['call_limit_seconds']) in (int,float) and isfinite(row['call_limit_seconds']) and 0<row['call_limit_seconds']<=2,'call budget changed')
    require(positive(row['wrapper_observed_ns']),'failed call lacks outer elapsed time')
    if row['outcome'] is not None:require(row['result_sha256']==fingerprint(row['outcome']),'outcome digest changed')
    else:require(row['result_sha256'] is None,'digest without retained outcome')
    for field in ('wall_ns','cpu_ns'):
        require(row[field] is None or positive(row[field]),'nonpositive retained duration')
    if status!='completed':return
    require(positive(row['wall_ns']) and positive(row['cpu_ns']) and row['wall_ns']<=row['call_limit_seconds']*1e9,'completed duration invalid')
    require(row['wrapper_observed_ns']>=row['wall_ns'],'inner clock exceeds wrapper observation')
    expected=case['expected_kernel'] if method=='resident' else case['expected_brent']
    require(same(row['outcome'],expected),'factor/status/logical counters changed')
    factor=row['outcome']['factor'];require(type(factor) is int and 1<factor<case['n'] and case['n']%factor==0,'invalid proper factor')
    if profile:
        require(type(row['phases_ns']) is dict and set(row['phases_ns'])==set(PHASES),'profile phases changed')
        require(all(type(v) is int and v>=0 for v in row['phases_ns'].values()) and sum(row['phases_ns'].values())==row['wall_ns'],'profile does not reconcile')
    else:require(row['phases_ns'] is None,'primary sample contains profile clocks')


def summaries(records,cases):
    statuses=dict(Counter(r['status'] for r in records));per_input=[]
    for case in cases:
        methods={}
        for method in METHODS:
            q=[r for r in records if r['input_id']==case['id'] and r['method']==method]
            require(len(q)==5,'missing repetitions');complete=all(r['status']=='completed' for r in q)
            if complete:require(len({r['result_sha256'] for r in q})==1,'nondeterministic outcomes')
            stats={}
            for stage in ('wall','cpu'):
                vals=[r[stage+'_ns'] for r in q] if complete else []
                stats[stage+'_ns']=None if not complete else dict(min=min(vals),median=median(vals),max=max(vals))
            methods[method]=dict(statuses=[r['status'] for r in q],**stats)
        per_input.append(dict(id=case['id'],cohort=case['cohort'],n=case['n'],size=case['size'],family=case['family'],methods=methods))
    groups=[]
    for fields in ((),('cohort',),('cohort','size','family')):
        for values in sorted({tuple(r[k] for k in fields) for r in cases}):
            select=dict(zip(fields,values));items=[r for r in per_input if all(r[k]==v for k,v in select.items())];ids={r['id'] for r in items}
            methods={}
            for method in METHODS:
                q=[r for r in records if r['input_id'] in ids and r['method']==method]
                ok=all(r['status']=='completed' for r in q)
                totals={stage:[sum(r[stage+'_ns'] for r in q if r['repetition']==rep) for rep in range(5)] for stage in ('wall','cpu')} if ok else None
                methods[method]=dict(complete=ok,totals_ns=totals,median_total_ns=None if not ok else {k:median(v) for k,v in totals.items()})
            ok=all(m['complete'] for m in methods.values())
            ratio=methods['resident']['median_total_ns']['wall']/methods['flint_brent']['median_total_ns']['wall'] if ok else None
            wins=sum(r['methods']['resident']['wall_ns']['median']<r['methods']['flint_brent']['wall_ns']['median'] for r in items) if ok else None
            groups.append(dict(selection=select,inputs=len(items),methods=methods,complete=ok,resident_over_flint=ratio,input_median_wins=wins,
                fused_prototype_gate=None if not ok else ratio<=.5 and 4*wins>=3*len(items),
                interface_only_ten_percent_gate_excluded=None if not ok else ratio>.9))
    return dict(statuses=statuses,per_input=per_input,groups=groups)


def audit_records(data,journal,cases):
    require(data['schema']=='resident_results_v1','result schema changed')
    require(same(journal,[dict(kind=kind,record=r) for kind,key in (('primary','records'),('profile','profiles')) for r in data[key]]),'journal/final mismatch')
    require(len(data['records'])==1040 and len(data['profiles'])==104,'planned query census changed')
    for key in ('records','profiles'):
        exhausted=False
        for row in data[key]:
            require(not exhausted or row['status']=='budget_exhausted','phase resumed after budget exhaustion')
            exhausted=exhausted or row['status']=='budget_exhausted'
    for row,(case,method,rep) in zip(data['records'],sequence(cases)):
        require(type(row['repetition']) is int and row['repetition']==rep,'query rotation changed');validate_row(row,case,method)
    for row,case in zip(data['profiles'],cases):
        require(type(row['repetition']) is int and row['repetition']==0,'profile repetition changed');validate_row(row,case,'resident',True)
    expected=summaries(data['records'],cases);require(same(data['summary'],expected),'derived summary/gates changed')
    return expected


def corruption_checks(data,journal,cases):
    names=[];skipped=[]
    def reject(name,d,j):
        try:audit_records(d,j,cases)
        except (ArithmeticError,ValueError,TypeError,KeyError):names.append(name)
        else:raise ValueError('corruption escaped: '+name)
    reject('missing_journal_row',data,journal[:-1])
    changed=list(journal);changed[0],changed[1]=changed[1],changed[0];reject('reordered_journal',data,changed)
    changed=list(journal);changed[1]=changed[0];reject('duplicated_journal_row',data,changed)
    available=any(r['method']=='resident' and r['status']=='completed' for r in data['records'])
    for name,mutate in (() if not available else (
        ('nonpositive_time',lambda r:r.update(wall_ns=0)),
        ('boolean_time',lambda r:r.update(wall_ns=True)),
        ('invalid_factor',lambda r:r['outcome'].update(factor=1)),
        ('changed_kernel_counter',lambda r:r['outcome']['work'].update(gcds=123456789)))):
        d=deepcopy(data);row=next(r for r in d['records'] if r['method']=='resident' and r['status']=='completed');mutate(row)
        if row['outcome'] is not None:row['result_sha256']=fingerprint(row['outcome'])
        j=[dict(kind=kind,record=r) for kind,key in (('primary','records'),('profile','profiles')) for r in d[key]];reject(name,d,j)
    if not available:skipped.extend(('nonpositive_time','boolean_time','invalid_factor','changed_kernel_counter'))
    d=deepcopy(data);g=next(x for x in d['summary']['groups'] if x['selection']=={'cohort':'coarse'});g['fused_prototype_gate']=not g['fused_prototype_gate'];reject('changed_gate',d,journal)
    for key in ('records','profiles'):
        candidates=[i for i,r in enumerate(data[key][:-1]) if r['status']!='budget_exhausted' and any(x['status']!='budget_exhausted' for x in data[key][i+1:])]
        if not candidates:skipped.append('resumed_'+key);continue
        d=deepcopy(data);row=d[key][candidates[0]];row['status']='budget_exhausted'
        for field in ('wall_ns','cpu_ns','outcome','result_sha256','phases_ns','call_limit_seconds','wrapper_observed_ns'):row[field]=None
        d['summary']=summaries(d['records'],cases)
        j=[dict(kind=kind,record=r) for kind,label in (('primary','records'),('profile','profiles')) for r in d[label]]
        reject('resumed_'+key,d,j)
    return dict(rejected=len(names),cases=names,skipped=skipped)


def audit(result_path,freeze_path,manifest_path,git_check=False,runtime_check=False):
    paths=dict(results=Path(result_path).resolve(),freeze=Path(freeze_path).resolve(),manifest=Path(manifest_path).resolve(),controls=BASE/'factoring_resident_controls_results.json')
    paths['journal']=Path(str(paths['results'])+'.jsonl')
    d=read(paths['results']);f=read(paths['freeze']);m=read(paths['manifest']);c=read(paths['controls'])
    require(f['schema']=='resident_freeze_v1' and f['before_timing'] is True,'freeze missing')
    require(d['freeze_sha256']==digest(paths['freeze']) and d['manifest_sha256']==digest(paths['manifest']) and d['raw_sha256']==digest(paths['journal']),'evidence chain changed')
    require(f['manifest_sha256']==digest(paths['manifest']) and f['controls_sha256']==digest(paths['controls']),'pre-timing inputs changed')
    require(same(f['source_sha256'],closure()),'transitive source closure changed')
    require(same(f['historical_sha256'],{p:digest(BASE/p) for p in HISTORICAL}),'historical artifacts changed')
    require(same({k:f[k] for k in ('primary_repetitions','profile_repetitions','call_limit_seconds','primary_phase_limit_seconds','profile_phase_limit_seconds','primary_planned','profile_planned')},dict(primary_repetitions=5,profile_repetitions=1,call_limit_seconds=2,primary_phase_limit_seconds=30,profile_phase_limit_seconds=30,primary_planned=1040,profile_planned=104)),'frozen budgets changed')
    require(f['flint']['library_version']=='3.3.1' and f['flint']['max_tries']==8 and f['flint']['max_iters']==1<<20 and f['flint']['seeds']==[1234567,89101112],'baseline changed')
    cases=check_manifest(m)
    receipt_hash=sha256();exits=Counter()
    for case in cases:
        receipt_hash.update(canonical(dict(kernel=case['expected_kernel'],wall_ns=None,cpu_ns=None,phases_ns=None)).encode())
        exits[case['cohort'],case['expected_kernel']['reason'] or 'order_gcd']+=1
    expected_controls=dict(schema='resident_controls_v1',status='passed',cases=104,profile_equivalences=104,invalid_inputs=6,
        outcomes_sha256=receipt_hash.hexdigest(),exits=[dict(cohort=k[0],reason=k[1],count=v) for k,v in sorted(exits.items())])
    require(same(c,expected_controls),'untimed controls disagree with historical outcomes')
    built=f['resident']['build'];check_build(built)
    raw=paths['journal'].read_bytes();require(raw.endswith(b'\n') and all(x.strip() for x in raw.splitlines()),'unfinished journal')
    journal=[parse(line) for line in raw.splitlines()];s=audit_records(d,journal,cases)
    corrupt=corruption_checks(d,journal,cases)
    # Synthetic censored records must remain auditable with unavailable gates.
    # They are audit fixtures only; they do not replace any measured evidence.
    censored=[]
    for status in ('budget_exhausted','error','timeout'):
        fixture=deepcopy(d)
        for key in ('records','profiles'):
            for row in fixture[key]:
                row.update(status=status,wall_ns=None,cpu_ns=None,outcome=None,result_sha256=None,phases_ns=None,
                    call_limit_seconds=None if status=='budget_exhausted' else 2,
                    wrapper_observed_ns=None if status=='budget_exhausted' else 1)
        fixture['summary']=summaries(fixture['records'],cases)
        stream=[dict(kind=kind,record=row) for kind,key in (('primary','records'),('profile','profiles')) for row in fixture[key]]
        check=audit_records(fixture,stream,cases)
        require(all(g['fused_prototype_gate'] is None and g['resident_over_flint'] is None for g in check['groups']),'censored fixture became ranked')
        # Exercises the formerly unsafe sample lookup on a fully censored run.
        check_corrupt=corruption_checks(fixture,stream,cases)
        require('invalid_factor' in check_corrupt['skipped'],'censored sample mutations were not skipped')
        censored.append(status)
    corrupt['fully_censored_fixtures_accepted']=censored
    for name,change in (
        ('changed_build_source',lambda b:b['source_sha256'].update({'native/factoring_kernel.hpp':'0'*64})),
        ('missing_build_source',lambda b:b['source_sha256'].pop('native/factoring_kernel.hpp')),
        ('changed_profile_clone',lambda b:b.update(profile_source_sha256='0'*64))):
        altered=deepcopy(built);change(altered)
        try:check_build(altered)
        except (ValueError,KeyError):corrupt['cases'].append(name);corrupt['rejected']+=1
        else:raise ValueError('build corruption escaped: '+name)
    checked=0
    if git_check:
        for name,sha in f['source_sha256'].items():
            require(sha256(subprocess.check_output(['git','show',f['method_commit']+':'+name],cwd=ROOT)).hexdigest()==sha,'method Git blob changed');checked+=1
        for key in ('manifest','controls'):
            require(sha256(subprocess.check_output(['git','show',f['method_commit']+':'+str(paths[key].relative_to(ROOT))],cwd=ROOT)).hexdigest()==digest(paths[key]),'frozen Git artifact changed');checked+=1
    if runtime_check:
        b=f['resident']['build'];require(digest(f['resident']['library_path'])==b['binary_sha256'],'original binary changed')
        for v in [*b['headers'].values(),*b['dependencies']]:require(digest(v['path'])==v['sha256'],'original GMP changed')
        require(digest(f['flint']['library_path'])==f['flint']['library_sha256'],'original FLINT changed')
        parent=Path(f['flint']['library_path']).parent
        for v in f['flint']['dependencies']:require(digest(parent/v['name'])==v['sha256'],'original FLINT dependency changed')
    phases=[]
    for group in ('coarse','cf'):
        rows=[r for r in d['profiles'] if r['cohort']==group];complete=all(r['status']=='completed' for r in rows)
        times={p:sum(r['phases_ns'][p] for r in rows) for p in PHASES} if complete else None
        total=sum(r['wall_ns'] for r in rows) if complete else None
        phases.append(dict(cohort=group,inputs=len(rows),complete=complete,total_profile_wall_ns=total,
            phase_totals_ns=times,phase_shares=None if not complete else {p:v/total for p,v in times.items()},
            exit_counts=dict(Counter(r['outcome']['reason'] or 'order_gcd' for r in rows if r['status']=='completed'))))
    return dict(schema='resident_audit_v1',status='passed',artifacts_sha256={k:digest(p) for k,p in paths.items()},
        source_files=len(f['source_sha256']),git_blobs_checked=checked,original_runtime_hashes_checked=runtime_check,
        primary_queries=len(d['records']),profile_queries=len(d['profiles']),primary_statuses=s['statuses'],
        profile_statuses=dict(Counter(r['status'] for r in d['profiles'])),corruptions=corrupt,
        cohort_gates=[g for g in s['groups'] if len(g['selection'])==1],profile=phases,
        limitations=['Saved-record audit; no historical timing is reconstructed or repeated.',
            'Resident rows, storage, text transport and acquisition are excluded; this is not a complete factorer.',
            'Work-map counters and allocations remain inside the unchanged kernel.',
            'Profile instrumentation overhead remains inside attributed phases.',
            'The asymmetrical resident-versus-complete-FLINT comparison favors the research kernel.',
            'Native deadlines are soft; observed failed calls are retained and never ranked as zero.',
            'Only each complete cohort gate can support its development decision; combined or stratum figures do not override it.'])


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--input',type=Path,default=BASE/'factoring_resident_results.json')
    p.add_argument('--freeze',type=Path,default=BASE/'factoring_resident_freeze.json')
    p.add_argument('--manifest',type=Path,default=BASE/'factoring_resident_manifest.json')
    p.add_argument('--verify-git',action='store_true');p.add_argument('--verify-runtime',action='store_true');p.add_argument('--output',type=Path)
    args=p.parse_args();value=audit(args.input,args.freeze,args.manifest,args.verify_git,args.verify_runtime)
    text=json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n'
    if args.output:
        with args.output.open('x') as stream:stream.write(text)
    else:print(text,end='')


if __name__=='__main__':main()
