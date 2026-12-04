"""Untimed differential/independent controls for the exact native implementation.

Uses exhaustive small inputs and the already measured discovery cohort. It
never reads the prospective native experiment manifest. Saved output excludes
library paths, platform binary hashes and wall times.
"""
import argparse
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile

import factoring_native_search as native
import factoring_screened_search as screened
import factoring_sparse_search as original
from factoring_discovery_cohort import load as old_discovery
from factoring_global_batching import batch_layer_union


def ensure(condition,message):
    if not condition:
        raise RuntimeError(message)


def without_geometry(result):
    result=deepcopy(result)
    del result['work']['geometry']
    return result


def prime(n):
    return n>=2 and (n==2 or n%2 and all(n%d for d in range(3,isqrt(n)+1,2)))


def proper(n,result):
    p,q=result.get('factor'),result.get('cofactor')
    return type(p) is int and type(q) is int and 1<p<n and 1<q<n and p*q==n


def run():
    counts,digest=Counter(),sha256()
    seed=2026120401
    labels=old_discovery()['rows']
    ensure(len(labels)==48,'old discovery cohort changed size')
    for row in labels:
        ensure(prime(row['p']) and prime(row['q']) and row['p']!=row['q']
               and row['p']*row['q']==row['n'],'old label is not an independent semiprime')
        counts['old_semiprime_labels_checked']+=1
    old_numbers=[row['n'] for row in labels]
    inputs=list(range(2,2049))+[65537,1000003,1009*1013,2147483647]+old_numbers
    ensure(len(set(inputs))==len(inputs),'control inputs unexpectedly overlap')
    methods=('original','refactor','python_screen','native_geometry','native_kernel',
             'native_full','native_full_screen')
    negative=positive=None
    fallbacks=[]
    mechanism=Counter()
    for n in inputs:
        expected_prime=prime(n) if n not in old_numbers else False
        reference=original.factor(n,'split_hyperbola')
        ensure((reference['factor'] is None)==expected_prime,'reference trial oracle disagrees')
        preparations={}
        for screen in (False,True):
            python=screened.prepare(n,screen)
            converted=native.prepare(n,screen)
            ensure(converted==python,'native prepared descriptor/layer/mask/work differs')
            preparations[screen]=python
            counts['exact_preparation_pairs']+=1
            if not python['terminal']:
                py_kernel=batch_layer_union(n,python['selected'],step=12,alpha=2)
                cpp_kernel=native.batch(n,python['selected'],step=12,alpha=2)
                ensure(cpp_kernel==py_kernel,'prepared-row native kernel/counters differ')
                counts['prepared_kernel_pairs']+=1
        outcomes={
            'original':reference,
            'refactor':screened.factor(n,False),
            'python_screen':screened.factor(n,True),
            'native_geometry':screened.factor(n,False,preparation=native.prepare),
            'native_kernel':screened.factor(n,False,kernel=native.batch),
            'native_full':native.factor(n,False),
            'native_full_screen':native.factor(n,True),
        }
        for method in methods:
            result=outcomes[method]
            ensure(screened.verify_result(n,result),'independent checker rejected '+method)
            ensure((result['factor'] is None)==expected_prime,'native complete primality differs')
            if not expected_prime:ensure(proper(n,result),'native proper factor failed multiplication')
            ensure(without_geometry(result)==without_geometry(reference),
                   'complete non-geometry outcome/counters changed for '+method)
            if method not in ('original','python_screen','native_full_screen'):
                ensure(result==outcomes['refactor'],'unscreened complete backend changed result')
            if method=='native_full_screen':
                ensure(result==outcomes['python_screen'],'screened native complete result changed')
            counts['complete_method_queries']+=1
            counts['negative_results' if expected_prime else 'positive_results']+=1
            if result['reason']=='width_fallback':counts['actual_width_fallbacks']+=1
            digest.update(json.dumps([n,method,result],sort_keys=True,separators=(',',':')).encode())
        mechanism[reference['reason']]+=1
        if n==1000003:negative=outcomes['native_full_screen']
        if n==1009*1013:positive=outcomes['native_full_screen']
        if reference['reason']=='width_fallback':fallbacks.append((n,outcomes['native_full_screen']))
        counts['complete_inputs']+=1
    ensure(fallbacks,'no real native unresolved-to-width52 fallback')

    # Larger preparation only. No full arithmetic search at these deliberately
    # extreme boundaries, and no prospective experiment input is accessed.
    for n in ((1<<48)+1,(1<<63)-1,(1<<64)-59,(1<<64)-1):
        for screen in (False,True):
            ensure(native.prepare(n,screen)==screened.prepare(n,screen),'64-bit preparation differs')
            counts['large_preparation_pairs']+=1

    # Kernel-level controls are independent of geometry, cover signed/zero
    # coefficients, empty groups, unusual steps and nonunit bases.
    rng=random.Random(seed)
    kernel_mechanisms=Counter()
    cases=[(77,[(1,1,18,1)],12,2), (17,[(1,0,0,20)],12,2),
           (77,[(1,0,0,4)],12,7), (77,[(1,0,0,4)],12,0),
           (97,[],12,2), (97,[(1,0,0,0)],12,2),
           (1009,[(-2,3,-(1<<130),11)],7,2),
           (35,[(1,1,0,1<<40)],(1<<64)-1,0),
           (97,[(1,0,0,1)],(1<<64)-1,2),
           ((1<<64)-59,[((1<<1024)+1,-(1<<1023),1<<2048,70)],12,2)]
    examples=json.loads(Path(__file__).with_name('factoring_global_batching_results.json').read_text())['examples']
    for key in ('collision_localizations','padding_collisions'):
        fixture=examples[key]
        cases.append((fixture['n'],fixture['layers'],fixture['step'],fixture['alpha']))
    for unused in range(1200):
        n=rng.randrange(3,501)
        rows=[]
        for index in range(rng.randrange(5)):
            a,b=rng.randrange(-7,8),rng.randrange(-7,8)
            if not(a or b):a=1
            rows.append((a,b,rng.randrange(-200,201),rng.randrange(12)))
        cases.append((n,rows,rng.randrange(1,17),rng.randrange(n)))
    for n,rows,step,alpha in cases:
        expected=batch_layer_union(n,rows,step=step,alpha=alpha)
        observed=native.batch(n,rows,step=step,alpha=alpha)
        ensure(observed==expected,'signed native kernel/control counters differ')
        if observed['factor'] is not None:
            divisor=observed['factor']
            ensure(1<divisor<n and n%divisor==0,'native kernel factor is improper')
        kernel_mechanisms[observed['status']+'/'+str(observed['reason'])]+=1
        counts['kernel_differential_pairs']+=1
        digest.update(json.dumps([n,rows,step,alpha,observed],sort_keys=True,separators=(',',':')).encode())
    for key in ('factor/exact_line','factor/localized_gcd','factor/polynomial_gcd',
                'unresolved/base','unresolved/order','no_prime_factor/None'):
        ensure(kernel_mechanisms[key]>0,'kernel mechanism missing: '+key)

    def reject(n,bad,category='rejected_certificate_corruptions'):
        ensure(not screened.verify_result(n,bad),'corrupt native result accepted')
        counts[category]+=1
    for key,value in [('schema_version',True),('schema_version',2),('n',1000003.0),('kind','bad'),
                      ('policy','dense'),('cofactor',1),('factor',True),('reason','square'),
                      ('panels',()),('fallback',{}),('work',None)]:
        bad=deepcopy(negative);bad[key]=value;reject(1000003,bad)
    for key in negative:
        bad=deepcopy(negative);del bad[key];reject(1000003,bad)
    for action in (lambda x:x['panels'].pop(),lambda x:x['panels'].reverse(),
                   lambda x:x['panels'].__setitem__(1,x['panels'][0])):
        bad=deepcopy(negative);action(bad);reject(1000003,bad)
    for key,value in [('left',True),('right',0),('normal',[0,0]),('normal',[2,0]),
                      ('normal',[True,0]),('lower',True),('upper',1.0)]:
        bad=deepcopy(negative);bad['panels'][1][key]=value;reject(1000003,bad)
    for key in ('lower','upper'):
        bad=deepcopy(negative);bad['panels'][1][key]+=1;reject(1000003,bad)
    for key,value in [('factor',1),('factor',1009*1013),('factor',True),('factor',1009.0),
                      ('cofactor',1),('cofactor',False),('cofactor',1013.0)]:
        bad=deepcopy(positive);bad[key]=value;reject(1009*1013,bad,'rejected_factor_corruptions')
    for n,good in fallbacks:
        for key,value in [('roots',[]),('n',n+2),('factor',2),('closure','peel_two')]:
            bad=deepcopy(good);bad['fallback'][key]=value
            reject(n,bad,'rejected_fallback_corruptions')

    def malformed(call):
        try:call()
        except ValueError:counts['rejected_bridge_inputs']+=1
        else:raise RuntimeError('malformed native bridge input accepted')
    for n in (None,True,False,-1,0,1,2.0,'2',[],{},1<<64):
        for method in (native.prepare,native.factor):malformed(lambda method=method,n=n:method(n))
        malformed(lambda n=n:native.batch(n,[]))
    for flag in (None,0,1,1.0,'true',[],{}):
        for method in (native.prepare,native.factor):
            malformed(lambda method=method,flag=flag:method(101,flag))
    for rows in (None,True,{},[[]],[(0,0,0,1)],[(1,0,0,-1)],[(True,0,0,1)],
                 [(1,0,0,1.0)],[(1,0,0,1,2)]):
        malformed(lambda rows=rows:native.batch(101,rows))
    for step in (None,True,False,0,-1,1.0,1<<64):
        malformed(lambda step=step:native.batch(101,[],step=step))
    for alpha in (None,True,False,-1,101,1.0):
        malformed(lambda alpha=alpha:native.batch(101,[],alpha=alpha))
    malformed(lambda:native.batch(101,[(1,0,0,(1<<40)+1)]))

    # Exercise the C parser directly, bypassing Python scalar validation. Every
    # result buffer is decoded/freed even on the native error path.
    raw_prepares=[(b'',1),(b'-1',1),(b'17x',1),(b'18446744073709551616',1),(b'17',2)]
    for encoded,flag in raw_prepares:
        malformed(lambda encoded=encoded,flag=flag:native._decoded(native._BACKEND.zf_prepare(encoded,flag)))
    raw_batches=[b'',b'-1',b'1\n1 0 2',b'1\n0 0 0 1',b'0\nextra',b'1000001']
    for encoded in raw_batches:
        malformed(lambda encoded=encoded:native._decoded(native._BACKEND.zf_batch(b'101',encoded,12,b'2')))

    # Fresh subprocesses must reject corrupted build evidence before loading.
    # Only private copies of the binary/sidecar are changed, never dependencies.
    library=Path(native._METADATA['library_path'])
    original_metadata=json.loads(Path(str(library)+'.json').read_text())
    loader=('import sys; sys.path.insert(0,sys.argv[1]); '
            'from factoring_native_search import setup; setup(sys.argv[2])')
    with tempfile.TemporaryDirectory(prefix='factoring-native-provenance-') as directory:
        copied=Path(directory)/library.name
        shutil.copyfile(library,copied)
        for category in ('header','dependency','source'):
            altered=deepcopy(original_metadata)
            if category=='header':altered['headers'][sorted(altered['headers'])[0]]['sha256']='0'*64
            elif category=='dependency':altered['dependencies'][0]['sha256']='0'*64
            else:altered['source_sha256'][sorted(altered['source_sha256'])[0]]='0'*64
            Path(str(copied)+'.json').write_text(json.dumps(altered))
            check=subprocess.run([sys.executable,'-c',loader,str(Path(__file__).resolve().parent),str(copied)],
                                 text=True,capture_output=True)
            ensure(check.returncode!=0 and 'ValueError' in check.stderr,
                   'corrupt native build evidence was accepted: '+category)
            counts['rejected_provenance_corruptions']+=1
        Path(str(copied)+'.json').write_text(json.dumps(original_metadata))
        with copied.open('ab') as stream:stream.write(b'corruption')
        check=subprocess.run([sys.executable,'-c',loader,str(Path(__file__).resolve().parent),str(copied)],
                             text=True,capture_output=True)
        ensure(check.returncode!=0 and 'ValueError' in check.stderr,'corrupt library binary accepted')
        counts['rejected_provenance_corruptions']+=1

    # Verification does not invoke either backend or trust the screen.
    def forbidden(*args,**kwargs):raise RuntimeError('native/Python generator called during verification')
    changed=[]
    try:
        for module,names in ((native,('prepare','factor','batch')),
                             (screened,('prepare','factor','_prepare_interval','prepare_panel','Panel',
                                        '_split_layers','batch_layer_union','width_factor')),
                             (original,('factor','prepare_panel','partition_intervals','_split_layers',
                                        'batch_layer_union','batch_sparse_rows','choose_layout'))):
            for name in names:
                changed.append((module,name,getattr(module,name)))
                setattr(module,name,forbidden)
        for n,good in [(1000003,negative),(1009*1013,positive)]+fallbacks:
            ensure(screened.verify_result(n,good),'generator-disabled independent check failed')
            counts['generator_independent_checks']+=1
    finally:
        for module,name,method in changed:setattr(module,name,method)
    return dict(schema_version=1,status='pass',scope='untimed native differential and independent certificate controls',
                random_seed=seed,methods=list(methods),counts=dict(sorted(counts.items())),
                complete_exit_mechanisms=dict(sorted(mechanism.items())),
                kernel_exit_mechanisms=dict(sorted(kernel_mechanisms.items())),
                evidence_sha256=digest.hexdigest(),native_source_sha256=native.source_hashes())


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--library',type=Path)
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    native.setup(args.library)
    result=run()
    text=json.dumps(result,sort_keys=True,indent=2)+'\n'
    if args.output:args.output.write_text(text)
    else:print(text,end='')
