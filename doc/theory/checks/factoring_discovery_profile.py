"""Separate phase attribution for the unchanged complete split-hyperbola search.

This is diagnostic instrumentation, never a primary speed comparison. An AST
clone adds phase contexts around the original global kernel without changing
its operations. The original source hash and complete result/counter equality
are checked. The original modules are restored before final verification.

Exclusive phases plus measured bookkeeping reconcile exactly to the profiled
wall interval. Bookkeeping measures timer/accounting bodies. Python wrapper
and context-manager dispatch overhead remains in the enclosing phase; these
are not overhead-free estimates of the untouched implementation. Imports,
AST compilation, patch installation, unchanged-result replay, serialization
and hashing are outside the profile clock. No result is obtained by timing the
unmodified run. If expected is omitted, its unmeasured replay precedes the
profile and can warm caches. Primary timing must be recorded separately.
"""
import argparse
import ast
from collections import Counter
from contextlib import contextmanager
from hashlib import sha256
import inspect
import json
from pathlib import Path
from time import perf_counter_ns

import factoring_global_batching as global_search
import factoring_sparse_search as split_search

KERNEL_SOURCE_SHA256 = '59afa8dd350a644de5fa2f9c792d5cdcc82ba8c44a7cf193ffdacd60534bb117'
PHASES = ('geometry','masks','order_checks','power_table','giant_traversal',
          'exact_recovery','polynomial','fallback','final_verification','orchestration')
_ACTIVE = False


def require(condition,message):
    if not condition:
        raise ValueError(message)


def fingerprint(value):
    return sha256(json.dumps(value,sort_keys=True,separators=(',',':')).encode()).hexdigest()


class _Probe:
    def __init__(self,clock=perf_counter_ns):
        self.clock=clock
        self.times=Counter({phase:0 for phase in PHASES})
        self.entries=Counter()
        self.current='orchestration'
        self.stack=[]
        self.bookkeeping=0
        self.started=False

    def start(self):
        require(not self.started,'profile already started')
        self.started=True
        self.start_ns=self.last=self.clock()

    def enter(self,phase):
        before=self.clock()
        self.times[self.current]+=before-self.last
        self.stack.append(self.current)
        self.current=phase
        self.entries[phase]+=1
        after=self.clock()
        self.bookkeeping+=after-before
        self.last=after

    def leave(self):
        before=self.clock()
        self.times[self.current]+=before-self.last
        self.current=self.stack.pop()
        after=self.clock()
        self.bookkeeping+=after-before
        self.last=after

    @contextmanager
    def phase(self,name):
        self.enter(name)
        try:
            yield
        finally:
            self.leave()

    def stop(self):
        require(self.started and not self.stack,'profile stopped with an active phase')
        end=self.clock()
        self.times[self.current]+=end-self.last
        self.started=False
        wall=end-self.start_ns
        require(sum(self.times.values())+self.bookkeeping==wall,'phase reconciliation failed')
        require(all(v>=0 for v in self.times.values()) and self.bookkeeping>=0,'nonmonotone clock')
        return dict(wall_ns=wall,phase_ns=dict(self.times),bookkeeping_ns=self.bookkeeping,
                    reconciliation_error_ns=0,phase_entries=dict(self.entries))


def _wrapped(probe,phase,function):
    def measured(*args,**kwargs):
        with probe.phase(phase):
            return function(*args,**kwargs)
    return measured


def _cloned_kernel(probe):
    source=inspect.getsource(global_search.batch_layer_union)
    require(sha256(source.encode()).hexdigest()==KERNEL_SOURCE_SHA256,
            'global kernel changed; review phase boundaries and source pin')
    tree=ast.parse(source)
    function=tree.body[0]
    original=function.body
    require(len(original)==30 and isinstance(original[18],ast.For)
            and isinstance(original[24],ast.For) and isinstance(original[28],ast.For),
            'unexpected kernel AST structure')

    def phase_block(label,body):
        context=ast.Call(func=ast.Attribute(value=ast.Name(id='__profile_probe',ctx=ast.Load()),
                                          attr='phase',ctx=ast.Load()),
                         args=[ast.Constant(label)],keywords=[])
        return ast.With(items=[ast.withitem(context_expr=context,optional_vars=None)],body=body)

    # These original statements are unchanged, including all updates/returns.
    # Native gcd calls during setup/table construction are nested order checks;
    # target powers and line recovery are nested inside giant traversal.
    function.body=[original[0],
                   phase_block('orchestration',original[1:14]),
                   phase_block('power_table',original[14:24]),
                   phase_block('giant_traversal',original[24:25]),
                   phase_block('polynomial',original[25:30])]
    ast.fix_missing_locations(tree)
    namespace=dict(global_search.__dict__)
    namespace['__profile_probe']=probe
    original_gcd=global_search.gcd
    def checked_gcd(*args):
        if probe.current in ('orchestration','power_table'):
            with probe.phase('order_checks'):
                return original_gcd(*args)
        return original_gcd(*args)
    namespace['gcd']=checked_gcd
    namespace['pow']=_wrapped(probe,'power_table',pow)
    namespace['line_factor']=_wrapped(probe,'exact_recovery',global_search.line_factor)
    exec(compile(tree,'<profiled unchanged global kernel>','exec'),namespace)
    return namespace['batch_layer_union']


@contextmanager
def _patches(probe,kernel):
    names=('prepare_panel','lattice_for_residue','Panel','partition_intervals',
           '_split_layers','width_factor','batch_layer_union')
    saved={name:getattr(split_search,name) for name in names}
    split_search.prepare_panel=_wrapped(probe,'geometry',saved['prepare_panel'])
    split_search.lattice_for_residue=_wrapped(probe,'geometry',saved['lattice_for_residue'])
    split_search.Panel=_wrapped(probe,'geometry',saved['Panel'])
    split_search._split_layers=_wrapped(probe,'masks',saved['_split_layers'])
    split_search.width_factor=_wrapped(probe,'fallback',saved['width_factor'])
    split_search.batch_layer_union=kernel
    def partition(*args,**kwargs):
        iterator=saved['partition_intervals'](*args,**kwargs)
        while True:
            with probe.phase('geometry'):
                try:
                    interval=next(iterator)
                except StopIteration:
                    return
            yield interval
    split_search.partition_intervals=partition
    try:
        yield
    finally:
        for name,function in saved.items():setattr(split_search,name,function)


def profile_split(n,expected=None):
    """Profile one N; expected may be a saved untouched complete result dict."""
    global _ACTIVE
    require(type(n) is int and n>=2,'N must be an integer at least two')
    require(not _ACTIVE,'profiler patches are single-threaded and nonreentrant')
    _ACTIVE=True
    try:
        if expected is None:
            expected=split_search.factor(n,'split_hyperbola')  # Unmeasured replay.
        require(type(expected) is dict and expected.get('n')==n
                and expected.get('policy')=='split_hyperbola','wrong expected result')
        probe=_Probe()
        kernel=_cloned_kernel(probe)
        with _patches(probe,kernel):
            probe.start()
            outcome=split_search.factor(n,'split_hyperbola')
            # The patch installation is outside the interval; restoration is
            # included below as orchestration to avoid losing any elapsed time.
        with probe.phase('final_verification'):
            checked=split_search.verify_result(n,outcome)
        measured=probe.stop()
        require(checked,'final checker rejected profiled result')
        require(outcome==expected,'instrumented and unchanged outputs/counters differ')
        return dict(schema_version=1,n=n,method='split_hyperbola',status='completed',
                    result_sha256=fingerprint(outcome),unchanged_result=True,
                    reason=outcome['reason'],factor=outcome['factor'],cofactor=outcome['cofactor'],
                    work=outcome['work'],kernel_source_sha256=KERNEL_SOURCE_SHA256,
                    profile=measured,
                    instrumentation_scope='exclusive phases plus measured bookkeeping; wrapper dispatch remains in phases')
    finally:
        _ACTIVE=False


def profile_many(numbers):
    """Retain every completed profile and every per-input exception."""
    records=[]
    for n in numbers:
        try:
            records.append(profile_split(n))
        except Exception as error:
            records.append(dict(n=n,method='split_hyperbola',status='error',
                                error=type(error).__name__+': '+str(error)))
    return records


def controls():
    """Small bounded semantic/phase controls, separate from the frozen cohort."""
    counts=Counter()
    digest=sha256()
    for n in (2,15,49,17,77,257,1009,65537,1000003,1009*1013):
        original=split_search.factor(n,'split_hyperbola')
        result=profile_split(n,original)
        require(result['unchanged_result'] and result['profile']['reconciliation_error_ns']==0,
                'profile control failed')
        require(sum(result['profile']['phase_ns'].values())+result['profile']['bookkeeping_ns']
                == result['profile']['wall_ns'],'control clock mismatch')
        digest.update(result['result_sha256'].encode())
        counts['unchanged_queries']+=1
    saved=split_search.batch_layer_union
    original_clone=_cloned_kernel
    def unresolved(*args,**kwargs):
        return dict(status='unresolved',factor=None,reason='profile_control',work={})
    try:
        for n in (1009,1009*1013):
            split_search.batch_layer_union=unresolved
            expected=split_search.factor(n,'split_hyperbola')
            split_search.batch_layer_union=saved
            globals()['_cloned_kernel']=lambda probe: unresolved
            record=profile_split(n,expected)
            require(record['reason']=='width_fallback'
                    and record['profile']['phase_entries'].get('fallback')==1,
                    'fallback phase not attributed')
            counts['forced_fallback_checks']+=1
    finally:
        split_search.batch_layer_union=saved
        globals()['_cloned_kernel']=original_clone
    # Exercise restoration after a failed expected-result contract as well.
    bad=split_search.factor(1009,'split_hyperbola');bad['work']['layer_total']+=1
    try:profile_split(1009,bad)
    except ValueError:counts['mismatch_rejections']+=1
    else:raise RuntimeError('mismatching unchanged result accepted')
    require(split_search.batch_layer_union is saved and not _ACTIVE,'profiler did not restore modules')
    for n in (None,True,False,0,1,2.0):
        try:profile_split(n)
        except ValueError:counts['invalid_input_rejections']+=1
        else:raise RuntimeError('invalid profile input accepted')
    # A scripted clock checks exact arithmetic and nested exclusive attribution.
    ticks=iter(range(0,1000,7));probe=_Probe(lambda:next(ticks));probe.start()
    with probe.phase('geometry'):
        with probe.phase('masks'):pass
    data=probe.stop()
    require(data['wall_ns']==sum(data['phase_ns'].values())+data['bookkeeping_ns'],
            'scripted clock failed')
    counts['scripted_clock_checks']+=1
    retained=profile_many([17,True,77])
    require([row['status'] for row in retained]==['completed','error','completed'],
            'one profile error discarded or stopped the remaining queries')
    require(retained[1]['error'].startswith('ValueError:'),'profile error lacks a diagnostic')
    counts['retained_failure_checks']+=1
    return dict(status='passed',counts=dict(counts),result_sha256=digest.hexdigest(),
                kernel_source_sha256=KERNEL_SOURCE_SHA256)


def _cohort(path):
    data=json.loads(path.read_text())
    if type(data) is dict:
        for key in ('cohort','rows','cases','inputs'):
            if key in data:
                data=data[key]
                break
    require(type(data) is list and data,'cohort must be a nonempty list or contain a cohort list')
    numbers=[row['n'] if type(row) is dict else row for row in data]
    require(all(type(n) is int and n>=2 for n in numbers),'cohort has invalid N')
    require(len(set(numbers))==len(numbers),'cohort repeats N')
    return numbers


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--controls',action='store_true')
    parser.add_argument('--cohort',type=Path,help='Run separate attribution only after primary timings')
    parser.add_argument('--n',type=int,action='append')
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    require(not args.output.exists(),'profile output already exists')
    require(sum((args.controls,args.cohort is not None,bool(args.n)))==1,'choose controls, cohort, or N')
    if args.controls:
        result=controls()
    else:
        numbers=_cohort(args.cohort) if args.cohort else args.n
        result=dict(schema_version=1,scope='separate instrumented phase attribution, not primary timing',
                    kernel_source_sha256=KERNEL_SOURCE_SHA256,
                    cohort_sha256=sha256(args.cohort.read_bytes()).hexdigest() if args.cohort else None,
                    queries=profile_many(numbers))
    with args.output.open('x') as stream:
        stream.write(json.dumps(result,sort_keys=True,indent=2)+'\n')
