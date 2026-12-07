#!/usr/bin/env python3
"""A source-count planning gate, not a factoring implementation or timing test.

Model pinned GMP-ECM 7.0.6 generic ECM stage-two root generation. The source's
reported multiplication/inversion counters describe a completed trace; they
are not a wall-time model, and degenerate point additions can make the counters
differ from actual arithmetic. Polynomial arithmetic and stage one are unchanged.

Run with --source-dir to verify the five public source files against their pins.
The deterministic result is the same with or without that optional source check.
All checks use explicit exceptions, so Python -O retains the checks.
"""
from __future__ import annotations
import argparse
import hashlib
import itertools
import json
import math
from pathlib import Path
import random

SOURCE_COMMIT = '8ea5e214fdf2f0ddf9415141b8dc039ed6f5874e'
SOURCE_ARCHIVE_SHA256 = '32339eaedca0664e20049894821d030d04d3265703d262ab38dfe6e0e6af1494'
SOURCE_HASHES = {
    'stage2.c': '7bf3a10ceb1cc9bb0a2b6a1017ac55a4d1043ffddc361f84275692d896679c3d',
    'bestd.c': 'bbb5fed78054a222b2f237bbc5f5e32650c4798647d183ae2f1a427a21eb87a7',
    'ecm2.c': 'a1116884e52882a1ce7806b6b0c3c153b075bb7b624178f408790dd0d1490ef6',
    'ecm.c': '391391c152b357d748e89aa16e4928cdb98deec2a7a4e20ba8aed8b0e835137f',
    'configure.ac': '40a2ce9532a854003b8240d219678b647896322bacd16c98d5a034163805958c',
}
D1 = (12,18,30,42,60,90,120,150,210,240,270,330,420,510,630,840,1050,1260,1470,1680,1890,2310,2730,3150,3570,3990,4620,5460,6090,6930,8190,9240,10920,12180,13860,16170,18480,20790,23100,30030,34650,39270,43890,48510,60060,66990,78540,90090,99330,120120,133980,150150,180180,210210,240240,270270,300300,334950,371280,420420,510510,570570,600600,630630,746130,870870,1021020,1141140,1291290,1531530,1711710,1891890,2081310,2312310,2552550,2852850,3183180,3573570,3993990,4594590,5105100,5705700,6322470,7147140,7987980,8978970,10210200,11741730,13123110,14804790,16546530,19399380,21411390,23993970,26816790,29609580,33093060,36606570,40330290,44414370,49639590,54624570,60090030,67897830,77597520,87297210,96996900,107056950,118107990)
D1_PO2 = (12,30,60,120,240,510,1020,2310,4620,9240,19110,39270,79170,158340,324870,690690,1345890,2852850,5705700,11741730,23130030,48498450,96996900)
# All ten bound pairs from the pinned README table, without factor-label input.
BOUND_PAIRS = ((11000,1900000),(50000,13000000),(250000,130000000),(1000000,1000000000),(3000000,5700000000),(11000000,35000000000),(43000000,240000000000),(110000000,780000000000),(260000000,3200000000000),(850000000,16000000000000))


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def prime_divisors(n: int) -> list[int]:
    out = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out


def phi(n: int) -> int:
    out = n
    for p in prime_divisors(n):
        out -= out//p
    return out


def upstream_parameters(lo: int, hi: int, po2: bool) -> dict:
    """bestD: default k, no memory cap, automatic d2; then choose_S."""
    for d1 in D1_PO2 if po2 else D1:
        d = phi(d1)//2
        if po2:
            d = 1 << (d-1).bit_length()
        d2 = next((q for q in (5,7,11,13,17,19,23) if d1 % q), 1)
        if d2-1 > d:
            d2 = 1
        i0 = -(-(lo-(d1-1)*d2)//d1)
        i1 = (hi+(d1-1)*d2)//d1
        lines = i1-i0+1
        if d2 > 1:
            lines -= i1//d2 - i0//d2
        k = -(-lines//d)
        if k <= (6 if po2 else 2):
            break
    else:
        raise ValueError('bounds exceed this bounded gate')
    if d2 == 1:
        i1 = i0+k*d-1
    else:
        q, r = divmod(k*d+i0-(-(-i0//d2)), d2-1)
        i1 = q*d2+r
    effective_hi = (i1-d2+1)*d1+d2-1
    degree = next((s for bound,s in ((10**7,1),(10**8,2),(10**9,-3),(10**10,-6),(3*10**11,-12)) if effective_hi-lo < bound), -30)
    return dict(B1=lo, B2_requested=hi, B2_effective=effective_hi,
                po2=po2, d1=d1, d2=d2, d=d, k=k, i0=i0, S=degree)


def polynomial(x: int, S: int) -> int:
    if S > 0:
        return x**S
    a, b = 2, x  # D_0(x,-1), D_1(x,-1)
    for _ in range(2, -S+1):
        a, b = b, x*b+a
    return b


def differences(start: int, step: int, S: int) -> list[int]:
    row = [polynomial(start+j*step,S) for j in range(abs(S)+1)]
    out = []
    while row:
        out.append(row[0])
        row = [b-a for a,b in zip(row,row[1:])]
    return out


def coefficient_rows(p: dict, kind: str, schedule: int) -> list[list[int]]:
    if kind == 'giant':
        step = p['d2']*(schedule//phi(p['d2']))
        starts = [p['i0']+j for j in range(step) if math.gcd(p['i0']+j,p['d2']) == 1]
        require(len(starts) == schedule, 'invalid giant progression count')
        return [differences(p['d1']*j,p['d1']*step,p['S']) for j in starts]
    require(kind == 'baby' and schedule % 6 == 0 and p['d1'] % schedule == 0,
            'invalid baby sieve')
    return [differences(p['d2']*j,p['d2']*schedule,p['S'])
            for j in range(1,schedule,6) if math.gcd(j,schedule) == 1]


def init_counter(coefficients: list[int]) -> tuple[int,int]:
    values = [abs(q) for q in coefficients]
    top = max(values,default=0)
    b = max(0,top.bit_length()-1)
    epsilon = int(bool(top and top & (top-1)))
    h = sum(max(0,q.bit_count()-1) for q in values)
    return 4*b+6*h-3*epsilon, b+epsilon


def literal_init_counter(coefficients: list[int]) -> tuple[int,int]:
    """Independent bit-loop accounting of multiplyW2n's successful branch."""
    values = [abs(q) for q in coefficients]
    seen = [False]*len(values)
    maxbit = max(0,max(values,default=0).bit_length()-1)
    muls = inversions = 0
    for bit in range(maxbit+1):
        adds = sum(bool((q>>bit)&1) and flag for q,flag in zip(values,seen))
        doubling = int(bit < maxbit)
        batch = adds+doubling
        if batch:
            inversions += 1
            muls += 3*(batch-1)
        muls += 3*adds+4*doubling
        seen = [flag or bool((q>>bit)&1) for q,flag in zip(values,seen)]
    return muls,inversions


def coprime_prefix(last: int, d: int) -> int:
    """Count 0<=t<=last with gcd(1+6t,d)=1, for 6|d."""
    terms = [(1,1)]
    for q in prime_divisors(d):
        if q > 3:
            terms += [(prod*q,-sign) for prod,sign in terms[:]]
    total = 0
    for q,sign in terms:
        residue = 0 if q == 1 else (-pow(6,-1,q)) % q
        total += sign*max(0,(last-residue)//q+1)
    return total


def last_baby(p: dict) -> int:
    low, high = -1,p['d']*10
    while coprime_prefix(high,p['d1']) < p['d']:
        high *= 2
    while high-low > 1:
        mid = (high+low)//2
        if coprime_prefix(mid,p['d1']) < p['d']:
            low = mid
        else:
            high = mid
    return high


def trace_cost(p: dict, kind: str, schedule: int, last: int|None = None) -> dict:
    rows = coefficient_rows(p,kind,schedule)
    nr, s = len(rows), abs(p['S'])
    coeffs = [q for i,row in enumerate(rows) for q in row[:-1]+([1] if i else row[-1:])]
    mi, ii = init_counter(coeffs)
    emitted = p['d']*p['k'] if kind == 'giant' else coprime_prefix(last,schedule)
    updates = (emitted-1)//nr
    return dict(schedule=schedule, progressions=nr,
                init_muls=mi, init_inversions=ii, updates=updates,
                muls=mi+updates*(6*nr*s-3), inversions=ii+updates,
                fd_points=nr*(s+1), temporary_residues=nr*(s+1)+4,
                generated_coefficients=nr*(s+1),
                integer_difference_subtractions=nr*s*(s+1)//2,
                max_coefficient_bits=max((abs(q).bit_length() for q in coeffs),default=0),
                root_candidates_visited=emitted)


def upstream_nr(p: dict, inversion_weight: int) -> int:
    w = inversion_weight
    L = p['d']*p['k']
    log = math.log2(2*p['d1'])
    radicand = 12*L*(w-3)*log-(4+w)**2
    require(radicand >= 0,'outside bounded upstream floating heuristic domain')
    raw = (-(4+w)+math.sqrt(radicand))/(6*abs(p['S'])*log)
    nr = max(1,math.floor(raw+.5))
    period = phi(p['d2'])
    return -(-nr//period)*period


def upstream_sieve(p: dict) -> int:
    ds = 6
    for q in (5,7):
        if (p['d1'] % q == 0 and p['d1']/ds/q >
                (q-2)*abs(p['S'])*math.log2(q*ds*p['d2'])/2):
            ds *= q
    return ds


def score(row: dict, weight: int) -> int:
    return row['muls']+weight*row['inversions']


def choose(candidates: list[dict], weight: int, point_cap: int|None = None) -> dict:
    allowed = [r for r in candidates if point_cap is None or r['fd_points'] <= point_cap]
    return min(allowed,key=lambda r:(score(r,weight),r['fd_points'],r['schedule']))


def root_controls() -> dict:
    rng = random.Random(730691)
    counters = prefixes = giant = baby = 0
    for _ in range(500):
        vals = [rng.randrange(-2**rng.randrange(1,33),2**rng.randrange(1,33)) for _ in range(rng.randrange(1,20))]
        require(init_counter(vals) == literal_init_counter(vals),'bit counter mismatch')
        counters += 1
    for vals in ([0],[1],[-1],[0,1,2,4,8],[0,-8,3,6],[-32,-31,0,1]):
        require(init_counter(vals) == literal_init_counter(vals),'boundary counter mismatch')
        counters += 1
    for d in (6,12,30,42,66,210,330,462,2310):
        for last in range(-1,129):
            truth = sum(math.gcd(1+6*t,d) == 1 for t in range(last+1))
            require(coprime_prefix(last,d) == truth,'prefix count mismatch')
            prefixes += 1
    for S,d2,i0,factor in itertools.product((1,2,-3,-6),(1,5,7),(-9,-1,0,3),(1,2,3)):
        p = dict(d1=6,d2=d2,i0=i0,S=S,d=31,k=1)
        nr = phi(d2)*factor
        rows = coefficient_rows(p,'giant',nr)
        labels = []
        while len(labels) < 31:
            labels.extend(row[0] for row in rows)
            for row in rows:
                for j in range(abs(S)):
                    row[j] += row[j+1]
        truth=[];i=i0
        while len(truth)<31:
            if math.gcd(i,d2)==1:
                truth.append(polynomial(6*i,S))
            i+=1
        require(labels[:31] == truth,'giant labels changed')
        giant += 1
    for d1,S in itertools.product((30,42,210,330,462,2310),(1,2,-3,-6)):
        p=dict(d1=d1,d2=1,i0=0,S=S,d=31,k=1)
        last=last_baby(p)
        target=[polynomial(1+6*t,S) for t in range(last+1) if math.gcd(1+6*t,d1)==1]
        require(len(target)==31,'last baby select mismatch')
        for ds in (6,30,42,66,210,330,462,2310):
            if d1%ds:
                continue
            rows=coefficient_rows(p,'baby',ds)
            starts=[j for j in range(1,ds,6) if math.gcd(j,ds)==1]
            selected=[];cycle=0
            while len(selected)<31:
                for j,row in zip(starts,rows):
                    label=j+cycle*ds
                    if math.gcd(label,d1)==1:
                        selected.append(row[0])
                        if len(selected)==31:
                            break
                for row in rows:
                    for j in range(abs(S)):
                        row[j]+=row[j+1]
                cycle+=1
            require(selected==target,'baby sieve changed retained labels')
            baby+=1
    return dict(initialization_bit_traces=counters,exact_prefix_counts=prefixes,
                giant_sequence_equivalences=giant,baby_sequence_equivalences=baby)


def report() -> dict:
    controls=root_controls()
    cases=[]
    for po2,(lo,hi) in itertools.product((False,True),BOUND_PAIRS):
        p=upstream_parameters(lo,hi,po2)
        last=last_baby(p)
        ds=upstream_sieve(p)
        sieve_pool=[6]
        for q in (5,7,11):
            if p['d1']%q==0:
                sieve_pool += [q*d for d in sieve_pool[:]]
        baby_pool=[trace_cost(p,'baby',d,last) for d in sorted(sieve_pool)]
        fbase=next(r for r in baby_pool if r['schedule']==ds)
        for weight in (6,18):
            nr=upstream_nr(p,weight)
            step=phi(p['d2'])
            giant_pool=[trace_cost(p,'giant',n) for n in range(step,2*nr+1,step)]
            gbase=next(r for r in giant_pool if r['schedule']==nr)
            fbest=choose(baby_pool,weight)
            gbest=choose(giant_pool,weight)
            flimited=choose(baby_pool,weight,fbase['fd_points'])
            glimited=choose(giant_pool,weight,gbase['fd_points'])
            old=score(fbase,weight)+score(gbase,weight)
            new=score(fbest,weight)+score(gbest,weight)
            cases.append(dict(parameters=p,inversion_weight=weight,last_baby_j=1+6*last,
                baby_default=fbase,baby_candidates=baby_pool,baby_best=fbest,
                baby_best_no_extra_fd_memory=flimited,giant_default=gbase,
                giant_candidates=giant_pool,giant_best=gbest,
                giant_best_no_extra_fd_memory=glimited,
                root_counter_score_before=old,root_counter_score_after=new,
                root_counter_saving_numerator=old-new,root_counter_saving_denominator=old,
                candidate_planning_coefficients=sum(r['generated_coefficients'] for r in baby_pool+giant_pool),
                candidate_planning_difference_subtractions=sum(r['integer_difference_subtractions'] for r in baby_pool+giant_pool)))
    summary={}
    for weight in (6,18):
        group=[r for r in cases if r['inversion_weight']==weight]
        summary[str(weight)]=dict(cases=len(group),
            baby_changed=sum(r['baby_default']!=r['baby_best'] for r in group),
            giant_changed=sum(r['giant_default']!=r['giant_best'] for r in group),
            changes_without_extra_fd_memory=sum(r['baby_default']!=r['baby_best_no_extra_fd_memory'] or r['giant_default']!=r['giant_best_no_extra_fd_memory'] for r in group),
            root_score_savings=[dict(B1=r['parameters']['B1'],po2=r['parameters']['po2'],
                numerator=r['root_counter_saving_numerator'],denominator=r['root_counter_saving_denominator']) for r in group if r['root_counter_saving_numerator']])
    return dict(schema='factoring_ecm_plan_gate_v1',source_commit=SOURCE_COMMIT,
                source_archive_sha256=SOURCE_ARCHIVE_SHA256,source_sha256=SOURCE_HASHES,
                scope='completed root-generation source counters; no ECM execution, timing, or full-cost claim',
                controls=controls,summary=summary,cases=cases)


def check_upstream_parameters(source_dir: Path, gmp_prefix: Path|None) -> int:
    """Compile the unmodified upstream bestD body with no-memory-cap stubs.

    Only parameter selection executes, not ECM or timed arithmetic. The source
    bytes were hash-checked first. No files in source_dir are changed.
    """
    import subprocess
    import tempfile
    src=(source_dir/'bestd.c').read_text().replace('#include "ecm-impl.h"','')
    stub=r'''
#include <stdio.h>
#include <gmp.h>
#include <stdlib.h>
#include <stdarg.h>
#define ECM_DEFAULT_K 0
#define ECM_ERROR -1
#define OUTPUT_ERROR -1
#define OUTPUT_DEVVERBOSE 4
#define SP_NUMB_BITS 32 /* unused: memory cap is disabled */
typedef struct { unsigned long d1,d2; mpz_t i0; } root_params_t;
typedef struct { mpz_t orig_modulus; } modulus_struct;
typedef modulus_struct *mpmod_t;
static unsigned long eulerphi(unsigned long n) {
  unsigned long r=n,p;
  for(p=2;p<=n/p;p++) if(n%p==0) {
    r-=r/p; do {n/=p;} while(n%p==0);
  }
  if(n>1) r-=r/n;
  return r;
}
static unsigned long ceil_log2(unsigned long n) {
  unsigned long r=0; if(n) n--; while(n) {n>>=1;r++;} return r;
}
static double memory_use(unsigned long d,unsigned int sp,unsigned int level,mpmod_t m) {
  (void)d;(void)sp;(void)level;(void)m; abort();
}
static int outputf(int level,const char *fmt,...) {(void)level;(void)fmt;return 0;}
'''
    main_c=r'''
int main(int argc,char **argv) {
  root_params_t p; mpz_t lo,hi; unsigned long k=0,d=0;
  if(argc!=4) return 2;
  p.d1=p.d2=0; mpz_init(p.i0);mpz_init_set_str(lo,argv[1],10);mpz_init_set_str(hi,argv[2],10);
  if(bestD(&p,&k,&d,lo,hi,atoi(argv[3]),atoi(argv[3]),0.0,0,NULL))return 3;
  gmp_printf("%lu %lu %lu %lu %Zd %Zd\n",p.d1,p.d2,d,k,p.i0,hi);
  mpz_clear(p.i0);mpz_clear(lo);mpz_clear(hi);return 0;
}
'''
    with tempfile.TemporaryDirectory(prefix='factoring-ecm-source-check-') as tmp:
        path=Path(tmp)
        (path/'check.c').write_text(stub+src+main_c)
        cmd=['cc','-std=c11','-O2',str(path/'check.c'),'-o',str(path/'check')]
        if gmp_prefix is not None:
            cmd += ['-I'+str(gmp_prefix/'include'),'-L'+str(gmp_prefix/'lib')]
        built=subprocess.run(cmd+['-lgmp','-lm'],capture_output=True,text=True)
        require(built.returncode==0,'upstream harness compile failed: '+built.stderr)
        checked=0
        for po2,(lo,hi) in itertools.product((False,True),BOUND_PAIRS):
            expected=upstream_parameters(lo,hi,po2)
            got=subprocess.run([str(path/'check'),str(lo),str(hi),str(int(po2))],check=True,capture_output=True,text=True)
            vals=list(map(int,got.stdout.split()))
            wanted=[expected[k] for k in ('d1','d2','d','k','i0','B2_effective')]
            require(vals==wanted,'compiled upstream bestD disagreement')
            checked+=1
    return checked


def main() -> None:
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-dir',type=Path)
    parser.add_argument('--output',type=Path)
    parser.add_argument('--check-upstream',action='store_true')
    parser.add_argument('--gmp-prefix',type=Path)
    args=parser.parse_args()
    if args.source_dir is not None:
        for name,wanted in SOURCE_HASHES.items():
            require(hashlib.sha256((args.source_dir/name).read_bytes()).hexdigest()==wanted,
                    f'source pin mismatch: {name}')
    data=report()
    if args.check_upstream:
        require(args.source_dir is not None,'--check-upstream needs --source-dir')
        data['controls']['compiled_upstream_parameter_checks']=check_upstream_parameters(args.source_dir,args.gmp_prefix)
    out=json.dumps(data,indent=2,sort_keys=True)+'\n'
    if args.output:
        with args.output.open('x') as file:
            file.write(out)
    else:
        print(out,end='')


if __name__=='__main__':
    main()
