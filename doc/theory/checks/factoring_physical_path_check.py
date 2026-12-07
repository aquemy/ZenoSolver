#!/usr/bin/env python3
"""Check concrete compiled path schedules, without running any horizon DP."""
import argparse
import json
from itertools import product
from pathlib import Path
import subprocess
from factoring_transition_path import Instance

HERE=Path(__file__).resolve().parent
MAX=(1<<63)-1

def encode(inst,states):
    sequence=[(None,states[0])]+list(zip(states[:-1],states[1:]))+[(states[-1],None)]
    options=[next(o for o in inst.options if o.position==i and (o.left,o.right)==ab)
             for i,ab in enumerate(sequence,1)]
    cities=list(inst.d); indices={x:i for i,x in enumerate(cities)}
    # All guards are evaluated using Python arbitrary-precision integers.
    assert 1<=inst.p<=1000 and inst.p<=inst.t<=1000000 and len(cities)<=10000
    assert 2*inst.t-inst.p==inst.s and 2*inst.s<=MAX
    assert max(inst.d.values())*2+100<=MAX
    assert 3*inst.T<=MAX and 2*inst.T<=MAX//2
    assert 0<=inst.C<=MAX
    assert all(0<=inst.K-d<=MAX for d in inst.d.values())
    assert sum(inst.K-inst.d[x] for o in options for x in o.group)==inst.C
    rows=[f'{inst.p} {inst.t} {len(cities)} {inst.C} {2*inst.T}',
          ' '.join(str(inst.d[x]) for x in cities),
          ' '.join(str(inst.K-inst.d[x]) for x in cities)]
    for k,o in enumerate(options):
        filler=list(o.group)
        parent=k-1 if k else -1
        parentcity=-1
        if k:
            port=('small',2*o.position-1,o.left)
            parentcity=indices[port];filler.remove(port)
        if k+1<len(options):
            filler.remove(('small',2*o.position+1,o.right))
        assert len(filler)%2==1
        rows.append(' '.join(map(str,[parent,parentcity,len(filler)]+[indices[x] for x in filler])))
    return '\n'.join(rows)+'\n',cities

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--driver', type=Path, required=True,
                        help='Path to the compiled witness-only C++ adapter')
    args=parser.parse_args()
    cases=[]
    for r,q,states in [(2,2,(1,)),(3,3,(0,2)),(4,2,(0,1,0))]:
        rel=list(product(range(q),repeat=2))
        cases.append((f'r{r}_q{q}_changing',Instance(r,q,range(q),[rel]*(r-2),range(q)),states))
    # Dense boundary-specific state codes preserve all four (u,v,z) tuples.
    # After gate1, code (a+1)%4 means tuple(u=a&1,v=a>>1,z=u*v).
    # Gate2 recomputes AND from that tuple and leaves the code unchanged.
    first=[(a,(a+1)%4) for a in range(4)]
    second=[(b,b) for b in range(4)]
    inst=Instance(4,4,range(4),[first,second],range(4))
    for a in range(4): cases.append((f'two_AND_dense_input{a}',inst,(a,(a+1)%4,(a+1)%4)))
    packets=[]; descriptions=[]
    for name,instance,states in cases:
        packet,cities=encode(instance,states);packets.append(packet)
        desc={'name':name,'r':instance.r,'q':instance.q,'states':states,'T':instance.T,'C':instance.C,
              'city_order':cities,'durations':[instance.d[x] for x in cities],
              'costs':[instance.K-instance.d[x] for x in cities],'passengers':instance.t}
        if name.startswith('two_AND'):
            a=states[0];u=a&1;v=(a>>1)&1
            desc['decoded']={'u':u,'v':v,'first_AND':u*v,'second_AND':u*v}
        descriptions.append(desc)
    run=subprocess.run([str(args.driver.resolve())],input=''.join(packets),text=True,capture_output=True,check=True)
    checks=[json.loads(line) for line in run.stdout.splitlines()]
    assert len(checks)==len(cases)
    full=[];summary=[]
    for desc,check in zip(descriptions,checks):
        assert check['cost']==desc['C'] and check['makespan']==2*desc['T']
        full.append(desc|{'check':check})
        summary.append({k:desc[k] for k in ('name','r','q','states','T','C')}|{k:v for k,v in check.items() if k!='routes'})
    # Document a real rejected range, without passing it to C++.
    q8=Instance(4,8,range(4),[[(a,a+4*((a&1)*((a>>1)&1))) for a in range(4)],[(a,a) for a in (0,1,2,7)]],(0,1,2,7))
    assert q8.C>MAX
    limitation={'uncompressed_q8_C':q8.C,'int64_max':MAX,'reason':'Cumulative cost exceeds signed int64; instance was not sent to C++.'}
    (HERE/'factoring_physical_path_results.json').write_text(json.dumps({'checks':summary,'range_limitation':limitation},indent=2)+'\n')
    (HERE/'factoring_physical_path_certificates.json').write_text(json.dumps(full,indent=2)+'\n')
    (HERE/'factoring_physical_path_cases.txt').write_text(''.join(packets))
    print(json.dumps({'checks':summary,'range_limitation':limitation},indent=2))

if __name__=='__main__':main()
