#!/usr/bin/env python3
"""Exact arithmetic/type pilot for unrestricted-MZT layered transition paths."""
from dataclasses import dataclass
from itertools import combinations_with_replacement, product
from math import comb
import json
from pathlib import Path

@dataclass
class Option:
    position: int
    left: int | None
    right: int | None
    group: tuple
    anchor: tuple

class Instance:
    def __init__(self, r, q, starts, transitions, finishes):
        assert isinstance(r,int) and isinstance(q,int) and r >= 2 and q >= 1
        assert len(transitions) == r-2
        starts,finishes=set(starts),set(finishes)
        transitions=[set(relation) for relation in transitions]
        is_state=lambda a:isinstance(a,int) and 0<=a<q
        assert all(is_state(a) for a in starts|finishes)
        assert all(isinstance(pair,tuple) and len(pair)==2 and all(is_state(a) for a in pair)
                   for relation in transitions for pair in relation)
        self.r,self.q=r,q
        self.p=r; self.t=(r+1)**2; self.s=2*self.t-r
        self.B=1+self.s*max(4*r*r,2*r*(q-1))
        self.d={}
        for x in range(2,2*r+1):
            for a in (range(q) if x%2 else [0]):
                self.d[('small',x,a)]=1+self.B*x+self.B**2*x*x+self.B**3*a+self.B**4*x*a
        self.small=list(self.d)
        self.D=max(self.d.values()); self.T=(2*self.s+1)*self.D; self.K=self.T+1
        self.C=self.s*self.K-r*self.T
        self.options=[]
        rels=[{(None,a) for a in starts}]+[set(x) for x in transitions]+[{(a,None) for a in finishes}]
        for i,rel in enumerate(rels,1):
            for a,b in sorted(rel,key=repr):
                assert a is None or 0<=a<q
                assert b is None or 0<=b<q
                h=1 if i==1 else (4*r+5 if i==r else 2*r+2)
                row=[]
                if a is not None: row.append(('small',2*i-1,a))
                if b is not None: row.append(('small',2*i+1,b))
                row += [('small',2*i,0)]*(h-len(row))
                anchor=('anchor',i,a,b)
                self.d[anchor]=self.T-sum(self.d[x] for x in row)
                group=tuple([anchor]+row)
                assert sum(self.d[x] for x in group)==self.T
                assert 2*self.d[anchor]>self.T
                self.options.append(Option(i,a,b,group,anchor))
        anchors=[self.d[o.anchor] for o in self.options]
        assert len(set(anchors))==len(anchors)
        assert all(self.d[x]<self.K for x in self.d)

    def scalar_check(self):
        """Enumerate raw small-city multisets, with no moment pruning."""
        targets={self.T-self.d[o.anchor]:o for o in self.options}
        found={k:[] for k in targets}; checked=0
        def visit(index, remaining, total, counts):
            nonlocal checked
            if index==len(self.small):
                checked+=1
                if total in found: found[total].append(tuple(counts))
                return
            d=self.d[self.small[index]]
            for m in range(remaining+1):
                visit(index+1,remaining-m,total+m*d,counts+[m])
        visit(0,self.s,0,[])
        for target,option in targets.items():
            expect=tuple(option.group.count(x) for x in self.small)
            assert found[target]==[expect], (option,found[target],expect)
        return {'raw_multisets_checked':checked,'anchors_checked':len(targets)}

    def population_check(self):
        accepted=[]; cardinality_ok=0; checked=0
        for chosen in combinations_with_replacement(range(len(self.options)),self.r):
            checked+=1
            opts=[self.options[i] for i in chosen]
            if sum(len(o.group) for o in opts)!=self.s: continue
            cardinality_ok+=1
            groups=[o.group for o in opts]
            feasible=parity_gaussian(groups)
            if not feasible: continue
            assert sorted(o.position for o in opts)==list(range(1,self.r+1))
            ordered=sorted(opts,key=lambda o:o.position)
            assert all(ordered[i].right==ordered[i+1].left for i in range(self.r-1))
            states=tuple(o.right for o in ordered[:-1])
            assert sum(self.K-self.d[x] for row in groups for x in row)==self.C
            accepted.append(states)
        direct=[]
        for states in product(range(self.q),repeat=self.r-1):
            seq=[(None,states[0])]+list(zip(states[:-1],states[1:]))+[(states[-1],None)]
            if all(any(o.position==i and (o.left,o.right)==ab for o in self.options) for i,ab in enumerate(seq,1)):
                direct.append(states)
        assert sorted(accepted)==sorted(direct), (accepted,direct)
        return {'unordered_populations_checked':checked,'cardinality_compatible_populations':cardinality_ok,'accepted_paths':sorted(accepted)}

def parity_gaussian(groups):
    """Literal Definition 2.1 linear equations over GF(2), not graph connectivity."""
    cities=sorted(set(x for row in groups for x in row),key=repr)
    incidences=[(k,x) for k,row in enumerate(groups) for x in sorted(set(row),key=repr)]
    n=len(incidences); equations=[]
    for k,row in enumerate(groups):
        mask=sum(1<<j for j,(kk,x) in enumerate(incidences) if kk==k)
        equations.append((mask,(len(row)+1)%2))
    for city in cities:
        equations.append((sum(1<<j for j,(k,x) in enumerate(incidences) if x==city),0))
    basis={}
    for mask,rhs in equations:
        while mask:
            bit=mask.bit_length()-1
            if bit not in basis:
                basis[bit]=(mask,rhs); break
            other,val=basis[bit];mask^=other;rhs^=val
        if not mask and rhs: return False
    return True

def main():
    results={}
    for r,q in [(2,2),(2,3),(3,2),(3,3),(4,2)]:
        relation=list(product(range(q),repeat=2))
        inst=Instance(r,q,range(q),[relation]*(r-2),range(q))
        data={'r':r,'q':q,'n':len(inst.d),'p':inst.p,'t':inst.t,'s':inst.s,'B':inst.B,'T':inst.T,'cost_bound':inst.C}
        if r==2: data.update(inst.scalar_check())
        data.update(inst.population_check())
        results[f'all_transitions_r{r}_q{q}']=data

    # Start holds (u,v); gate 1 writes z=u AND v into bit 2; gate 2
    # independently checks the same u,v AND and retains the state. Its
    # annotation is the second output, avoiding enumeration of a global circuit.
    first=[(a,a+4*((a&1)*((a>>1)&1))) for a in range(4)]
    after=[b for a,b in first]
    second=[(a,a) for a in after if (a>>2)==((a&1)*((a>>1)&1))]
    inst=Instance(4,8,range(4),[first,second],after)
    data={'r':4,'q':8,'n':len(inst.d),'B':inst.B,'T':inst.T,'first_gate_transitions':first,'second_gate_transitions':second}
    data.update(inst.population_check())
    assert data['accepted_paths']==[(0,0,0),(1,1,1),(2,2,2),(3,7,7)]
    assignments=[]
    for a,b,c in data['accepted_paths']:
        u,v=a&1,(a>>1)&1
        assignments.append({'u':u,'v':v,'gate_1_output':b>>2,'gate_2_output':c>>2})
    data['decoded_assignments']=assignments
    results['two_inputs_two_AND_gates']=data

    # Fixed-bit addition 11_2 + 01_2 = 100_2. State is the carry.
    # In each column, retain exactly (incoming,outgoing) satisfying
    # a+b+incoming = result_bit+2*outgoing.
    def carry_relation(a,b,n):
        return [(c,d) for c,d in product(range(2),repeat=2) if a+b+c==n+2*d]
    carry=Instance(4,2,[0],[carry_relation(1,1,0),carry_relation(1,0,0)],[1])
    results['changing_carry_path']=carry.population_check()

    path=Path(__file__).with_name('factoring_transition_path_results.json')
    path.write_text(json.dumps(results,indent=2)+'\n')
    print(json.dumps(results,indent=2))
    print('Wrote',path)
if __name__=='__main__': main()
