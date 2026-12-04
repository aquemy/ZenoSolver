from itertools import product, combinations, combinations_with_replacement
import json

def literal(groups):
    choices=[]
    for g in groups:
        sup=sorted(set(g))
        choices.append([set(h) for k in range(len(sup)+1)
                        if k%2==(len(g)+1)%2 for h in combinations(sup,k)])
    for rows in product(*choices):
        parity=set()
        for row in rows: parity.symmetric_difference_update(row)
        if not parity: return True
    return False

def components(groups):
    unseen=set(range(len(groups))); out=[]
    while unseen:
        block={unseen.pop()}; todo=list(block)
        while todo:
            u=todo.pop()
            neighbors={v for v in unseen if set(groups[u])&set(groups[v])}
            unseen-=neighbors; block|=neighbors; todo.extend(neighbors)
        out.append(block)
    return out

def classified_cycle():
    rows=[]
    for x0,x1,y0,y1 in product((0,1),repeat=4):
        values=[x0,x1,y0,y1]
        ports=[f'A{x0}',f'A{x1}',f'B{y0}',f'B{y1}']
        groups=[(port,f'private:{j}') for j,port in enumerate(ports)]
        for j,(x,y) in enumerate(((x0,y0),(x1,y1))):
            groups.append((f'A{x}',f'B{y}',f'z:{j}:{x&y}',f'w:{j}:{x^y}',f'gate:{j}'))
        # Explicit original parity witness, independent of component criterion.
        eta=[{port} for port in ports]+[{f'A{x0}',f'B{y0}'},{f'A{x1}',f'B{y1}'}]
        assert all(e<=set(g) and len(e)%2==(len(g)+1)%2 for e,g in zip(eta,groups))
        assert all(sum(city in e for e in eta)%2==0 for city in set().union(*eta))
        assert literal(groups)
        rows.append(dict(values=values, outputs=[x0&y0,x1&y1],
                         consistent=x0==x1 and y0==y1, admissible=True))
    assert sum(row['consistent'] for row in rows)==4
    return rows

def connector_check():
    options=[g for size in range(1,4) for g in combinations_with_replacement(range(3),size)]
    tested=0; repaired=0
    for p in range(1,5):
        for groups in combinations_with_replacement(options,p):
            odd=[b for b in components(groups) if sum(len(groups[i])%2==0 for i in b)%2]
            if len(odd)%2 or not odd: continue
            tested+=1
            assert not literal(groups)
            # Expose all original cities. Representatives of different components differ.
            ports=[groups[min(block)][0] for block in odd]
            connector=tuple(ports)+('private',)
            assert len(connector)%2==1
            # Rename original city integers to strings to keep literal sorting uniform.
            extended=[tuple(map(str,g)) for g in groups]+[tuple(map(str,connector))]
            assert literal(extended)
            repaired+=1
    return dict(populations_tested=tested,populations_repaired=repaired)

if __name__=='__main__':
    print(json.dumps(dict(cycle=classified_cycle(),connector=connector_check()),indent=2))
