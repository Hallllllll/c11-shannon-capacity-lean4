"""Optimize small transversal neighborhoods in a weighted, typed substitution DAG."""
import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from itertools import product
from math import prod
from pathlib import Path
import json
from prune_augment import adjoints
from terminal_exchange import values


def solve_node(job):
    name,rows,sep,sizes,g,limit=job
    cells=[(a,tuple(w)) for a,row in enumerate(rows) for w in row]
    active=[a for a,w in enumerate(g) if w]
    masks=[sum(1<<i for i,(b,_) in enumerate(cells) if b==a or sep[a][b]) for a in active]
    supports=[[a for a,x in enumerate(v) if x] for v in sizes]
    bad=[{a:sum(1<<i for i,(_,w) in enumerate(cells) if not sep[a][w[j]]) for a in s}
         for j,s in enumerate(supports)]
    cellset=set(cells)
    def value(a,w):return g[a]*prod(v[x] for v,x in zip(sizes,w))
    def allowed(x,y):
        a,w=x;b,u=y
        return (a!=b and not sep[a][b]) or any(sep[i][j] for i,j in zip(w,u))
    buckets=defaultdict(list)
    coverage=[0]*3
    for w in product(*supports):
        h=bad[0][w[0]]
        for j in range(1,len(w)):h&=bad[j][w[j]]
        weight=prod(v[x] for v,x in zip(sizes,w))
        for a,mask in zip(active,masks):
            bits=h&mask
            size=bits.bit_count()
            if size>2 or (a,w) in cellset:continue
            ids=[]
            while bits:
                b=bits&-bits;ids.append(b.bit_length()-1);bits^=b
            coverage[size]+=1
            buckets[tuple(ids)].append((g[a]*weight,(a,w)))
    for group in buckets.values():group.sort(reverse=True)
    promising=[]
    for ids,group in buckets.items():
        pool=list(group)
        if ids:pool+=buckets.get((),[])
        if len(ids)==2:
            for i in ids:pool+=buckets.get((i,),[])
        cost=sum(value(*cells[i]) for i in ids)
        if sum(u for u,_ in pool)<=cost:continue
        pool.sort(reverse=True)
        chosen=[]
        for w,x in pool:
            if all(allowed(x,y) for y in chosen):chosen.append(x)
        gain=sum(value(*x) for x in chosen)-cost
        promising.append((gain,ids,chosen,pool))
    promising.sort(key=lambda z:z[0],reverse=True)
    results=[]
    for rank,(gain,ids,selected,pool) in enumerate(promising[:limit]):
        # An integer-scaled MILP proposes an alternative packing. Every retained gain is exact.
        if rank<2 and 2<=len(pool)<=80:
            import numpy as np
            from scipy.optimize import Bounds, LinearConstraint, milp
            from scipy.sparse import coo_matrix
            pairs=[(i,j) for i,(_,a) in enumerate(pool) for j,(_,b) in enumerate(pool[:i]) if not allowed(a,b)]
            if pairs:
                nn=len(pool); rr=np.repeat(np.arange(len(pairs)),2); cc=np.array(pairs).reshape(-1)
                A=coo_matrix((np.ones(len(cc)),(rr,cc)),shape=(len(pairs),nn)).tocsr()
                top=pool[0][0]
                obj=np.array([-max(1,w*1000000//top) for w,_ in pool],dtype=float)
                res=milp(obj,integrality=np.ones(nn),bounds=Bounds(0,1),constraints=LinearConstraint(A,-np.inf,1),options={'time_limit':1})
                if res.x is not None:
                    alternative=[x for x,f in zip((x for _,x in pool),res.x) if f>.5]
                    if all(allowed(x,y) for i,x in enumerate(alternative) for y in alternative[:i]):
                        other=sum(value(*x) for x in alternative)-sum(value(*cells[i]) for i in ids)
                        if other>gain:gain,selected=other,alternative
        if gain>0:results.append((gain, [cells[i] for i in ids],selected))
    return name,coverage,results


def run(c,rounds,workers):
    c['tables']={n['name']:[[list(w) for w in row] for row in c['tables'][n['table']]] for n in c['nodes']}
    for n in c['nodes']:n['table']=n['name']
    with ProcessPoolExecutor(max_workers=workers) as ex:
        for it in range(rounds):
            v=values(c);root=c['root'];prev=v[root][0];g=adjoints(c,v)
            jobs=[(n['name'],c['tables'][n['table']],c['sep'],[v[k] for k in n['children']],g[n['name']],6) for n in c['nodes'] if n['name']!=root]
            candidates=[]
            for name,coverage,res in ex.map(solve_node,jobs):
                print(json.dumps(dict(round=it,node=name,coverage=coverage,proposals=len(res))),flush=True)
                if res:candidates.extend((z[0],name,z[1],z[2]) for z in res)
            used=set()
            for gain,name,rem,add in sorted(candidates,reverse=True):
                if name in used:continue
                rows=c['tables'][name]
                for a,w in rem:rows[a].remove(list(w))
                for a,w in add:rows[a].append(list(w))
                m=values(c)[root][0]
                if m>prev:
                    print(json.dumps(dict(node=name,remove=rem,add=add,previous=str(prev),M=str(m))),flush=True)
                    prev=m;used.add(name)
                else:
                    for a,w in add:rows[a].remove(list(w))
                    for a,w in rem:rows[a].append(list(w))
            print(json.dumps(dict(round=it,accepted=len(used),M=str(prev))),flush=True)
            if not used:break

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('certificate',type=Path);p.add_argument('--rounds',type=int,default=6);p.add_argument('--workers',type=int,default=6)
    a=p.parse_args();run(json.loads(a.certificate.read_text()),a.rounds,a.workers)
