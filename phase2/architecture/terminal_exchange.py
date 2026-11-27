"""Find deterministic profitable exchanges indexed by exact blockers in a terminal code."""
from collections import defaultdict
from itertools import product
from math import prod
from pathlib import Path
import argparse
import json


def values(c):
    v={k:list(map(len,rows)) for k,rows in c['bases'].items()}
    for n in c['nodes']:
        kids=[v[k] for k in n['children']]
        v[n['name']]=[sum(prod(x[a] for x,a in zip(kids,w)) for w in row)
                      for row in c['tables'][n['table']]]
    return v


def solve(c,rounds,prune=24):
    n=c['nodes'][-1]
    assert n['name']==c['root']
    rows=c['tables'][n['table']]; assert len(rows)==1
    ws=[tuple(w) for w in rows[0]]
    val=values(c)
    kids=[val[k] for k in n['children']]
    sep=c['sep']; supports=[[i for i,a in enumerate(v) if a] for v in kids]
    wt=lambda w:prod(v[i] for i,v in zip(w,kids))
    def apart(w,u):return any(sep[a][b] for a,b in zip(w,u))
    print(json.dumps(dict(supports=list(map(len,supports)),universe=prod(map(len,supports)),initial=str(sum(map(wt,ws))))),flush=True)
    for t in range(rounds):
        old=set(ws)
        conf=[{a:sum(1<<i for i,w in enumerate(ws) if not sep[a][w[j]]) for a in s}
              for j,s in enumerate(supports)]
        groups=defaultdict(list); counts=[0]*3
        for w in product(*supports):
            if w in old:continue
            h=conf[0][w[0]]
            for k in range(1,len(w)):h&=conf[k][w[k]]
            size=h.bit_count()
            if size>2:continue
            counts[size]+=1
            rm=[]
            while h:
                b=h&-h;rm.append(b.bit_length()-1);h^=b
            groups[tuple(rm)].append((wt(w),w))
        for k in groups:groups[k].sort(reverse=True)
        best=(0,(),())
        gains={}
        for k,group in list(groups.items()):
            pool=list(group)
            if k:
                pool+=groups.get((),[])
            if len(k)==2:
                for i in k:pool+=groups.get((i,),[])
            pool.sort(reverse=True)
            # Branch over several leaders then greedy completion. Always verify exact gain.
            for start in range(min(4,len(pool))):
                picked=[pool[start][1]]
                benefit=pool[start][0]
                for weight,w in pool:
                    if all(apart(w,x) for x in picked):
                        benefit+=weight;picked.append(w)
                gain=benefit-sum(wt(ws[i]) for i in k)
                if gain>best[0]:best=(gain,k,tuple(picked))
        # Merge compatible good moves with disjoint blockers; recompute conflicts next round.
        gain,k,pick=best
        print(json.dumps(dict(round=t,buckets=counts,blocker_sets=len(groups),gain=str(gain))),flush=True)
        if not gain:break
        rem=[ws[i] for i in k]
        ws=[w for w in ws if w not in rem]+list(pick)
        print(json.dumps(dict(remove=rem,add=pick,M=str(sum(map(wt,ws))))),flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('certificate',type=Path)
    parser.add_argument('--rounds',default=6,type=int)
    a=parser.parse_args();solve(json.loads(a.certificate.read_text()),a.rounds)
