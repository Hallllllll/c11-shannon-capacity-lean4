"""Translate Inan's explicit flag recursion into a typed rectangle DAG."""
import argparse, itertools, json, runpy
from pathlib import Path
from math import prod
import numpy as np


def convert(source):
    u=runpy.run_path(str(source))
    lab=u['LAB']; ix=u['IX']; sep_coarse=u['sep']; sig=u['SIG']; hvo=u['hvo']
    nodes, (terminal_key,end_children), _, power=u['lng']
    D=u['val']; dim=6*power
    def reclass(a,f,moved):
        name='N' if a in 'AD' and not(f&hvo) else a
        nf=f | (1<<ix['N'] if any(moved[x] and f>>ix[x]&1 for x in 'AD') else 0)
        return name,nf
    def flags_for(ds,rule):
        r=[[(a,tuple(ix[c] for c in w)) for w in rule[a]] for a in lab]
        def mask(fs):
            return sum(1<<j for j,row in enumerate(r) if any(all(f>>t&1 for t,f in zip(w,fs)) for _,w in row))
        cache={}
        arr=[]
        for a in lab:
            for word in rule[a]:
                for fs in itertools.product(*(d[b].keys() for d,b in zip(ds,word))):
                    if fs not in cache:cache[fs]=mask(fs)
                    arr.append((a,cache[fs],tuple(zip(word,fs))))
        return arr
    ts={}
    schedule=[]
    alphabet=set((a,f) for dct in D.values() for a,g in dct.items() for f in g)
    for name,rule,children in nodes:
        raw=flags_for([D[k] for k in children],u['RULES'][rule])
        mv={a:any(aa==a and not(f&hvo) for aa,f,_ in raw) for a in 'AD'}
        tab={}
        for a,f,w in raw:
            key=reclass(a,f,mv) if name in u['INTERNAL'] else (a,f)
            tab.setdefault(key,[]).append(w);alphabet.add(key)
        ts[name]=tab;schedule.append(dict(name=name,table=name,children=children))
        assert set(tab)=={(a,f) for a,g in D[name].items() for f in g}
    ends=[]
    for k in end_children:
        name='term_'+k;d=D[k];mv={a:any(not(f&hvo) for f in d[a]) for a in 'AD'}
        tab={}
        for a,group in d.items():
            for f in group:
                key=reclass(a,f,mv);tab.setdefault(key,[]).append(((a,f),));alphabet.add(key)
        ts[name]=tab;schedule.append(dict(name=name,table=name,children=[k]));ends.append(name)
    letters=sorted(alphabet);I={k:j for j,k in enumerate(letters)}
    sep=[[a==b and f!=g or sep_coarse(a,b) or not(f>>ix[b]&1) or not(g>>ix[a]&1) for b,g in letters] for a,f in letters]
    assert not any(sep[i][i] for i in range(len(letters)))
    output={name:[[[I[z] for z in w] for w in tab.get(key,[])] for key in letters] for name,tab in ts.items()}
    final=[]
    for word in u['CODES'][terminal_key]:
        for combo in itertools.product(*[[k for k in ts[child] if k[0]==b] for b,child in zip(word,ends)]):
            final.append([I[z] for z in combo])
    output['root']=[final]; schedule.append(dict(name='root',table='root',children=ends))
    F=u['F']; fl=np.zeros(u['N'],np.uint8)
    for a in lab:fl|=u['dil'](F[a]).astype(np.uint8)<<ix[a]
    bases={n:[[] for _ in letters] for n in ('R1','Rf')}
    for a in lab:
        for f in D['R1'][a]:
            ids=np.flatnonzero(F[a]&(fl==f)).tolist()
            bases['R1'][I[(a,f)]]=ids
            pf=sum(1<<ix[sig[b]] for b in lab if f>>ix[b]&1)
            bases['Rf'][I[(sig[a],pf)]]=ids
    c=dict(n=13,base_dimension=6,sep=sep,bases=bases,tables=output,nodes=schedule,root='root',M=str(u['Mnew']),dimension=dim)
    sizes={n:list(map(len,groups)) for n,groups in bases.items()}
    for node in schedule:
        cs=[sizes[k] for k in node['children']];sizes[node['name']]=[sum(prod(v[a] for v,a in zip(cs,w)) for w in row) for row in output[node['name']]]
    assert sizes['root']==[int(c['M'])]
    stats=dict(d=dim,M=c['M'],labels=len(letters),nodes=len(schedule),terminal=len(final),words=sum(len(row) for tab in output.values() for row in tab),supports=[sum(x>0 for x in sizes[k]) for k in ends])
    print('TYPED',json.dumps(stats),flush=True)
    return c

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('output',type=Path);a=p.parse_args()
    c=convert(a.source)
    with a.output.open('x') as f:json.dump(c,f,separators=(',',':'))
