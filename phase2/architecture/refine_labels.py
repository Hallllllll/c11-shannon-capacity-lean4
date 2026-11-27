"""Refine one child of the terminal by a new symbol for a single certified rectangle."""
from collections import defaultdict
from itertools import product
from math import prod
from pathlib import Path
import argparse,json
from terminal_exchange import values


def search(c):
    v=values(c); sep=c['sep']; A=len(sep)
    idx={n['name']:n for n in c['nodes']}
    root=idx[c['root']]; children=root['children']
    old=c['tables'][root['table']][0]
    best=None
    for pos,child in enumerate(children):
        node=idx[child]; rows=c['tables'][node['table']]
        parts=[j for j in range(len(children)) if j!=pos]
        supports=[[a for a,x in enumerate(v[children[j]]) if x] for j in parts]
        others=sorted(product(*supports),key=lambda w:prod(v[children[j]][a] for j,a in zip(parts,w)),reverse=True)
        ow=[prod(v[children[j]][a] for j,a in zip(parts,w)) for w in others]
        masks=[{a:sum(1<<k for k,w in enumerate(old) if not sep[a][w[j]]) for a in support} for j,support in zip(parts,supports)]
        lanes=[sum(1<<k for k,w in enumerate(old) if w[pos]==a) for a in range(A)]
        by_required=defaultdict(list)
        for i,w in enumerate(others):
            shared=(1<<len(old))-1
            for mask,a in zip(masks,w):shared &= mask[a]
            req=sum(1<<a for a,lane in enumerate(lanes) if shared&lane)
            by_required[req].append(i)
        other_masks=[{a:sum(1<<k for k,w in enumerate(others) if not sep[a][w[i]]) for a in s} for i,s in enumerate(supports)]
        incompatible=[]
        for w in others:
            h=(1<<len(others))-1
            for a,m in zip(w,other_masks):h&=m[a]
            incompatible.append(h)
        cache={}; count=0; useful=0; top=0
        for z in sorted({tuple(w) for row in rows for w in row}):
            weight=prod(v[k][a] for k,a in zip(node['children'],z))
            if not weight:continue
            count+=1
            neighbors=sum(1<<a for a,row in enumerate(rows) if all(any(sep[x][y] for x,y in zip(z,u)) for u in row))
            if neighbors not in cache:
                pool=sorted(i for mask,grp in by_required.items() if mask & ~neighbors == 0 for i in grp)
                chosen=[];taken=0
                for i in pool:
                    if not ((taken>>i)&1):
                        chosen.append(i);taken|=incompatible[i]
                cache[neighbors]=(sum(ow[i] for i in chosen),chosen)
            factor,chosen=cache[neighbors]
            gain=weight*factor
            if not gain: continue
            useful+=1;top=max(top,gain)
            if best is None or gain>int(best['gain']):
                added=[]
                for i in chosen:
                    w=list(others[i]);w.insert(pos,A);added.append(w)
                best=dict(label=A,child=child,position=pos,rectangle=list(z),
                          neighbors=[i for i in range(A) if neighbors>>i&1],new_words=added,gain=str(gain))
        print(json.dumps(dict(child=child,unique_positive_rectangles=count,distinct_neighborhoods=len(cache),profitable=useful,top_gain=str(top))),flush=True)
    return best


def apply(c,e):
    A=e['label']; sep=c['sep'];assert A==len(sep)
    adjacent=set(e['neighbors'])
    for i,row in enumerate(sep):row.append(i in adjacent)
    sep.append([i in adjacent for i in range(A)]+[False])
    for b in c['bases'].values():b.append([])
    nodes=c['nodes']; root=c['root']
    tables={}
    for n in nodes:
        old=c['tables'][n['table']]
        if n['name']==root:tab=[old[0]+e['new_words']]
        else:tab=old+[[e['rectangle']] if n['name']==e['child'] else []]
        tables[n['name']]=tab;n['table']=n['name']
    c['tables']=tables
    m=values(c)[root][0]
    assert m==int(c['M'])+int(e['gain'])
    c['M']=str(m)
    return c


def main():
    p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('--rounds',type=int,default=2)
    p.add_argument('--replay',type=Path);p.add_argument('--output',type=Path)
    a=p.parse_args();c=json.loads(a.input.read_text())
    if a.replay:
        for line in a.replay.read_text().splitlines():
            e=json.loads(line)
            if 'rectangle' in e:apply(c,e)
    else:
        for i in range(a.rounds):
            e=search(c)
            if e is None:break
            apply(c,e);print(json.dumps(dict(**e,M=c['M']),separators=(',',':')),flush=True)
    if a.output:
        with a.output.open('x') as f:json.dump(c,f,separators=(',',':'))

if __name__=='__main__':main()
