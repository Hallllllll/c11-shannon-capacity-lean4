"""Remove globally dormant generators, then greedily pack supported rectangles."""
from itertools import product
from math import prod
from pathlib import Path
import json
import sys
from terminal_exchange import values


def adjoints(c,v):
    g={k:[0]*len(x) for k,x in v.items()}
    g[c['root']]=[1]
    for n in reversed(c['nodes']):
        cs=n['children']
        for coef,row in zip(g[n['name']],c['tables'][n['table']]):
            if not coef:continue
            for w in row:
                terms=[v[k][a] for k,a in zip(cs,w)]
                for j,k in enumerate(cs):
                    g[k][w[j]]+=coef*prod(terms[:j])*prod(terms[j+1:])
    return g


def augment(rows,kids,sep,grad):
    old=[(a,tuple(w)) for a,row in enumerate(rows) for w in row]
    supports=[[i for i,k in enumerate(child) if k] for child in kids]
    row_masks=[0]*len(rows)
    for i,(a,_) in enumerate(old):row_masks[a]|=1<<i
    def relevant(a,b):return a==b or (len(rows)>1 and sep[a][b])
    needs=[sum(m for b,m in enumerate(row_masks) if relevant(a,b)) for a in range(len(rows))]
    bad=[{a:sum(1<<i for i,(_,w) in enumerate(old) if not sep[a][w[j]]) for a in s} for j,s in enumerate(supports)]
    cutoff=(1<<len(old))-1
    candidates=[]
    for w in product(*supports):
        hit=cutoff
        for j,a in enumerate(w):hit&=bad[j][a]
        weight=prod(child[a] for child,a in zip(kids,w))
        for a,g in enumerate(grad):
            if g and not (hit&needs[a]):candidates.append((weight*g,a,w))
    new=[]
    for _,a,w in sorted(candidates,reverse=True):
        if all(not relevant(a,b) or any(sep[i][j] for i,j in zip(w,u)) for b,u in new):
            new.append((a,w))
    return new


def main(c):
    # Give each DAG node its own table, permitting occurrence-specific substitutions.
    tables={n['name']:[[w[:] for w in r] for r in c['tables'][n['table']]] for n in c['nodes']}
    for n in c['nodes']:n['table']=n['name']
    c['tables']=tables
    for it in range(4):
        v=values(c);base=v[c['root']][0];g=adjoints(c,v)
        patch=[]
        for n in c['nodes']:
            k=n['name'];cs=n['children']
            for a,row in enumerate(tables[k]):
                kept=[]
                for w in row:
                    if g[k][a] and all(v[h][x] for h,x in zip(cs,w)): kept.append(w)
                    else:patch.append((k,a,'-',w))
                tables[k][a]=kept
        assert values(c)[c['root']][0]==base
        for n in c['nodes']:
            k=n['name']; cs=n['children']; kids=[v[h] for h in cs]
            new=augment(tables[k],kids,c['sep'],g[k])
            for a,w in new:
                tables[k][a].append(list(w));patch.append((k,a,'+',w))
            v[k]=[sum(prod(child[a] for child,a in zip(kids,w)) for w in row) for row in tables[k]]
        m=v[c['root']][0]
        print(json.dumps(dict(round=it,start=str(base),M=str(m),operations=len(patch),add=sum(op=='+' for _,_,op,_ in patch))),flush=True)
        if m<=base:break
        print(json.dumps(dict(edits=patch),separators=(',',':')),flush=True)

if __name__=='__main__':main(json.loads(Path(sys.argv[1]).read_text()))
