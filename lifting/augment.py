"""Adjoin a supported generator to one substitution row when every required word is separated.

Rows at earlier nodes are shared. A positive increase on any path is preserved under
later substitutions, since counts are polynomials with nonnegative coefficients.
"""
import itertools
import json
from math import prod
from pathlib import Path
import sys
from typed_geometry import ALPHABET, families, typed

def compatible(u,v,sep):
    return any(sep[a][b] for a,b in zip(u,v))

def enlarge(rows,kids,sep):
    # Inverted lists of old generators. A machine integer bit denotes a generator.
    universe=sorted({tuple(w) for row in rows for w in row})
    index={w:i for i,w in enumerate(universe)}
    bits=[sum(1<<index[tuple(w)] for w in row) for row in rows]
    forbidden=[]
    for a,m in enumerate(bits):
        b=m
        for j,n in enumerate(bits):
            if a!=j and sep[a][j]: b |= n
        forbidden.append(b)
    support=[[i for i,x in enumerate(k) if x] for k in kids]
    allbits=(1<<len(universe))-1
    bad=[{a:sum(1<<i for i,w in enumerate(universe) if not sep[a][w[p]]) for a in s} for p,s in enumerate(support)]
    # Enumerate all positive-weight words. A row can accept multiple new words.
    # Process the largest rectangles first and check earlier insertions independently.
    words=sorted(itertools.product(*support),key=lambda w:prod(k[a] for k,a in zip(kids,w)),reverse=True)
    new=[[] for _ in rows]
    for w in words:
        hits=allbits
        for i,a in enumerate(w): hits &= bad[i][a]
        for j,row in enumerate(rows):
            if hits & forbidden[j]: continue
            if not all(compatible(w,v,sep) for i,other in enumerate(new) if i==j or sep[i][j] for v in other): continue
            new[j].append(w)
    return new

def run(base,schedule,r10,mode):
    if mode=='typed':
        letters=[(ALPHABET.index(i['family']),i['mask']) for i in schedule['letters']]
        sep=[[a==b and m!=n or not (m>>b & 1) or not (n>>a & 1) for b,n in letters] for a,m in letters]
        cube=families(base['I'],base['X'],base['pairs'],0)
        w=[s.bit_count() for s in typed(cube,letters)]
    else:
        sep=[[a+b in ('BO','BH','BV','NA','ND','NO','NH','NV','AD','AH','DV') or b+a in ('BO','BH','BV','NA','ND','NO','NH','NV','AD','AH','DV') for b in ALPHABET] for a in ALPHABET]
        w=[145,142,3,3,3,3,3]
    weights={}
    for n in schedule['nodes']:
        name=n['name']
        if n['kind']=='base':
            weights[name]=w
            continue
        t=schedule['tables'][n['kind']]
        isroot=(name==schedule['root'])
        if mode=='typed': rows=[r10['terminal_words']] if isroot else t['rows']
        else:
            r=[t] if isroot else [t[k] for k in ALPHABET]
            rows=[[[ALPHABET.index(c) for c in w] for w in row] for row in r]
        kids=[weights[c] for c in n['children']]
        new=enlarge(rows,kids,sep)
        out=[sum(prod(k[a] for k,a in zip(kids,v)) for v in list(row)+more) for row,more in zip(rows,new)]
        weights[name]=out
        print(json.dumps(dict(name=name,added=sum(map(len,new)),weight=out if isroot else None,rows=new)),flush=True)
    print('final',weights[schedule['root']][0])
if __name__=='__main__':
    run(*(json.loads(Path(p).read_text()) for p in sys.argv[1:4]),sys.argv[4])
