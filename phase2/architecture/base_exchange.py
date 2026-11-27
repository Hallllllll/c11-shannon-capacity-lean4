"""Globally rescore base-cell membership exchanges in the entire substitution DAG."""
import argparse
from itertools import product
from math import prod
from pathlib import Path
import json


def evaluate(cert, families):
    base = cert['bases']
    assert list(base) == ['v']
    values = {'v': list(map(len, families))}
    rows = cert['tables']
    for n in cert['nodes']:
        kids = [values[c] for c in n['children']]
        values[n['name']] = [sum(prod(v[a] for v, a in zip(kids, w)) for w in row)
                             for row in rows[n['table']]]
    gradients = {k: [0]*len(v) for k,v in values.items()}
    gradients[cert['root']] = [1]
    for n in reversed(cert['nodes']):
        children = n['children']
        for g, row in zip(gradients[n['name']], rows[n['table']]):
            if g:
                for w in row:
                    factors = [values[c][a] for c,a in zip(children,w)]
                    for i,(child,a) in enumerate(zip(children,w)):
                        gradients[child][a] += g * prod(factors[:i]) * prod(factors[i+1:])
    return values[cert['root']][0], gradients['v']


def options(cert, families, gradients):
    n = cert['n']
    d = cert['base_dimension']
    sep = cert['sep']
    vertices = n**d
    occupied = [0]*vertices
    slots = []
    masks = []
    for a,row in enumerate(families):
        mask = 0
        for v in sorted(row):
            bit = 1 << len(slots)
            slots.append((a,v))
            occupied[v] |= bit
            mask |= bit
        masks.append(mask)
    def ball(x):
        coords = [(x//n**i)%n for i in range(d)]
        for z in product(*[[(c-1)%n,c,(c+1)%n] for c in coords]):
            yield sum(k*n**i for i,k in enumerate(z))
    near = []
    for v in range(vertices):
        b=0
        for u in ball(v): b |= occupied[u]
        near.append(b)
    moves=[]
    for a,row in enumerate(families):
        if gradients[a]==0: continue
        blocked=sum(m for i,m in enumerate(masks) if i==a or sep[a][i])
        for x in range(vertices):
            if x in row: continue
            hits=near[x]&blocked
            if hits.bit_count()>2:continue
            rem=[]
            while hits:
                bit=hits&-hits
                rem.append(slots[bit.bit_length()-1])
                hits^=bit
            score=gradients[a]-sum(gradients[i] for i,_ in rem)
            if score>0:
                moves.append((score,a,x,tuple(rem)))
    return sorted(moves,reverse=True)


def main():
    p=argparse.ArgumentParser()
    p.add_argument('certificate',type=Path)
    p.add_argument('--rounds',type=int,default=15)
    a=p.parse_args()
    cert=json.loads(a.certificate.read_text())
    families=[set(row) for row in cert['bases']['v']]
    for it in range(a.rounds):
        base,grad=evaluate(cert,families)
        moves=options(cert,families,grad)
        print(json.dumps(dict(round=it,cardinality=str(base),positive_gradient_moves=len(moves))),flush=True)
        # Several geometric moves can induce exactly the same count vector.
        seen=set()
        for _,label,x,remove in moves:
            key=(label,tuple(sorted(i for i,_ in remove)))
            if key in seen:continue
            seen.add(key)
            trial=[r.copy() for r in families]
            for i,v in remove:trial[i].remove(v)
            trial[label].add(x)
            m,_=evaluate(cert,trial)
            if m>base:
                print(json.dumps(dict(add=[label,x],remove=remove,M=str(m))),flush=True)
                families=trial
                break
        else:break

if __name__=='__main__':main()
