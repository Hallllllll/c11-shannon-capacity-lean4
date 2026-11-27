"""Search punctured affine cubes with private ports, then evaluate the seven-family recurrence."""
from pathlib import Path
from itertools import product,permutations
from math import prod
import argparse, collections, json, runpy, sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from terminal_exchange import values

LAB='BNADOHV'
SEP={'BO','BH','BV','NA','ND','NO','NH','NV','AD','AH','DV'}
flip=[LAB.index(c) for c in 'BND AOVH'.replace(' ','')]
def coords(v):return [v%9,(v//9)%9,v//81]
def pack(w):return w[0]+9*w[1]+81*w[2]
def translate(x,t):return pack([(a+b)%9 for a,b in zip(coords(x),t)])
def ball(x):
    w=coords(x)
    return {pack([(a+b)%9 for a,b in zip(w,z)]) for z in product((-1,0,1),repeat=3)}
balls=[ball(x) for x in range(729)]
I={x for x in range(729) if sum(a*b for a,b in zip(coords(x),(1,2,4)))%9==0}
assert len(I)==81
def families(pairs,X):
    H={a for a,b in pairs};V={b for a,b in pairs}
    if len(H)!=len(pairs) or len(V)!=len(pairs) or any((balls[b]&V)!={b} for b in V):return
    if any(balls[a]&V!={b} for a,b in pairs):return
    hb=set.union(*(balls[x] for x in H));vb=set.union(*(balls[x] for x in V))
    B=I-H-vb
    return [B,X-hb-vb,(X&vb)-hb,(X&hb)-vb,H,H,V]
def schedules(source):
    u=runpy.run_path(str(source)); nodes,(key,ends),_,_=u['lng']
    tables={r:[[[LAB.index(t) for t in w] for w in u['RULES'][r][l]] for l in LAB] for _,r,_ in nodes}
    tables['Root']=[[[LAB.index(t) for t in w] for w in u['CODES'][key]]]
    schedule=[dict(name=k,table=r,children=ch) for k,r,ch in nodes]+[dict(name='root',table='Root',children=ends)]
    return dict(n=9,base_dimension=3,sep=[[a+b in SEP or b+a in SEP for b in LAB] for a in LAB],tables=tables,nodes=schedule,root='root',dimension=261)
def search(c):
    codes={}
    for perm in permutations((1,2,4)):
        for signs in product((-1,1),repeat=3):
            coeff=tuple(x*y for x,y in zip(perm,signs))
            for s in range(9):
                X=frozenset(v for v in range(729) if sum(a*b for a,b in zip(coords(v),coeff))%9==s)
                codes.setdefault(X,(coeff,s))
    profiles={}
    for b in range(1,9):
        for a in sorted(balls[b]&I):
            for shifts in [[],[(1,0,2)],[(1,0,2),(2,0,4)],[(2,1,8)],[(4,0,8)]]:
                ps=[(a,b)]+[(translate(a,t),translate(b,t)) for t in shifts if translate(a,t) in I]
                for X,descriptor in codes.items():
                    F=families(ps,X)
                    if F is not None:
                        w=tuple(map(len,F))
                        profiles.setdefault(w,([list(pair) for pair in ps],descriptor,F))
    best=0;winner=None
    for w,(ps,descriptor,F) in profiles.items():
        c['bases']={'R1':[sorted(r) for r in F],'Rf':[sorted(F[i]) for i in flip]}
        m=values(c)['root'][0]
        if m>best: best=m;winner=(ps,descriptor,F)
    ps,descriptor,F=winner
    c['bases']={'R1':[sorted(r) for r in F],'Rf':[sorted(F[i]) for i in flip]}
    assert values(c)['root'][0]==best;c['M']=str(best)
    print(json.dumps(dict(affine_cubes=len(codes),profiles=len(profiles),pairs=ps,companion=descriptor,sizes=list(map(len,F)),M=str(best),target=str(81**87),above=best>81**87,d=261)),flush=True)
    return c
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--schedule-out',type=Path)
    a=p.parse_args();c=schedules(a.source)
    if a.schedule_out:a.schedule_out.write_text(json.dumps(c,separators=(',',':'))+'\n')
    c=search(c);a.out.write_text(json.dumps(c,separators=(',',':'))+'\n')
