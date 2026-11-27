"""Split a terminal child's output symbol into context-specific, reoptimized rows."""
from collections import defaultdict
from itertools import product
from math import prod
from pathlib import Path
import argparse,json
from terminal_exchange import values


def choose(c, restricted=None):
    sep=c['sep']; A=len(sep); idx={n['name']:n for n in c['nodes']}
    root=idx[c['root']]; children=root['children']; old=c['tables'][root['table']][0];v=values(c)
    best=None
    for j,child in enumerate(children):
        if restricted and restricted != child: continue
        n=idx[child];cs=n['children']; rows=c['tables'][n['table']]
        words=sorted(product(*[[i for i,w in enumerate(v[k]) if w] for k in cs]),
                     key=lambda u:prod(v[k][i] for k,i in zip(cs,u)),reverse=True)
        ind={w:i for i,w in enumerate(words)}
        ww=[prod(v[k][i] for k,i in zip(cs,w)) for w in words]
        # Word and row conflict masks over every positive generator.
        full=(1<<len(words))-1
        conflict=[{a:sum(1<<i for i,w in enumerate(words) if not sep[a][w[t]]) for a in set(w[t] for w in words)} for t in range(len(cs))]
        bad=[]
        for w in words:
            hits=full
            for a,m in zip(w,conflict):hits&=m[a]
            bad.append(hits)
        rowbad=[]
        for row in rows:
            b=0
            for w in row:
                u=tuple(w)
                if u in ind:b|=bad[ind[u]]
                else:
                    b|=sum(1<<i for i,z in enumerate(words) if not any(sep[x][y] for x,y in zip(u,z)))
            rowbad.append(b)
        others=[i for i in range(len(children)) if i!=j]
        masks=[{a:sum(1<<p for p,w in enumerate(old) if not sep[a][w[t]]) for a in set(w[t] for w in old)} for t in others]
        lanes=[sum(1<<p for p,w in enumerate(old) if w[j]==a) for a in range(A)]
        groups=defaultdict(list)
        for k,w in enumerate(old):
            rest=(1<<len(old))-1
            for t,m in zip(others,masks):rest&=m[w[t]]
            rest&=~(1<<k)
            required=sum(1<<a for a,l in enumerate(lanes) if l&rest)
            groups[w[j],required].append((k,prod(v[children[t]][w[t]] for t in others)))
        best_here=0; good=0; tried=0
        for (a,req),items in groups.items():
            blocked=0
            for b,mask in enumerate(rowbad):
                if req>>b&1:blocked|=mask
            rows_indices=[ind[tuple(w)] for w in rows[a] if tuple(w) in ind]
            def pack(seed):
                taken=blocked;sel=[];weight=0
                for i in seed:
                    if taken>>i&1: continue
                    sel.append(i);weight+=ww[i];taken|=bad[i]
                available=full&~taken
                while available:
                    bit=available&-available;i=bit.bit_length()-1
                    sel.append(i);weight+=ww[i];available&=~bad[i]
                return weight,sel
            # Keep the old row, rebuild by weight, or drop one heavy blocker and repair.
            trials=[rows_indices,[]]
            ordered=sorted(rows_indices,key=lambda i:ww[i])
            for skip in ordered[:4]+ordered[-2:]:trials.append([k for k in rows_indices if k!=skip])
            for trial in trials:
                tried+=1
                weight,sel=pack(trial)
                if weight<=v[child][a]:continue
                good+=1
                bits=sum(1<<i for i in sel)
                neighbors=sum(1<<b for b in range(A) if not rowbad[b]&bits)
                # Any occurrence of the original label whose other-coordinate context
                # only requires these edges may use the new label. Distinct relabelled
                # occurrences had the same old symbol so already separate elsewhere.
                hits=[(k,cw) for (b,needed),pairs in groups.items() if b==a and needed&~neighbors==0 for k,cw in pairs]
                gain=(weight-v[child][a])*sum(cw for k,cw in hits)
                if gain>best_here:best_here=gain
                if gain>0 and (best is None or gain>int(best['gain'])):
                    best=dict(child=child,position=j,label=A,source=a,new_row=[words[i] for i in sel],neighbors=[b for b in range(A) if neighbors>>b&1],replace=[old[k] for k,_ in hits],gain=str(gain))
        print(json.dumps(dict(child=child,candidate_rectangles=len(words),contexts=len(groups),packings=tried,positive=good,best=str(best_here))),flush=True)
    return best


def apply(c,e):
    new=e['label'];assert new==len(c['sep'])
    nb=set(e['neighbors'])
    for i,row in enumerate(c['sep']):row.append(i in nb)
    c['sep'].append([i in nb for i in range(new)]+[False])
    for base in c['bases'].values():base.append([])
    tables={}
    wanted=set(map(tuple,e['replace']))
    for n in c['nodes']:
        tab=c['tables'][n['table']]
        if n['name']==c['root']:
            row=[]
            assert wanted<=set(map(tuple,tab[0]))
            for old in tab[0]:
                w=old[:]
                if tuple(old) in wanted:w[e['position']]=new
                row.append(w)
            newtab=[row]
        else:newtab=tab+[e['new_row'] if n['name']==e['child'] else []]
        tables[n['name']]=newtab;n['table']=n['name']
    c['tables']=tables
    m=values(c)[c['root']][0]
    assert m==int(c['M'])+int(e['gain'])
    c['M']=str(m)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('--rounds',type=int,default=3)
    p.add_argument('--child');p.add_argument('--replay',type=Path);p.add_argument('--output',type=Path)
    a=p.parse_args();c=json.loads(a.input.read_text())
    if a.replay:
        for line in a.replay.read_text().splitlines():
            e=json.loads(line)
            if 'new_row' in e:apply(c,e)
    else:
        for i in range(a.rounds):
            e=choose(c,a.child)
            if e is None:break
            apply(c,e);print(json.dumps({**e,'M':c['M']},separators=(',',':')),flush=True)
    if a.output:
        with a.output.open('x') as f:json.dump(c,f,separators=(',',':'))
