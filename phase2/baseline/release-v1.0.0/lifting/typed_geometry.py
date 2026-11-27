"""Reassign individual 3-coordinate bases in Protti's typed schedule."""
import itertools
import json
import sys
from pathlib import Path
from schedule import derivatives,up
from geometry import coords,pack,ball

ALPHABET='BNADOHV'
def mask(vertices):
    return sum(1<<v for v in vertices)

def members(bits):
    while bits:
        v=(bits & -bits).bit_length()-1
        yield v
        bits &= bits-1

def grow(bits):
    result=0
    for x in members(bits): result |= ball_cache[x]
    return result
ball_cache=[ball(x) for x in range(1331)]

def families(I,X,pairs,flip):
    parents={p for p,_ in pairs}
    h=mask([pair[0 if flip>>k & 1 else 1] for k,pair in enumerate(pairs)])
    v=mask([pair[1 if flip>>k & 1 else 0] for k,pair in enumerate(pairs)])
    xs=mask(X)
    hv,vv=grow(h),grow(v)
    return [mask(set(I)-parents),xs & ~(hv|vv),xs & vv & ~hv,xs & hv & ~vv,mask(parents),h,v]

def typed(fam,letters):
    nbs=[grow(b) for b in fam]
    ret=[]
    for a,m in letters:
        bits=fam[a]
        for i,b in enumerate(nbs):
            bits &= b if m>>i & 1 else ~b
            if not bits: break
        ret.append(bits)
    assert all(sum(v.bit_count() for (label,_),v in zip(letters,ret) if label==a)==f.bit_count() for a,f in enumerate(fam))
    return ret

def translate(X,perm,signs,offset):
    return [pack(*(signs[i]*coords(x)[perm[i]]+offset[i] for i in range(3))) for x in X]

def tree(r6,r10):
    byname={n['name']:n for n in r6['nodes']}
    nodes=[];leaf=[]
    def visit(name):
        n=byname[name]
        kids=[visit(x) for x in n.get('children',[])]
        idx=len(nodes)
        if kids:
            t=r6['tables'][n['kind']]
            rows=[r10['terminal_words']] if t['kind']=='terminal' else t['rows']
        else:
            rows=[];leaf.append(idx)
        nodes.append((kids,rows))
        return idx
    visit(r6['root'])
    return nodes, leaf

def run(cube,r6,r10):
    letters=[(ALPHABET.index(x['family']),x['mask']) for x in r6['letters']]
    pairs=cube['pairs']
    f=families(cube['I'],cube['X'],pairs,0)
    w=[z.bit_count() for z in typed(f,letters)]
    nodes,leaf=tree(r6,r10)
    values=[None]*len(nodes)
    for j in leaf: values[j]=w
    ref=up(nodes,values)
    assert ref==int(r10['N'])
    grad=derivatives(nodes,values)
    best=0
    # First vary just the orientation and geometrically equivalent book assignments.
    for which in ['I','X']:
        for perm in itertools.permutations(range(3)):
            for signs in itertools.product((1,-1),repeat=3):
                for offset in [(0,0,0),(1,0,0),(0,1,0),(0,0,1)]:
                    X=translate(cube[which],perm,signs,offset)
                    for flip in range(8):
                        f=families(cube['I'],X,pairs,flip)
                        v=[z.bit_count() for z in typed(f,letters)]
                        diff=[b-a for a,b in zip(w,v)]
                        changes=[sum(x*y for x,y in zip(grad[j],diff)) for j in leaf]
                        gain=max(changes)
                        if gain>best:
                            best=gain
                            print(json.dumps(dict(ref=ref,M=ref+gain,which=which,perm=perm,signs=signs,offset=offset,flip=flip,occ=changes.index(gain),w=v)),flush=True)
    print('best_gain',best)

if __name__=='__main__':
    run(*(json.loads(Path(p).read_text()) for p in sys.argv[1:]))
