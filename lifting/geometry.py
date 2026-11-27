"""Enumerate seven-family realizations using translated signed permutations of cube codes."""
import itertools
import json
import sys
from pathlib import Path

N = 11
def coords(x):
    return x % N, x // N % N, x // (N*N)

def pack(x,y,z):
    return x % N + N * (y % N) + N*N * (z % N)

def ball(x):
    a,b,c = coords(x)
    return sum(1 << pack(a+i,b+j,c+k) for i,j,k in itertools.product((-1,0,1),repeat=3))

def cases(data):
    parents, alternatives = zip(*data['pairs'])
    ports = tuple(zip(parents,alternatives))
    cut = (1 << N**3)-1
    orientations = []
    for flip in range(1 << len(ports)):
        h = 0
        v = 0
        for i,(p,q) in enumerate(ports):
            if flip >> i & 1: p,q=q,p
            h |= ball(q)
            v |= ball(p)
        orientations.append((cut ^ (h|v),v & ~h,h & ~v))
    geometry = {}
    for label in ['I','X']:
        for perm in itertools.permutations(range(3)):
            for signs in itertools.product((1,-1),repeat=3):
                ts=[tuple(signs[i]*coords(x)[perm[i]] for i in range(3)) for x in data[label]]
                # Apply any translation by shifting a word-bitset along torus slices.
                slices=[[0]*N for _ in range(N)]
                for x,y,z in ts: slices[z%N][y%N] |= 1 << (x%N)
                for dx in range(N):
                    rows=[[((m<<dx)|(m>>(N-dx))) & ((1<<N)-1) for m in line] for line in slices]
                    for dy in range(N):
                        slabs=[sum(m<<(N*((y+dy)%N)) for y,m in enumerate(line)) for line in rows]
                        b=sum(slab << (N*N*z) for z,slab in enumerate(slabs))
                        for dz in range(N):
                            for flip,(neut,left,right) in enumerate(orientations):
                                profile=(145,(b&neut).bit_count(),(b&left).bit_count(),(b&right).bit_count(),3,3,3)
                                if profile not in geometry:
                                    geometry[profile]=(label,perm,signs,(dx,dy,dz),flip)
                            b=((b << (N*N)) | (b >> (N*N*(N-1)))) & cut
    return geometry

if __name__ == '__main__':
    src=json.loads(Path(sys.argv[1]).read_text())
    bank=cases(src)
    # With fixed B,O,H,V weights, coordinatewise dominated profiles can be discarded.
    best=[]
    for w in sorted(bank,reverse=True):
        if any(all(x<=y for x,y in zip(w,v)) for v in best):
            continue
        best.append(w)
    print(json.dumps([{'w': w,'transform':bank[w]} for w in best]))
