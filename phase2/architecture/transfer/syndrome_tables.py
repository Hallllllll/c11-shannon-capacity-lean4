"""Record the 169-to-one C13 syndrome fibres and reconstruct their exact six-coordinate IDs."""
import argparse,json
from pathlib import Path


def digits(x,k):
    z=[]
    for _ in range(k):x,z0=divmod(x,13);z.append(z0)
    assert x==0
    return z[::-1]


def pack(xs):
    r=0
    for x in xs:r=r*13+x
    return r


def syndrome(x):
    a,b,c,d,e,f=digits(x,6)
    return pack(((b-2*a)%13,(d+2*c)%13,e,(f-a)%13))


def expand(s):
    t,u,e,v=digits(s,4)
    return [pack((a,(t+2*a)%13,c,(u-2*c)%13,e,(v+a)%13)) for a in range(13) for c in range(13)]


def main():
    p=argparse.ArgumentParser();p.add_argument('mode',choices=['export','restore']);p.add_argument('input',type=Path);p.add_argument('output',type=Path)
    a=p.parse_args();c=json.loads(a.input.read_text())
    unpack=lambda row:sorted(x for s in row for x in expand(s))
    if a.mode=='export':
        b=c.pop('bases');c['base_syndromes']={k:[sorted({syndrome(x) for x in row}) for row in rows] for k,rows in b.items()}
        assert all(unpack(g)==sorted(row) for k,rows in b.items() for row,g in zip(rows,c['base_syndromes'][k]))
    else:
        c['bases']={k:list(map(unpack,rows)) for k,rows in c.pop('base_syndromes').items()}
    with a.output.open('x') as f:json.dump(c,f,separators=(',',':'))
if __name__=='__main__':main()
