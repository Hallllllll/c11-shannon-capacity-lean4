"""Audit sparse changes to S × S without enumerating the full product."""
from pathlib import Path
from itertools import product
from math import prod
import json,sys
from terminal_exchange import values

def audit(c,report):
    n=c['nodes'][-1]; S=c['tables'][n['table']][0]; m=len(S);v=values(c)
    sep=c['sep']; arity=len(n['children']); assert arity==4
    weight=lambda t:prod(v[k][a] for k,a in zip(n['children'],t,strict=True))
    apart=lambda x,y:any(sep[a][b] for a,b in zip(x,y,strict=True))
    rec=report['result'];remove=rec['removed_seed_pairs'];added=rec['added_words']
    assert all(0<=i<m*m for i in remove) and len(set(remove))==len(remove)
    blockers=lambda t:[i for i,u in enumerate(S) if not apart(t,u)]
    for k,w in enumerate(added):
        left,right=w[:arity],w[arity:]
        assert all(apart(w,u) for u in added[:k]) and weight(left)*weight(right)>0
        hits={i*m+j for i,j in product(blockers(left),blockers(right))}
        if hits-set(remove):
            print('REJECT',w,'unremoved Cartesian blockers',sorted(hits-set(remove)));return 1
    count=int(c['M'])**2-sum(weight(S[i//m])*weight(S[i%m]) for i in remove)+sum(weight(w[:arity])*weight(w[arity:]) for w in added)
    assert count==int(rec['final_count'])
    print('PASS',len(added),'additions',len(remove),'removals; exact count',count)
    return 0
if __name__=='__main__':sys.exit(audit(*(json.loads(Path(p).read_text()) for p in sys.argv[1:3])))
