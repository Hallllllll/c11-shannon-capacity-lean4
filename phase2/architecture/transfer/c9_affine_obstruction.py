"""Exact blocker distribution for the affine cube and its tensor square."""
from collections import Counter
from itertools import product
import json
S={v for v in product(range(9),repeat=3) if (v[0]+2*v[1]+4*v[2])%9==0}
def count(v):
    return sum(tuple((v[i]+d[i])%9 for i in range(3)) in S for d in product((-1,0,1),repeat=3))
all_counts=Counter(count(v) for v in product(range(9),repeat=3))
assert len(S)==81 and all(count(v)==1 for v in S)
outside=all_counts.copy();outside[1]-=len(S)
outside=+outside
tensor=Counter()
for a,n in all_counts.items():
    for b,m in all_counts.items():tensor[a*b]+=n*m
tensor[1]-=len(S)**2;tensor=+tensor
assert sum(tensor.values())==9**6-81**2
print(json.dumps(dict(seed=len(S),outside_cube=outside,outside_square=tensor,min_square_blockers=min(tensor),square_size=len(S)**2),sort_keys=True))
