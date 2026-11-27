"""Optimize each occurrence of a cube code in a fixed seven-family product tree."""
import json
from math import prod
from pathlib import Path
import sys
LETTERS='BNADOHV'

def tree(schedule):
    indexed={n['name']:n for n in schedule['nodes']}
    nodes=[]
    base=[]
    def visit(name):
        node=indexed[name]
        kids=[visit(child) for child in node.get('children',[])]
        j=len(nodes)
        if kids:
            t=schedule['tables'][node['kind']]
            rows=[t] if isinstance(t,list) else [t[k] for k in LETTERS]
            data=[[[LETTERS.index(c) for c in word] for word in row] for row in rows]
        else:
            data=[]
            base.append(j)
        nodes.append((kids,data))
        return j
    visit(schedule['root'])
    return nodes,base

def up(nodes,values):
    for i,(kids,rows) in enumerate(nodes):
        if kids:
            values[i]=[sum(prod(values[c][a] for c,a in zip(kids,w)) for w in row) for row in rows]
    return values[-1][0]

def derivatives(nodes,values):
    adj=[[0]*len(v) for v in values]
    adj[-1]=[1]
    for i in reversed(range(len(nodes))):
        kids,rows=nodes[i]
        for weight,row in zip(adj[i],rows):
            if weight:
                for word in row:
                    terms=[values[k][a] for k,a in zip(kids,word)]
                    for pos,(k,a) in enumerate(zip(kids,word)):
                        adj[k][a] += weight*prod(terms[:pos])*prod(terms[pos+1:])
    return adj

def optimize(schedule,bank):
    nodes,leaf=tree(schedule)
    values=[None]*len(nodes)
    for j in leaf: values[j]=[145,142,3,3,3,3,3]
    val=up(nodes,values)
    assert val==int(schedule['N'])
    log=[val]
    # Each step is exact: the total is linear in the weights of one occurrence.
    chosen={}
    while True:
        adj=derivatives(nodes,values)
        best=(0,None,None)
        for j in leaf:
            g=adj[j]
            dot=lambda v:sum(x*y for x,y in zip(v,g))
            k=max(range(len(bank)),key=lambda k:dot(bank[k]['w']))
            gain=dot(bank[k]['w'])-dot(values[j])
            if gain > best[0]: best=(gain,j,k)
        gain,j,k=best
        if gain==0: break
        values[j]=bank[k]['w']
        chosen[leaf.index(j)]=k
        new=up(nodes,values)
        assert new==val+gain
        log.append(new)
        val=new
        if len(log)>2000: break
    return dict(M=val,steps=len(log)-1,gains=[b-a for a,b in zip(log,log[1:])],chosen=chosen)
if __name__=='__main__':
    schedule,bank=(json.loads(Path(p).read_text()) for p in sys.argv[1:3])
    print(json.dumps(optimize(schedule,bank)))
