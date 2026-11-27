"""Combine public literal inputs and the measured additions into one portable certificate."""
import json
from pathlib import Path
import sys
from typed_geometry import ALPHABET, families, typed, members

def load(path):
    return json.loads(Path(path).read_text())

def floor_scaled_root(m,d,scale):
    lo,hi=0,11*scale
    target=m*scale**d
    while hi-lo>1:
        t=(lo+hi)//2
        if t**d<=target: lo=t
        else: hi=t
    return lo

def export(public,changes):
    public=Path(public)
    r10dir=public/'shannon_checked_release/received/C11_Diagnostic_Sprint_R10_2026-09-09'
    old=load(public/'r6_checked_release/frozen/compiled/C11_TYPED_d213.json')
    root=load(r10dir/'certificates/NEW_TERMINAL.json')
    base=load(r10dir/'inputs/FROZEN_INPUTS.json')
    alphabet=[(ALPHABET.index(k['family']),k['mask']) for k in old['letters']]
    sep=[[bool(a==b and m!=n or not (m>>b & 1) or not (n>>a & 1)) for b,n in alphabet] for a,m in alphabet]
    geom=families(base['I'],base['X'],base['pairs'],0)
    atoms=[list(members(b)) for b in typed(geom,alphabet)]
    nodes=[]; tables={}
    entries=Path(changes).read_text().splitlines()
    patches={e['name']:e['rows'] for line in entries[:-1] if (e:=json.loads(line))}
    for node in old['nodes']:
        key=node['name']
        if node['kind']=='base':continue
        rows=[root['terminal_words']] if key==old['root'] else old['tables'][node['kind']]['rows']
        tables[key]=[row+extra for row,extra in zip(rows,patches[key],strict=True)]
        nodes.append(dict(name=key,table=key,children=node['children']))
    M=int(entries[-1].split()[1]); parent=int(root['N'])
    den=10**15
    Lnum=floor_scaled_root(M,213,den)
    assert parent*den**213<Lnum**213<=M*den**213
    return dict(n=11,base_dimension=3,sep=sep,bases={'v':atoms},tables=tables,nodes=nodes,root=old['root'],
                M=str(M),dimension=213,incumbent_M=str(parent),incumbent_dimension=213,Lnum=str(Lnum),Lden=str(den))
if __name__=='__main__':
    cert=export(sys.argv[1],sys.argv[2])
    Path(sys.argv[3]).write_text(json.dumps(cert,separators=(',',':'))+'\n')
    print(f"M={cert['M']} L={cert['Lnum']}/{cert['Lden']} dimension={cert['dimension']}")
