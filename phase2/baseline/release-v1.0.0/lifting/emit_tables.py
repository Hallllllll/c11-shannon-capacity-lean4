"""Emit kernel-checkable typed prefix tables and their heterogeneous schedule from JSON."""
import hashlib
import json
from math import prod
from pathlib import Path
import sys

def trie(words):
    if not words[0]:
        if len(words)!=1: raise ValueError('duplicate codeword')
        return 'true'
    edges={}
    for head,*tail in words: edges.setdefault(head,[]).append(tail)
    return '['+', '.join(f'({a}, {trie(ws)})' for a,ws in sorted(edges.items()))+']'

def vector(entries):
    if len(entries)==1: return f'(fun _ => {entries[0]})'
    return f'(Fin.cases {entries[0]} {vector(entries[1:])})'

def emit(cert,dest):
    a=cert['sep']
    sizes={'v':[len(r) for r in cert['bases']['v']]}
    dims={'v':cert['base_dimension']}
    data=dest/'CodeTables';data.mkdir(exist_ok=True)
    prefix='namespace OddCycle.Certificate\n\nopen CheckedTable\n\nset_option maxRecDepth 30000\nset_option maxHeartbeats 0\n\n'
    declarations=[]; table_ids={}
    schedule=['def bv : Block 11 sep 3 weights := ⟨base, base_weights⟩\n']
    for node in cert['nodes']:
        name=node['name'];children=node['children'];arity=len(children)
        rows=cert['tables'][node['table']]
        key=hashlib.sha256(json.dumps(rows,sort_keys=True).encode()).hexdigest()
        if key not in table_ids:
            tid='t'+name[1:];table_ids[key]=tid
            if name!=cert['root']:
                code=',\n  '.join(f'({i}, {trie(r)})' for i,r in enumerate(rows) if r)
                declarations.append(f'def {tid} : List (A × Row A {arity}) := [\n  {code}\n]\n\ntheorem ok_{tid} : sparseOK sep {tid} = true := by decide\n')
            else:
                groups={}
                for word in rows[0]: groups.setdefault(word[0],[]).append(word[1:])
                parts=[]
                for head,ws in sorted(groups.items()):
                    part=f'{tid}prefix{head}'
                    declarations.append(f'private def {part} : Row A {arity-1} := {trie(ws)}\n')
                    parts.append(f'({head}, {part})')
                declarations.append(f'def {tid} : Row A {arity} := [\n  '+', '.join(parts)+f'\n]\n\ntheorem ok_{tid} : rowOK sep {tid} = true := by decide\n')
        tid=table_ids[key]
        weights=[sum(prod(sizes[c][entry] for c,entry in zip(children,w)) for w in row) for row in rows]
        sizes[name]=weights;dims[name]=sum(dims[c] for c in children)
        schedule.extend([f'private def e{name} : Fin {arity} → ℕ := {vector(list(map(str,(dims[c] for c in children))))}',
            f'private def W{name} : Fin {arity} → A → ℕ := {vector(["weights" if c=="v" else "w"+c for c in children])}',
            f'private def ch{name} : (i : Fin {arity}) → Block 11 sep (e{name} i) (W{name} i) :=\n  {vector(["b"+c for c in children])}'])
        if name!=cert['root']:
            schedule.extend([f'private def wt{name} : Array ℕ := #['+', '.join(map(str,weights))+']',
                f'private def w{name} (a : A) : ℕ := wt{name}[a.val]?.getD 0',
                f'private theorem count{name} : ∀ a, rowWeight (lookupRow {tid} a) W{name} = w{name} a := by decide',
                f'private def b{name} : Block 11 sep {dims[name]} w{name} :=\n  Block.join e{name} W{name} ch{name} {tid} ok_{tid} w{name} count{name}\n'])
        else:
            assert weights==[int(cert['M'])] and dims[name]==cert['dimension']
            schedule.extend([f'def M : ℕ := {weights[0]}',f'private theorem countFinal : rowWeight {tid} W{name} = M := by decide',
                f'theorem independence : M ≤ alpha 11 {dims[name]} :=\n  Block.finish e{name} W{name} ch{name} {tid} ok_{tid} M countFinal\n'])
    # Keep the terminal prefix definitions together; group the independent internal tables.
    internal=[d for d in declarations if d.startswith('def ') and 'List (A ×' in d]
    terminal=[d for d in declarations if d not in internal]
    groups=[internal[i:i+4] for i in range(0,len(internal),4)]+[terminal]
    imports=[]
    for idx,decls in enumerate(groups,1):
        mod=f'Part{idx}';imports.append('import CodeTables.'+mod)
        (data/(mod+'.lean')).write_text('import Data\nimport CheckedTable\n\n'+prefix+'\n'.join(decls)+'\nend OddCycle.Certificate\n')
    (dest/'Schedule.lean').write_text('import Composition\n'+'\n'.join(imports)+'\n\n'+prefix+'\n'.join(schedule)+'\nend OddCycle.Certificate\n')

if __name__=='__main__':
    emit(json.loads(Path(sys.argv[1]).read_text()),Path(sys.argv[2]))
