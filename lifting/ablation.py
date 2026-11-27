import itertools
import json
import sys
from math import prod
from pathlib import Path

cert, original, old_terminal = (json.loads(Path(f).read_bytes()) for f in sys.argv[1:])
print('n10\tn30\tterminal\tdimension\tM\tgain_over_R10\tpositive_terminal_rectangles')
for flags in itertools.product([False, True],repeat=3):
    enabled = dict(zip(['n10','n30','n31'], flags))
    weights = {'v':list(map(len,cert['bases']['v']))}
    for node in original['nodes']:
        name = node['name']
        if node['kind']=='base':
            continue
        if enabled.get(name,False):
            rows = cert['tables'][name]
        elif name==original['root']:
            rows = [old_terminal['terminal_words']]
        else:
            rows = original['tables'][node['kind']]['rows']
        children = [weights[k] for k in node['children']]
        summands = [[prod(w[a] for w,a in zip(children,word,strict=True)) for word in row] for row in rows]
        weights[name] = list(map(sum,summands))
    size = weights[original['root']][0]
    if all(flags): assert size==int(cert['M'])
    if not any(flags): assert size==int(cert['incumbent_M'])
    print(*(int(f) for f in flags),cert['dimension'],size,size-int(cert['incumbent_M']),sum(x>0 for x in summands[0]),sep='\t')
