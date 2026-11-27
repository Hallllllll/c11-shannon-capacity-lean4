"""Apply accepted internal and terminal exchanges from measured search transcripts."""
from pathlib import Path
import argparse,json
from terminal_exchange import values

def apply(c,files):
    c['tables']={n['name']:[[w[:] for w in row] for row in c['tables'][n['table']]] for n in c['nodes']}
    for n in c['nodes']:n['table']=n['name']
    for file in files:
        for line in file.read_text().splitlines():
            e=json.loads(line)
            if 'remove' not in e or 'add' not in e:continue
            name=e.get('node',c['root'])
            rows=c['tables'][name]
            before=values(c)[c['root']][0]
            if name==c['root']:
                for w in e['remove']:rows[0].remove(w)
                rows[0].extend(e['add'])
            else:
                for a,w in e['remove']:rows[a].remove(w)
                for a,w in e['add']:rows[a].append(w)
            m=values(c)[c['root']][0]
            assert m==int(e['M']) and m>before,(name,m,e['M'],before)
    c['M']=str(values(c)[c['root']][0])
    return c

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('certificate',type=Path);p.add_argument('output',type=Path);p.add_argument('logs',nargs='+',type=Path)
    a=p.parse_args()
    c=apply(json.loads(a.certificate.read_text()),a.logs)
    with a.output.open('x') as f:json.dump(c,f,separators=(',',':'))
    print(c['M'])
