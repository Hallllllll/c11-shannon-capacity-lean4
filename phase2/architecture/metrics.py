"""Summarize complete GNU time -v logs. Raw measurements remain authoritative."""
import argparse
import csv
from decimal import Decimal
from pathlib import Path


def elapsed(s):
    n=Decimal(0)
    for term in s.split(':'):n=n*60+Decimal(term)
    return n


def measurement(p):
    data={}
    for row in p.read_text().splitlines():
        if ': ' not in row:continue
        k,v=row.strip().rsplit(': ',1)
        data[k]=v
    wall=next(v for k,v in data.items() if k.startswith('Elapsed (wall clock)'))
    return (elapsed(wall),Decimal(data['User time (seconds)']),Decimal(data['System time (seconds)']),
            int(data['Maximum resident set size (kbytes)']),int(data['Exit status']))


def main():
    p=argparse.ArgumentParser()
    p.add_argument('evidence',type=Path)
    a=p.parse_args();rows=[]
    for f in sorted(a.evidence.glob('*.time')):rows.append((f.stem,*measurement(f)))
    assert rows
    checks=[r for r in rows if r[0].startswith('check-')]
    if checks:
        expected={s.removeprefix('./').removesuffix('.lean').replace('/','.') for s in (a.evidence/'modules.txt').read_text().splitlines()}
        assert {r[0][6:] for r in checks}==expected
        rows.append(('all '+str(len(checks))+(' per-module durations summed' if (a.evidence/'kernel-group.time').exists() else ' sequential replays'),*(sum(r[i] for r in checks) for i in (1,2,3)),max(r[4] for r in checks),max(r[5] for r in checks)))
    with (a.evidence/'metrics.tsv').open('w',newline='') as f:
        out=csv.writer(f,delimiter='\t',lineterminator='\n')
        out.writerow(['Operation','Wall seconds','User seconds','System seconds','Peak RSS KiB','Exit'])
        out.writerows(rows)
    for r in rows:
        if r[0]=='build' or r[0].startswith('all '):print(*r,sep='\t')

if __name__=='__main__':main()
