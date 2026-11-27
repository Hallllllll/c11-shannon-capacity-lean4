"""Rebuild the winning certificates from their measured exchange tables and pinned inputs."""
from pathlib import Path
import argparse, hashlib, subprocess, sys, tempfile

ROOT = Path(__file__).resolve().parent


def execute(script, *args):
    subprocess.run([sys.executable, '-B', str(ROOT / script), *map(str,args)], check=True)


def match(left,right):
    if left.read_bytes() != right.read_bytes():
        raise ValueError(f'regeneration differs: {right.name}')
    print(f'{right.name}: {hashlib.sha256(left.read_bytes()).hexdigest()}',flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean-sources', action='store_true', help='also regenerate and compare every Lean module')
    parser.add_argument('--c13', action='store_true', help='also reconstruct and verify the larger physical C13 certificate')
    args=parser.parse_args()
    baseline=ROOT/'baseline/release-v1.0.0'
    incumbent=baseline/'certificates/c11.json'
    with tempfile.TemporaryDirectory() as temporary:
        tmp=Path(temporary)
        for stage in ('stage1','stage2'):
            branch=ROOT/stage
            draft=tmp/(stage+'-draft.json')
            final=tmp/(stage+'.json')
            logdir=ROOT/'measurements'/stage
            if stage=='stage1':
                execute('architecture/replay_edits.py',incumbent,draft,*(logdir/(n+'.jsonl') for n in ('mwis','mwis-terminal','mwis-polish','terminal-polish')))
                ref=ROOT/'verification/baseline-v1.0.0.json'
                kwargs=[]
            else:
                execute('architecture/context_refine.py',incumbent,'--replay',logdir/'stage2-context.jsonl','--output',draft)
                ref=branch/'incumbent.json'
                kwargs=['--baseline',ref,'--baseline-sha256',(branch/'incumbent.sha256').read_text().strip()]
            execute('verification/finalize_candidate.py', draft,final,*kwargs)
            match(final,branch/'candidate.json')
            execute('verification/verify.py',final,*kwargs)
            execute('verification/audit_verify.py',final,*kwargs)
            if args.lean_sources:
                project=tmp/(stage+'-project')
                proofopts=['--supplied-baseline'] if stage=='stage2' else []
                execute('formal/generate.py','--certificate',final,'--baseline',ref,'--predecessor',baseline,'--out',project,*proofopts)
                files=lambda d:{p.relative_to(d) for p in d.rglob('*.lean') if '.lake' not in p.parts}
                assert files(project)==files(branch/'project')
                for p in files(project):
                    if (project/p).read_bytes()!=(branch/'project'/p).read_bytes():raise ValueError(f'different module: {p}')
                print('identical Lean modules',len(files(project)),flush=True)
            incumbent=final

        if args.c13:
            branch = ROOT / 'stage3/c13'
            logs = ROOT / 'measurements/stage3/c13'
            original = tmp / 'c13-original.json'
            draft = tmp / 'c13-draft.json'
            final = tmp / 'c13.json'
            reference = branch / 'incumbent.json'
            pin = (branch / 'incumbent.sha256').read_text().strip()
            options = ['--baseline', reference, '--baseline-sha256', pin]
            execute('architecture/transfer/syndrome_tables.py', 'restore', logs / 'c13-tables.json', original)
            execute('architecture/replay_edits.py', original, draft, logs / 'c13-mwis.jsonl', logs / 'c13-terminal.jsonl')
            execute('verification/finalize_candidate.py', draft, final, *options)
            match(final, branch / 'candidate.json')
            execute('verification/verify.py', final, *options)
            execute('verification/audit_verify.py', final, *options)
            if args.lean_sources:
                project = tmp / 'c13-project'
                execute('formal/c13_emit/generate.py', '--certificate', final, '--predecessor', baseline, '--out', project)
                sources = sorted(path.relative_to(project) for path in project.rglob('*.lean'))
                expected = sorted(path.relative_to(branch / 'project') for path in (branch / 'project').rglob('*.lean') if '.lake' not in path.parts)
                if sources != expected:
                    raise ValueError('C13 Lean module inventory differs')
                for source in sources:
                    if (project / source).read_bytes() != (branch / 'project' / source).read_bytes():
                        raise ValueError(f'different C13 module: {source}')
                print('identical C13 Lean modules', len(sources), flush=True)

if __name__=='__main__':
    main()
