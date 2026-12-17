"""Replay the numerical checks for Weighted tree partitions with one edge restored.

From the extracted root run python3 -E -B anc/verify.py --quick for aggregate
certificates, omit --quick for all data-free checks, or supply --input FILE
for the full academic instance as well. Use --witnesses FILE to check and
display just the reconstructed meter designs. See anc/index.json for the
source and limits. No network access, package manager or external solver is used.
"""
import argparse
import difflib
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
BASIC=['quick']
SYNTHETIC=['test_zones','contexts']
NETWORK=['benchmark','certify','baselines','independent','ties','crosscheck','joint','witnesses']

def integrity():
    count=0
    seen=set()
    for line in (HERE/'sha256.log').read_text(encoding='ascii').splitlines():
        digest,name=line.split('  ',1)
        p=ROOT/name
        if p.is_symlink() or p.resolve()!=p or ROOT not in p.parents or name in seen:
            raise SystemExit('Unsafe or duplicate path in checksums')
        if not p.is_file() or hashlib.sha256(p.read_bytes()).hexdigest()!=digest:
            raise SystemExit('Member verification failed: '+name)
        count+=1
        seen.add(name)
    if not {'main.tex','estilo.tex','anc/index.json','anc/verify.py'}<=seen:
        raise SystemExit('Incomplete source inventory')
    print('Member hashes matched:',count,'(excludes anc/sha256.log itself)',flush=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    args=parser.add_mutually_exclusive_group()
    args.add_argument('--quick',action='store_true',help='Only the printed aggregate certificates and small failures')
    args.add_argument('--input',type=Path,help='Exact Balerma.inp for the complete check')
    args.add_argument('--witnesses',type=Path,help='Exact Balerma.inp for the labeled design check alone')
    options=parser.parse_args()
    if not __debug__ or sys.version_info<(3,10):
        raise SystemExit('Use Python 3.10+ without optimization. Reference run: CPython 3.11.14.')
    integrity()
    names=BASIC.copy()
    env=dict(os.environ)
    env.pop('BALERMA_INP',None)
    if not options.quick:
        names+=SYNTHETIC
    source=options.input or options.witnesses
    if source:
        from benchmark import read
        try:
            read(source)
        except (ValueError,OSError) as exc:
            raise SystemExit('Input rejected: '+str(exc)) from exc
        env['BALERMA_INP']=str(source.resolve())
        names=['witnesses'] if options.witnesses else names+NETWORK
    with tempfile.TemporaryDirectory() as work:
        env['TMPDIR']=work
        for name in names:
            command=[sys.executable,'-E','-B',str(HERE/(name+'.py'))]
            if options.witnesses:
                command.append('--show')
            result=subprocess.run(command,
                                  cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
            if result.returncode or result.stderr:
                sys.stderr.buffer.write(result.stdout+result.stderr)
                raise SystemExit('Child failed or warned: '+name)
            ref=(HERE/'expected'/(name+'.log')).read_bytes()
            actual=result.stdout
            if options.witnesses:
                actual,marker,details=actual.partition(b'--- computed witnesses ---\n')
                if not marker or not details:
                    raise SystemExit('Missing witness listing')
            if actual!=ref:
                diff=difflib.unified_diff(ref.decode().splitlines(True),actual.decode().splitlines(True))
                sys.stderr.writelines(diff)
                raise SystemExit('Output mismatch: '+name)
            print('PASS',name,hashlib.sha256(ref).hexdigest()[:16],flush=True)
            if options.witnesses:
                print(details.decode(),end='')
    if options.witnesses:
        print('PASS labeled design check only. The academic input was used.')
    elif options.input:
        print('PASS all eleven checks. The academic input was used.')
    elif options.quick:
        print('PASS quick only. No raw network or full synthetic replay.')
    else:
        print('PASS aggregate and synthetic checks. External Balerma input not tested.')
if __name__=='__main__':main()
