"""Offline proof replay. Run python3.11 -IBS anc/verify.py --full from the source root."""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
FINAL = 'PASS R=2.4361, boxes, roots, leaves, coupled rows 217 3323 4509 598223'


def require(value, message):
    if not value:
        raise SystemExit('FAIL ' + message)


def integrity():
    # Content checks detect accidental changes. Authenticity requires a trusted
    # copy or a separately obtained digest of the complete source archive.
    names = json.loads((HERE / 'manifest.json').read_text(encoding='utf-8'))['sha256']
    payload = {p.relative_to(ROOT).as_posix() for p in HERE.rglob('*') if p.is_file()}
    payload.discard('anc/manifest.json')
    payload = {p for p in payload if '__pycache__' not in PurePosixPath(p).parts}
    require(set(names) == payload | {'main.tex', 'estilo.tex'}, 'unexpected or missing files')
    for name, digest in names.items():
        path = ROOT / name
        require(not path.is_symlink() and path.resolve() == path and path.is_file(), name)
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest, 'SHA-256 ' + name)
    print('PASS SHA-256', len(names), 'files, excluding the manifest', flush=True)


def command(script, *args):
    print('Running', script, *args, flush=True)
    # Sibling modules in the extracted archive are required. Ignore user
    # Python environment variables and suppress site packages and bytecode.
    return [sys.executable, '-EBS', '-u', 'anc/' + script, *args]


def quick():
    for task in [('square.py', 'anc/data.json'), ('coupling.py',),
                 ('tests/column.py',), ('tests/challenge.py',), ('supported.py',)]:
        subprocess.run(command(*task), cwd=ROOT, check=True)
    print('PASS short checks. The main integer calculation requires --full.', flush=True)


def full():
    counts = json.loads((HERE / 'counts.json').read_text(encoding='utf-8'))['rows']
    require(len(counts) == 217, 'expected rectangle count')
    with subprocess.Popen(command('check.py', 'anc/data.json'), cwd=ROOT,
                          stdout=subprocess.PIPE, text=True, encoding='utf-8') as proof:
        seen = 0
        last = ''
        for line in proof.stdout:
            print(line, end='', flush=True)
            last = line.rstrip()
            if last.startswith('box '):
                row = re.fullmatch(r'box (\d+) \[.*\] \[.*\] roots, leaves, coupled rows (\d+) (\d+) (\d+)', last)
                require(row and seen < len(counts) and
                        list(map(int, row.groups())) == counts[seen][:4], 'rectangle ' + str(seen + 1))
                seen += 1
        require(proof.wait() == 0 and seen == len(counts) and last == FINAL, 'incomplete replay')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full', action='store_true', help='also run every lower-bound comparison')
    args = parser.parse_args()
    integrity()
    quick()
    if args.full:
        full()


if __name__ == '__main__':
    main()
