"""Reproduce the covering experiments from a fresh extraction. No network calls.
Use python3 -B reproduce.py --quick for the Python-only smoke test.
"""
import argparse
import hashlib
from itertools import combinations
import re
from math import comb
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PY = [sys.executable, '-E', '-B']
CXX = os.environ.get('CXX', 'c++')
EXPECTED = frozenset("""
blocks/24.12.7.txt
blocks/40.20.7.txt
blocks/44.20.5.txt
blocks/45.21.5.txt
blocks/45.21.6.txt
blocks/46.22.6.txt
blocks/46.22.7.txt
blocks/47.23.7.txt
blocks/47.23.8.txt
blocks/48.24.8.txt
blocks/48.24.9.txt
inputs/40.words
prior/c149.py
prior/membership.py
reproduce.py
src/audit24.py
src/axis48.py
src/binary.py
src/check.cpp
src/classify24.py
src/complete40.cpp
src/controls.py
src/cost48.py
src/costs.cpp
src/eight.py
src/faces.cpp
src/graphs24.cpp
src/intersection.cpp
src/latin48.cpp
src/linear24.py
src/minima40.py
src/minima48.py
src/optimal40.py
src/optimal48.py
src/orbits24.py
src/pairs48.cpp
src/plain24.py
src/profiles24.py
src/quartets24.py
src/raw40.cpp
src/rebuild.py
src/regression40.py
src/review48.py
src/sections40.cpp
src/sections48.py
src/structure24.py
src/unpruned24.cpp
src/verify.py
src/weighted40.py
""".split())



def run(*args, **kwargs):
    return subprocess.run([str(x) for x in args], cwd=ROOT, check=True, **kwargs)


def integrity():
    manifest = ROOT / 'SHA256SUMS'
    if not manifest.is_file() or manifest.is_symlink():
        raise ValueError('Missing manifest or invalid file type')
    # The inventory is fixed independently of the manifest. Check names before
    # opening any file named by it, including in an inspection-only extraction.
    actual = set()
    for path in ROOT.rglob('*'):
        label = path.relative_to(ROOT).as_posix()
        if path.is_symlink():
            raise ValueError(f'Inventory contains a link at {label}')
        if path.is_dir() and label in {'blocks','inputs','prior','src'}:
            continue
        if not path.is_file():
            raise ValueError(f'Inventory has an unexpected path {label}')
        actual.add(label)
    if actual != EXPECTED | {'SHA256SUMS'}:
        raise ValueError('Calculation inventory differs from this release')
    raw = manifest.read_bytes()
    if not raw.endswith(b'\n'):
        raise ValueError('Missing or truncated manifest rows')
    seen = {}
    for line in raw[:-1].split(b'\n'):
        match = re.fullmatch(rb'([0-9a-f]{64})  ([a-zA-Z0-9_./-]+)',line)
        if match is None:
            raise ValueError('Malformed manifest row')
        digest, name = (part.decode('ascii') for part in match.groups())
        if name in seen or name not in EXPECTED:
            raise ValueError('Duplicate or unexpected manifest member')
        seen[name] = digest
    if seen.keys() != EXPECTED:
        raise ValueError('Incomplete manifest')
    for name,digest in seen.items():
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f'Checksum mismatch for {name}')
    print(f'{len(seen)} file checksums passed.', flush=True)
    lists = sorted((ROOT / 'blocks').glob('*.txt'))
    if len(lists)!=11 or sum(comb(int(p.stem.split('.')[0]),int(p.stem.split('.')[2]))
                            for p in lists)!=2524138618:
        raise ValueError('Principal list inventory')


def damaged_cases(work):
    # Only targets of the original first block can become newly uncovered.
    # This calculation is separate from all three general coverage algorithms.
    cases = [('24.12.7',None,224,(1,2,3,5,9,10,11)),
             ('24.12.7',(12,13),168,(1,2,3,5,9,10,12)),
             ('40.20.7',(23,18),768,(1,2,3,9,11,13,23))]
    for i,(name,swap,expected,first) in enumerate(cases):
        label = name+'.txt'
        blocks = [tuple(map(int,line.split())) for line in
                  (ROOT/'blocks'/label).read_text(encoding='ascii').splitlines()]
        original = blocks.pop(0)
        if swap:
            a,b = swap
            replacement = tuple(sorted(b if v==a else v for v in original))
            if len(set(replacement))!=len(original) or replacement in blocks:
                raise ValueError('Invalid substitution')
            blocks.insert(0,replacement)
        residual = set(combinations(original,7))
        for row in blocks:
            residual.difference_update(combinations(sorted(set(row)&set(original)),7))
        if (len(residual),min(residual))!=(expected,first):
            raise ValueError('Wrong missed targets in negative control')
        folder = work / ('case-'+str(i))
        folder.mkdir()
        bad = folder / label
        bad.write_bytes(''.join(' '.join(map(str,row))+'\n' for row in blocks).encode('ascii'))
        print('Damaged',name,'rows',len(blocks),'new misses',expected,'first',first,flush=True)
        yield bad


def negative(command, path):
    out = subprocess.run([str(x) for x in [*command, path]], cwd=ROOT,
                         text=True, capture_output=True)
    if out.returncode <= 0:
        raise ValueError(f'Negative control accepted by {command}')
    if not any(w in out.stderr for w in ['Incomplete covering', 'target is uncovered',
                                           'misses target']):
        raise ValueError('Negative control failed for an unexpected reason: ' + out.stderr)


def build(source, work):
    out = work / source
    run(CXX, '-std=c++17', '-O3', f'src/{source}.cpp', '-o', out)
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--quick', action='store_true', help='Python only, smaller examples')
    opts = parser.parse_args()
    integrity()
    from src.controls import syntax
    run(*PY, 'src/rebuild.py')
    run(*PY, 'src/plain24.py')
    run(*PY, 'src/verify.py', 'blocks/24.12.7.txt')
    run(*PY, 'src/classify24.py')
    run(*PY, 'src/axis48.py')
    run(*PY, 'src/quartets24.py')
    run(*PY, 'src/audit24.py')
    run(*PY, 'src/linear24.py')
    run(*PY, 'src/regression40.py')
    run(*PY, 'src/structure24.py')
    run(*PY, 'src/orbits24.py')
    run(*PY, 'src/profiles24.py')
    run(*PY, 'prior/c149.py')
    run(*PY, 'prior/membership.py')
    run(*PY, 'src/review48.py')
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        broken = list(damaged_cases(work))
        for bad in broken:
            negative([*PY, 'src/verify.py'], bad)
        syntax([*PY, ROOT / 'src/verify.py'], work)
        # A boundary instance is an additional control.
        with (work / '12.6.5.txt').open('w') as stream:
            run(*PY, 'src/binary.py', 2, stdout=stream)
        run(*PY, 'src/verify.py', work / '12.6.5.txt')
        if opts.quick:
            print('Quick checks passed. Full graph enumeration and large checks skipped.')
            return
        run(build('latin48', work))
        run(build('pairs48', work))
        graphs = build('graphs24', work)
        run(graphs)
        ledger = work / 'graphs.csv'
        with ledger.open('wb') as stream:
            run(graphs,'--ledger',stdout=stream)
        run(*PY,'src/audit24.py',ledger)
        run(build('unpruned24', work))
        review = work / 'review'
        review.mkdir()
        reversed_pair = work / 'one-change'
        reversed_pair.mkdir()
        for option, name in (('--parent','48.24.8'),('--link','47.23.7')):
            with (reversed_pair / (name+'.txt')).open('w') as stream:
                run(*PY, 'prior/membership.py', option, stdout=stream)
        with (review / '48.24.8.txt').open('w') as stream:
            run(*PY, 'src/review48.py', '--print', stdout=stream)
        with (work / '48.24.8.txt').open('w') as stream:
            run(*PY, 'prior/c149.py', '--print', stdout=stream)
        for name in ('check', 'intersection'):
            print('Coverage verifier',name,flush=True)
            binary = build(name, work)
            run(binary, *sorted((ROOT / 'blocks').glob('*.txt')))
            print('Separate reconstruction of the earlier C-149', flush=True)
            run(binary, work / '48.24.8.txt')
            print('C-149 with one reversed pair and the resulting link', flush=True)
            run(binary, *sorted(reversed_pair.glob('*.txt')))
            print('Covered counterexample to the old cap premise', flush=True)
            run(binary, review / '48.24.8.txt')
            print('Boundary case', flush=True)
            run(binary, work / '12.6.5.txt')
            for bad in broken:
                negative([binary],bad)
            syntax([binary], work)
        print('All three checkers rejected the deletion and both single substitutions.',
              flush=True)
        for name in ('optimal48', 'sections48', 'cost48', 'minima48'):
            run(*PY, 'src/'+name+'.py')
        run(*PY, 'src/optimal40.py')
        run(*PY, 'src/weighted40.py')
        run(build('complete40', work))
        run(*PY, 'src/minima40.py')
    print('All checks completed successfully.')


if __name__ == '__main__':
    main()
