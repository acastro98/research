"""Reproduce the covering-design computations with Python 3.9+.

From the source root:
    python3 -E -B anc/verify.py --quick
    python3 -E -B anc/verify.py
    python3 -E -B anc/verify.py --unpack calculations

The first command uses only Python. The second runs the full checks and
compiles the native C++17 programs with c++ or the compiler named in CXX.
The third materializes the readable sources and input lists for inspection
without executing any of the calculation programs. No command needs a network.
"""
import argparse
import ast
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ANCILLARY = frozenset("""
comparison.csv
cpp_sources.py
graphs24.csv
inputs.json
prior/c149.py
prior/membership.py
reproduce.py
src/audit24.py
src/axis48.py
src/binary.py
src/classify24.py
src/controls.py
src/cost48.py
src/eight.py
src/linear24.py
src/minima40.py
src/minima48.py
src/optimal40.py
src/optimal48.py
src/orbits24.py
src/plain24.py
src/profiles24.py
src/quartets24.py
src/rebuild.py
src/regression40.py
src/review48.py
src/sections48.py
src/structure24.py
src/verify.py
src/weighted40.py
verification.log
verify.py
""".split())
CALCULATIONS = frozenset("""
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


def checked(path, expected):
    if sha256(path.read_bytes()).hexdigest() != expected:
        raise ValueError(f'Checksum mismatch for {path.name}')


def relative(name):
    """Only allow the short relative names used by this archive."""
    valid = r'(?:(?:src|prior|blocks|inputs)/)?[A-Za-z0-9][A-Za-z0-9_.-]*'
    if not re.fullmatch(valid, name):
        raise ValueError(f'Unexpected name {name!r}')
    return name


def from_inputs(data, kernels, name):
    """Produce the exact bytes expected by each verifier."""
    if name.startswith('blocks/'):
        key = name.split('/')[1][:-4]
        rows = data['blocks'][key]
    elif name == 'inputs/40.words':
        rows = data['words']
    elif name.endswith('.cpp'):
        return kernels[name].encode('utf-8')
    elif name.endswith('.py'):
        return (HERE / name).read_bytes()
    else:
        raise ValueError(f'Unexpected file {name!r}')
    return ''.join(' '.join(map(str, row)) + '\n' for row in rows).encode('ascii')


def unique(pairs):
    out = {}
    for key, value in pairs:
        if key in out:
            raise ValueError(f'Duplicate key {key}')
        out[key] = value
    return out


def read_json(name):
    return json.loads((HERE / name).read_bytes(), object_pairs_hook=unique)


def check_source_tree():
    actual = set()
    for path in HERE.rglob('*'):
        label = path.relative_to(HERE).as_posix()
        if path.is_symlink():
            raise ValueError('Link in ancillary inventory')
        if path.is_dir() and label in {'prior','src'}:
            continue
        if not path.is_file():
            raise ValueError('Non-regular ancillary member')
        actual.add(label)
    if actual != ANCILLARY | {'index.json'}:
        raise ValueError('Ancillary inventory differs from this release')
    meta = read_json('index.json')
    if set(meta['ancillary_sha256']) != ANCILLARY:
        raise ValueError('Incomplete ancillary manifest')
    if set(meta['calculation_sha256']) != CALCULATIONS:
        raise ValueError('Incomplete calculation manifest')
    for name, value in meta['ancillary_sha256'].items():
        checked(HERE / relative(name), value)
    return meta['calculation_sha256']


def cpp_text():
    # Read a literal dictionary. Inspection mode does not import the kernels.
    tree = ast.parse((HERE / 'cpp_sources.py').read_bytes())
    node = tree.body[-1]
    if len(tree.body)!=2 or not isinstance(node,ast.Assign) or not isinstance(node.value,ast.Dict):
        raise ValueError('Expected C++ source dictionary')
    return unique((ast.literal_eval(k),ast.literal_eval(v))
                  for k,v in zip(node.value.keys,node.value.values))


def prepare(root):
    wanted = check_source_tree()
    kernels = cpp_text()
    data = read_json('inputs.json')
    block_keys = {'blocks/'+key+'.txt' for key in data['blocks']}
    if (set(data) != {'words','blocks'} or sum(map(len,data['words']))!=84 or
            block_keys != {p for p in wanted if p.startswith('blocks/')} or
            set(kernels) != {p for p in wanted if p.endswith('.cpp')}):
        raise ValueError('Unexpected input inventory')
    manifest = []
    for name, value in sorted(wanted.items()):
        path = root / relative(name)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(from_inputs(data, kernels, name))
        checked(path, value)
        manifest.append(f'{value}  {name}\n')
    (root / 'SHA256SUMS').write_bytes(''.join(manifest).encode('ascii'))


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--quick', action='store_true', help='Python-only checks on smaller cases')
    group.add_argument('--unpack', type=Path, metavar='NEW_DIR',
                       help='write the exact reference files to a new directory and stop')
    args = parser.parse_args()
    if args.unpack is not None:
        root = args.unpack.resolve()
        root.mkdir(exist_ok=False)
        prepare(root)
        print('Calculation files checked and written to', root)
        return
    with tempfile.TemporaryDirectory(prefix='coverings-') as name:
        root = Path(name)
        prepare(root)
        cmd = [sys.executable, '-E', '-B', 'reproduce.py']
        if args.quick:
            cmd.append('--quick')
        subprocess.run(cmd, check=True, cwd=root)


if __name__ == '__main__':
    main()
