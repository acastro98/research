"""Verify the computational evidence for Single-deletion tags under periodic checksums.

Run from the root of the extracted source tree with Python 3.9+ (standard library).
The standard and full checks also need a C++17 compiler on a 64-bit Unix-like
system. Set CXX to select it. Use a writable executable temporary filesystem.

    python3 -E -B anc/verify.py --unpack calculations
    python3 -E -B anc/verify.py --example
    python3 -E -B anc/verify.py
    python3 -E -B anc/verify.py --full
    python3 -E -B anc/verify.py --full --checkpoint replay

The first command restores all G01-R2 files in a NEW directory for inspection,
including eight C++17 sources (visible in cpp_sources.py). It does not compile
or run them. The second runs the example. The standard check replays all
terminal choices and both incidence counters, checks records for every group
and repeats the prefix searches for type 1 only. The full check additionally
rebuilds the records of both prefix searches for every group. It can take hours.
Use a new checkpoint directory to retain full-search outputs. Repeat that
command with the same directory to resume. Use only your own checkpoints.

The hash on p. 17 identifies the reconstructed SHA256SUMS. Hashes check
identity, not the mathematics. See index.json for the data dictionary and
the reconstructed README.md and AUDIT.md for the mathematical dependencies.
No network access or TeX execution is needed by this script.
"""
from pathlib import Path, PurePosixPath
from hashlib import sha256
from collections import Counter
import argparse
import ast
import json
import os
import re
import shlex
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
MANIFEST = '60ac7d1a43ac19ba7e0bffbf8d2d4a2788dbfb017e13adadb435cfcbc70a8bac'
BASE = 'base/clean10/'
BATCH = 'registros/nocap/'
PYTHON = [sys.executable, '-E', '-B']


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(b):
    return sha256(b).hexdigest()


def unique(items):
    result = {}
    for key, value in items:
        require(key not in result, 'duplicate key: ' + key)
        result[key] = value
    return result


def read_json(b):
    return json.loads(b.decode('utf-8'), object_pairs_hook=unique)


def safe(name):
    parts = PurePosixPath(name).parts
    require(parts and name == '/'.join(parts) and
            all(re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_.-]*', p) for p in parts),
            'invalid relative path: ' + name)
    return name


def read_input(name):
    path = HERE / safe(name)
    require(path.is_file() and path.resolve() == path, 'missing or linked input: ' + name)
    return path.read_bytes()


def checked_inputs():
    idx = read_json(read_input('index.json'))
    original = idx['original_files']
    require(len(original) == 108, 'wrong G01-R2 input count')
    m = ''.join(f'{original[n]}  {safe(n)}\n' for n in sorted(original)).encode('ascii')
    require(digest(m) == MANIFEST == idx['original_manifest_sha256'], 'wrong G01-R2 manifest')
    ancillary = idx['ancillary_sha256']
    data = {}
    for name, h in ancillary.items():
        b = read_input(name)
        require(digest(b) == h, 'modified ancillary input: ' + name)
        data[name] = b
    layout = idx['original_to_anc']
    expected = {n for n in original if n.endswith(('.py', '.csv'))}
    require(expected == set(layout) and len(expected) == len(set(layout.values())) == 19,
            'incomplete script and CSV map')
    require(set(data) == set(layout.values()) |
            {'verify.py', 'cpp_sources.py', 'batches.json', 'tables.json'},
            'unexpected input map')
    return idx, m, data


def template_sources(b):
    # Read a literal mapping. Do not execute or import the template module.
    tree = ast.parse(b)
    require(len(tree.body) == 2 and ast.get_docstring(tree) is not None, 'template module')
    stmt = tree.body[1]
    require(isinstance(stmt, ast.Assign) and len(stmt.targets) == 1
            and isinstance(stmt.targets[0], ast.Name) and stmt.targets[0].id == 'SOURCES'
            and isinstance(stmt.value, ast.Dict) and len(stmt.value.keys) == 8,
            'expected a literal mapping of eight C++17 templates')
    templates = ast.literal_eval(stmt.value)
    require(len(templates) == 8 and all(n.endswith('.cpp') for n in templates),
            'native source count')
    return {safe(n): s.encode('ascii') for n, s in templates.items()}


def documents(sections):
    blocks = []
    for section in sections:
        blocks.append('#' * section['level'] + ' ' + section['heading'])
        for b in section['blocks']:
            if 'commands' in b:
                blocks.append('```sh\n' + '\n'.join(b['commands']) + '\n```')
            elif 'items' in b:
                blocks.append('\n'.join('- ' + item for item in b['items']))
            else:
                blocks.append(b['paragraph'])
    return ('\n\n'.join(blocks) + '\n').encode('utf-8')


def line(values):
    return ' '.join(map(str, values))


def rows(lines):
    return ('\n'.join(lines) + '\n').encode('ascii')


def batches(model):
    """Write the canonical no-size output from typed counts and surviving chains."""
    records = model['batches']
    require(len(records) == 72, 'expected 72 parts without size limits')
    files = {}
    domains = {}
    tally = Counter()
    for item in records:
        i, stride, offset = (item[k] for k in ('type', 'stride', 'offset'))
        require(1 <= i <= 17 and 0 <= offset < stride <= 72, 'invalid batch')
        signature = (stride, item['factors'], item['first_orbits'])
        require(domains.setdefault(i, signature) == signature, 'inconsistent type')
        name = BATCH + f'g{i:02d}_{offset:03d}.txt'
        require(name not in files, 'duplicate batch: ' + name)
        out = [f"type {i} factors {line(item['factors'])} first-orbits {item['first_orbits']} "
               f"stride {stride} start {offset}"]
        for stage, orbit, *values in item['chains']:
            j = {'prefix': 11, 'penultimate': 12, 'accepted': 13}[stage]
            require(len(values) == 4*j, 'invalid chain length')
            tally[j] += 1
            out.append(line([stage, orbit] + values))
        require([x[0] for x in item['counts']] == list(range(1, 14)), 'missing row count')
        out.extend(map(line, item['counts']))
        out.append(f"distinct normalized-at-zero solutions {item['solutions']}")
        files[name] = rows(out)
    require(len(domains) == 17 and sum(d[0] for d in domains.values()) == 72, 'missing type or part')
    require(tally == {11: 484, 12: 72, 13: 6}, 'wrong number of representatives')
    return files


def tables(model):
    """Serialize the independent original counters in their documented column order."""
    out = {}
    parts = []
    groups = model['bounded_groups']
    require(len(groups) == 17, 'bounded group coverage')
    for g in groups:
        parts.append(f"kernel {g['kernel']} factors {line(g['factors'])} symmetries {g['symmetries']}")
        parts.append('length normalized raw')
        parts.extend(map(line, g['counts'][:11]))
        parts.extend('prefix ' + line(v) for v in g['prefixes'])
        parts.extend(map(line, g['counts'][11:]))
        parts.extend('accepted ' + line(v) for v in g['accepted'])
        if 'verified' in g:
            parts.append(f"verified {g['verified']} complete tables")
    out['difference_tables'] = rows(parts)
    out['difference_counts_check'] = rows(
        [f"kernel {g['kernel']} primary {line(g['primary'])} counts {line(g['raw'])}"
         for g in model['independent_counts']])
    out['difference_ends_check'] = rows(
        [f"kernel {g['kernel']} table12 {line(g['row12'])} end {line(g['row13'])}"
         for g in model['terminal_counts']] + [f"All {model['full_total']} complete tables agree."])
    cycle = []
    for name in ('cyclic order 75', 'orders 5 and 15'):
        cycle.append(name)
        cycle.extend(map(line, model['order75'][name]))
    out['differences_check'] = rows(cycle)
    v = model['default_histogram']
    out['all_pairs'] = rows([f"n={v['n']} rule={v['rule']} pairs_with_trace={v['pairs_with_trace']} "
                             f"violations={v['violations']} difference_histogram=" +
                             ','.join(map(str, v['difference_histogram']))])
    out['end_adjustments'] = rows(
        [f"left={v['left']} right={v['right']} pairs_with_trace={v['pairs_with_trace']} "
         f"violations={v['violations']} counts {line(v['counts'])}" for v in model['switch_histograms']])
    return {BASE + 'results/' + k + '.txt': val for k, val in out.items()}


def restore():
    idx, inventory, data = checked_inputs()
    inputs = {n: data[path] for n, path in idx['original_to_anc'].items()}
    inputs.update(template_sources(data['cpp_sources.py']))
    inputs.update(tables(read_json(data['tables.json'])))
    inputs.update(batches(read_json(data['batches.json'])))
    inputs[BATCH + 'source.sha256'] = (idx['no_size_source_sha256'] + '\n').encode('ascii')
    require(idx['no_size_source_sha256'] == digest(inputs['scripts/nocap.cpp']), 'no-size source')
    for name in ('README.md', 'AUDIT.md'):
        inputs[name] = documents(idx['documentation'][name])
    require(set(inputs) == set(idx['original_files']), 'incomplete reconstructed file set')
    for n, b in inputs.items():
        require(digest(b) == idx['original_files'][n], 'G01-R2 byte mismatch: ' + n)
    inputs['SHA256SUMS'] = inventory
    print('PASS 109 G01-R2 files, including eight C++17 sources and all 72 no-size batches.')
    print('SHA-256 of restored SHA256SUMS', MANIFEST, flush=True)
    return inputs


def materialize(root, inputs):
    # Never merge restored programs with another source tree.
    root.mkdir(exist_ok=False)
    for n, b in inputs.items():
        dst = root / n
        dst.parent.mkdir(parents=True, exist_ok=True)
        with dst.open('xb') as f:
            f.write(b)
    require(all((root / n).read_bytes() == b for n, b in inputs.items()), 'write verification')


def checked_folder(path, allowed):
    require(path.is_dir() and not path.is_symlink(), 'invalid checkpoint directory')
    for p in path.iterdir():
        require(not p.is_symlink() and p.is_file() and p.name in allowed,
                'unexpected checkpoint entry: ' + p.name)


def prepare_checkpoint(folder):
    """Only reuse self-identified numerical records, never executable files."""
    import fcntl
    require(not folder.is_symlink(), 'refusing linked checkpoint directory')
    folder = folder.resolve()
    require(not folder.is_relative_to(HERE), 'checkpoint must be outside anc/')
    marker = folder / 'identity.json'
    identity = {'driver_sha256': digest(read_input('verify.py')), 'G01-R2': MANIFEST}
    if not folder.exists():
        folder.mkdir()
        with marker.open('x', encoding='ascii') as f:
            json.dump(identity, f, sort_keys=True)
    require(marker.is_file() and not marker.is_symlink() and
            read_json(marker.read_bytes()) == identity, 'unexpected checkpoint identity')
    lock = marker.open('rb')
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    require(all(p.name in ('identity.json', 'bounded', 'no_size') and not p.is_symlink()
                for p in folder.iterdir()), 'unexpected files in checkpoint')
    return lock


def run_full(root, cache, inputs):
    """Additional long computations after the ordinary checks, one process at a time."""
    compiler = shlex.split(os.environ.get('CXX', 'c++'))
    require(compiler, 'set CXX to a C++17 compiler')
    flags = ['-O3', '-std=c++17', '-Wall', '-Wextra', '-pedantic']
    jobs = [
        ('src/difference_tables.cpp', 'difference_tables.txt', ['--all']),
        ('tests/check_difference_counts.cpp', 'difference_counts_check.txt', []),
        ('tests/check_differences.cpp', 'differences_check.txt', []),
    ]
    limits = cache / 'bounded'
    limits.mkdir(exist_ok=True)
    checked_folder(limits, {n + tail for _, n, _ in jobs for tail in ('', '.partial')})
    print('Long checks. Stored results are compared byte for byte before reuse.', flush=True)
    reused = 0
    for j, (source, name, args) in enumerate(jobs):
        expected = inputs[BASE + 'results/' + name]
        target = limits / name
        started = time.monotonic()
        if target.exists():
            require(target.read_bytes() == expected, 'wrong saved values: ' + name)
            reused += 1
            print('REUSED', name, digest(expected), flush=True)
            continue
        exe = root / ('check' + str(j))
        print('START', BASE + source, *args, flush=True)
        subprocess.run(compiler + flags + [BASE + source, '-o', str(exe)], cwd=root, check=True)
        out = subprocess.run([str(exe), *args], cwd=root, check=True, stdout=subprocess.PIPE)
        require(out.stdout == expected, 'new output mismatch: ' + name)
        staging = limits / (name + '.partial')
        staging.write_bytes(out.stdout)
        staging.replace(target)
        print('SAVED', name, digest(out.stdout), 'seconds', round(time.monotonic()-started, 2), flush=True)

    # The original no-size driver itself atomically saves each completed batch.
    fresh = cache / 'no_size'
    stored = {n[len(BATCH):]: b for n, b in inputs.items() if n.startswith(BATCH)}
    require(len(stored) == 73 and 'source.sha256' in stored, 'missing reference batch')
    if fresh.exists():
        allowed = set(stored)
        for key in stored:
            if key.endswith('.txt'):
                allowed.update({key[:-4] + '.partial', key + '.failed'})
        checked_folder(fresh, allowed)
        for p in sorted(fresh.iterdir()):
            if p.name in stored:
                require(p.read_bytes() == stored[p.name], 'unexpected saved batch: ' + p.name)
                if p.name != 'source.sha256':
                    reused += 1
                    print('REUSED', p.name, digest(stored[p.name]), flush=True)
    run = PYTHON + ['scripts/audit_nocap.py', '--run', '--directory', str(fresh)]
    subprocess.run(run, cwd=root, check=True)
    require({p.name for p in fresh.glob('g*.txt')} == set(stored) - {'source.sha256'},
            'no-size batch coverage mismatch')
    for name, b in sorted(stored.items()):
        require((fresh / name).read_bytes() == b, 'new batch mismatch: ' + name)
    print('PASS 3 bounded outputs and 72 no-size batches. Fresh:', 75-reused, 'reused:', reused)
    print('PASS full G01-R2 comparison' + (' with checkpoints' if reused else ' from scratch'))


def run(args, inputs, root):
    root = root.resolve()
    materialize(root, inputs)
    if args.example:
        subprocess.run(PYTHON + ['scripts/example.py'], cwd=root, check=True)
    else:
        print('Stage 1. Standard G01-R2 check on a temporary copy.', flush=True)
        subprocess.run(PYTHON + ['verify.py'], cwd=root, check=True)
        if args.full:
            print('Stage 2. All long prefix runs and the order-75 control.', flush=True)
            cache = args.checkpoint or root.parent / 'output'
            with prepare_checkpoint(cache):
                run_full(root, cache.resolve(), inputs)
    require(all((root / n).read_bytes() == b for n, b in inputs.items()), 'modified reference input')


def main():
    if not __debug__ or sys.version_info < (3, 9):
        raise SystemExit('Python 3.9+ with assertions enabled is required.')
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--unpack', type=Path, metavar='NEW_DIR', help='restore and inspect without running')
    mode.add_argument('--example', action='store_true', help='run the Python example only')
    mode.add_argument('--full', action='store_true', help='also run all long calculations')
    parser.add_argument('--checkpoint', type=Path, metavar='DIR',
                        help='retain results in a new directory or resume a matching run with --full')
    args = parser.parse_args()
    if args.checkpoint and not args.full:
        parser.error('--checkpoint is for --full only')
    inputs = restore()
    if args.unpack:
        require(not args.unpack.resolve().is_relative_to(HERE), 'choose a new directory outside anc/')
        materialize(args.unpack, inputs)
        print('Restored G01-R2. Read README.md and AUDIT.md in', args.unpack)
        return
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix='g01-') as tmp:
        run(args, inputs, Path(tmp) / 'calculations')
    print('Verified inputs unchanged. Elapsed seconds', round(time.monotonic()-start, 2))


if __name__ == '__main__':
    main()
