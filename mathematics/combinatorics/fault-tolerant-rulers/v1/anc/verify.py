"""Reproduce the exact-aperture computation, offline, after extracting the sources.

Python 3.11 or later with assertions. From the directory containing main.tex:

    python3 -E -B anc/verify.py --quick
    python3 -E -B anc/verify.py --show
    python3 -E -B anc/verify.py --full

Quick checks of the data and small enumerations need no compiler. Show prints
the translation without running it. Full also checks both local builds against
Python on the controls and recomputes every exclusion. The default compiler is
c++ (override CXX with the path to one executable), C++17 with unsigned 128-bit
integers, GCC/Clang bit builtins and the undefined-behaviour sanitizer. Build
and execution use a fresh temporary directory. Allow a long CPU run, potentially
hours. The optional --full --python uses the identical functions interpreted,
without compilation, and can be much slower. No extra Python packages.

The default full run is fresh. Optionally add --checkpoint ../my-run.jsonl
to save progress after each complete block to a NEW file. To continue after
interruption use --resume ../my-run.jsonl instead, with the same engine and
unchanged sources. Never resume from an untrusted file. The chain checks for
accidental changes and cannot authenticate past work. Use a copy with the last
incomplete line removed if interrupted mid-write. See anc/index.json for the
claim map, expected outputs, prerequisites, provenance and file digests.
"""
import argparse
from contextlib import nullcontext
from hashlib import sha256
import json
from pathlib import Path
import sys
import time

if not __debug__ or sys.version_info < (3,11):
    raise SystemExit('Use Python 3.11 or later with assertions.')
sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent


def integrity():
    raw = (ROOT / 'index.json').read_bytes()
    digest = sha256(raw).hexdigest()
    text = (ROOT.parent / 'main.tex').read_text(encoding='utf-8')
    assert digest[:32] + '\\\\\n' + digest[32:] in text, 'index hash in main.tex'
    hashes = json.loads(raw)['sha256']
    assert {p.name for p in ROOT.iterdir()} == set(hashes) | {'index.json'}, 'anc inventory'
    for name in sorted(hashes):
        path = ROOT / name
        assert path.is_file() and not path.is_symlink() and path.parent == ROOT
        assert sha256(path.read_bytes()).hexdigest() == hashes[name], name
    return digest


class Journal:
    """Optional sequence of checked results for interruption recovery."""
    def __init__(self, path, resume, digest, engine, call):
        self.path, self.resume, self.call = path, resume, call
        self.chain = digest + ':' + engine
        self.total = self.reused = 0

    def __enter__(self):
        if self.path:
            if ROOT in self.path.resolve().parents:
                raise ValueError('Keep the progress file outside anc/')
            self.file = self.path.open('r+b' if self.resume else 'x+b')
        self.clock = time.monotonic()
        return self

    def __exit__(self, typ, val, tb):
        if self.path:
            self.file.close()

    def __call__(self, name, args):
        self.total += 1
        key = [self.chain,self.total,name,list(args)]
        line = self.file.readline() if self.path and self.resume else b''
        if line:
            assert line.endswith(b'\n'), 'incomplete recovery record'
            body, checksum = line[:-1].rsplit(b'\t',1)
            assert sha256(body).hexdigest().encode('ascii') == checksum
            stored, pairs, masks = json.loads(body)
            assert key == stored, ('wrong recovery record',self.total)
            stats = dict(pairs)
            assert len(stats) == len(pairs)
            self.chain = checksum.decode('ascii')
            self.reused += 1
        else:
            self.resume = False
            stats, masks = self.call(name,args)
            if self.path:
                body = json.dumps([key,sorted(stats.items()),masks],separators=(',',':')).encode('ascii')
                self.chain = sha256(body).hexdigest()
                self.file.write(body+b'\t'+self.chain.encode('ascii')+b'\n')
                self.file.flush()
        if time.monotonic() - self.clock >= 45:
            print('Progress',self.total,'blocks including',self.reused,'reused, last',name,*args[:2],flush=True)
            self.clock = time.monotonic()
        return stats, masks

    def finish(self):
        if self.path:
            assert not self.file.read(1), 'unexpected recovery records'
        print('Blocks', self.total, 'reused',self.reused,'fresh',self.total-self.reused)


def main():
    parser = argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--quick', action='store_true', help='data checks and small enumerations (default)')
    group.add_argument('--show', action='store_true', help='print the local translation')
    group.add_argument('--full', action='store_true', help='also recompute all exclusions')
    parser.add_argument('--python', action='store_true', help='use the interpreter for the full run')
    files = parser.add_mutually_exclusive_group()
    files.add_argument('--checkpoint', type=Path, help='save recovery data to a new file')
    files.add_argument('--resume', type=Path, help='reuse saved prefix from this same local run')
    a = parser.parse_args()
    path = a.checkpoint or a.resume
    if not a.full and (path or a.python):
        parser.error('--python, --checkpoint and --resume are full-run options')
    digest = integrity()
    import accelerate, facts, inventory, ledger, replay, search, small
    if a.show:
        print(accelerate.translation(), end='')
        return
    print('SHA-256 anc/index.json', digest, flush=True)
    ledger.audit()
    ledger.trial()
    ledger.damage_tests()
    facts.tables()
    facts.sensitivity()
    facts.shorten()
    inventory.verify()
    facts.repairs()
    replay.schedule()
    native = a.full and not a.python
    method = 'translated' if native else 'interpreted'
    with (accelerate.Local() if native else nullcontext(search.direct)) as call:
        if native:
            with accelerate.Local(sanitize=True) as checked:
                small.test((call,checked))
        else:
            small.test()
        print('QUICK PASS. Saved data and small cases alone cannot prove exclusion.',flush=True)
        if a.full:
            print('Exhaustive replay,',method,flush=True)
            with Journal(path,bool(a.resume),digest,method,call) as job:
                replay.complete(job)
                job.finish()
            print('FULL PASS. All required searches and comparisons completed.',flush=True)


if __name__ == '__main__':
    main()
