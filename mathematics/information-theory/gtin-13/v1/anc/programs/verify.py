"""Replay the numerical part of Single-deletion tags under periodic checksums.
Use Python 3.9+ without -O. No third-party packages. Default is a record
audit with fresh first-group and terminal checks. --full reruns all searches.
"""
import argparse
import csv
import gzip
from hashlib import sha256
import itertools
import json
from math import prod
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
import time

if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
    raise RuntimeError("Enable assertions in this process and all child processes.")
if sys.version_info < (3, 9):
    raise RuntimeError("Use Python 3.9 or later.")
BASE = Path(__file__).resolve().parent
OLD = Path("base/clean10")
DATA = OLD / "results"
RECORDS = Path("registros")
CPP = shlex.split(os.environ.get("CXX", "c++"))
FLAGS = ["-O3", "-std=c++17", "-Wall", "-Wextra", "-pedantic"]


def digest(b):
    return sha256(b).hexdigest()


def checked_files():
    files = {}
    manifest = (BASE / "SHA256SUMS").read_text(encoding="ascii")
    for line in manifest.splitlines():
        want, name = line.split("  ", 1)
        n = Path(name)
        assert not n.is_absolute() and ".." not in n.parts and n not in files
        assert (BASE / n).resolve() == BASE / n
        b = (BASE / n).read_bytes()
        assert digest(b) == want, name
        files[n] = b
    assert Path("verify.py") in files
    # Extra files in the original directory are never copied or run.
    print("Manifest OK for", len(files), "files. Manifest SHA256", digest(manifest.encode("ascii")))
    return files


def elementary(dims):
    """Primary cyclic orders, with the first 5-primary factor projecting."""
    out = []
    for z in dims:
        d = 2
        while d*d <= z:
            p = 1
            while z % d == 0:
                z //= d
                p *= d
            if p > 1:
                out.append(p)
            d += 1
        if z > 1:
            out.append(z)
    return tuple(sorted(out))


def compare_records(root):
    # Compare raw counts by group type, not by an assumed file ordering.
    groups = {}
    for line in (root / DATA / "difference_tables.txt").read_text().splitlines():
        t = line.split()
        if t[0] == "kernel":
            dims = list(map(int, t[3:t.index("symmetries")]))
            m = int(t[1])
            k = elementary(dims)
            assert prod(k) == 5*m and k not in groups
            groups[k] = {}
        if t[0].isdecimal():
            j, a, b = map(int, t)
            assert j not in groups[k]
            groups[k][j] = (a, b)
    assert len(groups) == 17
    assert [sum(prod(k) == 5*m for k in groups) for m in range(13,21)] == [1,1,2,5,1,2,1,4]
    assert all(set(v) == set(range(1,14)) for v in groups.values())
    got = [(sum(row[j][0] for row in groups.values()), sum(row[j][1] for row in groups.values()))
           for j in (1,11,12,13)]
    assert got == [(24005,1559701), (484,16176), (72,2368), (6,160)]
    seen = set()
    for line in (root / DATA / "difference_counts_check.txt").read_text().splitlines():
        t = line.split()
        k = elementary(list(map(int, t[3:t.index("counts")])))
        assert k not in seen and prod(k) == 5*int(t[1])
        seen.add(k)
        assert [groups[k][j][1] for j in range(1,12)] == list(map(int,t[t.index("counts")+1:]))
    assert seen == set(groups)
    seen75 = set()
    for line in (root / DATA / "differences_check.txt").read_text().splitlines():
        if line.startswith("cyclic"):
            k = (3,25)
        elif line.startswith("orders"):
            k = (3,5,5)
        else:
            j, _, raw = map(int,line.split())
            assert (k,j) not in seen75 and groups[k][j][1] == raw
            seen75.add((k,j))
    assert len(seen75) == 22
    print("Matched 187 size-filtered counts and 22 order-75 counts across group coordinates.")
    print("Representatives and raw multiplicities at levels 1, 11, 12, 13", got)


def run_suite(root, full):
    tmp = root / "ensayos"
    tmp.mkdir()
    env = dict(os.environ, TMPDIR=str(tmp), PYTHONDONTWRITEBYTECODE="1", LC_ALL="C")
    py = [sys.executable, "-B"]
    start = time.monotonic()

    def run(args, expected=None, quiet=False):
        display = ["python3" if s == sys.executable else str(s) for s in args]
        print("+", shlex.join(display), flush=True)
        p = subprocess.run(args, cwd=root, env=env, stdout=subprocess.PIPE, check=True)
        if expected is not None:
            assert p.stdout == expected, "Unexpected output for " + shlex.join(display)
            print("  Output matches", len(expected), "bytes", digest(p.stdout))
        if not quiet:
            print(p.stdout.decode("utf-8"), end="")
        return p.stdout

    def script(name, *args, **kw):
        return run(py + ["scripts/" + name + ".py", *args], **kw)

    def build(src, name):
        exe = "ensayos/" + name
        run(CPP + FLAGS + [str(src), "-o", exe])
        return exe

    print("Python", sys.version.split()[0])
    run(CPP + ["--version"])
    compare_records(root)
    script("example")
    script("witnesses")
    script("prior")
    script("logic_checks")
    pairs = build("scripts/run_pairs.cpp", "incidences")
    data = run([pairs], (root / RECORDS / "pairs.csv").read_bytes(), quiet=True)
    records = list(csv.DictReader(data.decode().splitlines()))
    assert len(records) == 48
    four = [r for r in records if (r["n"], r["scale"]) == ("13","1")]
    assert [(r["left"], r["right"]) for r in four] == list(itertools.product("01",repeat=2))
    expected = "".join(r["histogram_in_fifths"] + "\n" for r in four).encode()
    other = build("compare_pairs.cpp", "compare")
    run([other], expected, quiet=True)
    print("Separate incidence counters match all 80 bins for the four unscaled length-13 variants.")
    script("score_checks")
    script("audit_nocap")
    script("orbits")
    script("cache_checks")
    script("literal")
    script("literal_alternate")
    script("witness_ends", "--out", "registros/ends.jsonl.gz")
    blob = gzip.decompress((root / RECORDS / "ends.jsonl.gz").read_bytes())
    assert digest(blob) == "379cade8de1911b0b3e704d0f503773e92e0a42233616fae3ba3a00b9d426864"
    uses = [json.loads(row)[-1] for row in blob.splitlines()]
    assert len(uses) == 556 and sum(map(len,uses)) == 43000
    assert len({tuple(p) for row in uses for p in row}) == 480
    print("556 records, 43000 uses of 480 pairs. Uncompressed SHA256", digest(blob))
    script("pool", expected=(root / RECORDS / "fixed_pairs.csv").read_bytes(), quiet=True)
    assert b"trial tables 85069236" in script("verify_ends")
    script("restart")
    script("link_prefixes")
    terminal = build(OLD / "tests/check_difference_ends.cpp", "terminal")
    run([terminal, str(DATA / "difference_tables.txt")], (root / DATA / "difference_ends_check.txt").read_bytes())

    bounded = build(OLD / "src/difference_tables.cpp", "bounded")
    count = build(OLD / "tests/check_difference_counts.cpp", "count")
    cycle = build(OLD / "tests/check_differences.cpp", "cycle")
    b = (root / DATA / "difference_tables.txt").read_bytes()
    c = (root / DATA / "difference_counts_check.txt").read_bytes()
    if full:
        run([bounded,"--all"], b, quiet=True)
        run([count], c, quiet=True)
        run([cycle], (root / DATA / "differences_check.txt").read_bytes(), quiet=True)
    else:
        run([bounded,"13"], b.split(b"kernel 14 factors",1)[0], quiet=True)
        run([count,"13"], c.splitlines(keepends=True)[0], quiet=True)
    fresh = tmp / "fresh"
    assert not fresh.exists()
    selected = [] if full else ["--ids","1"]
    script("audit_nocap", "--run", "--directory", "ensayos/fresh", *selected)
    archive = root / RECORDS / "nocap"
    files = sorted(archive.glob("g*.txt")) if full else [archive / "g01_000.txt"]
    assert len(files) == (72 if full else 1)
    assert {f.name for f in fresh.glob("g*.txt")} == {f.name for f in files}
    for path in files + [archive / "source.sha256"]:
        assert (fresh / path.name).read_bytes() == path.read_bytes()
    print("Recomputed", len(files), "no-size search shards byte for byte.")
    print("PASS", "full fresh enumerations" if full else
          "all recorded types, fresh type 1 only in the prefix searches, fresh terminal checks")
    print("Elapsed seconds", round(time.monotonic()-start,2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="repeat all long enumerations serially")
    args = parser.parse_args()
    files = checked_files()
    with tempfile.TemporaryDirectory(prefix="tags-") as directory:
        root = Path(directory)
        for name, b in files.items():
            (root / name).parent.mkdir(exist_ok=True, parents=True)
            (root / name).write_bytes(b)
        run_suite(root, args.full)
        assert all((root / name).read_bytes() == b for name, b in files.items())
    print("All supplied inputs unchanged in the working copy.")


if __name__ == "__main__":
    main()
