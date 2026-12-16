"""Independent, exhaustive verification of one or more v.k.t.txt files.

Requires Python 3.9+ only. It knows nothing about cubes, XOR or the search.
"""
from itertools import combinations
from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]


def verify(path, expected=None):
    v, k, t = map(int, path.stem.split('.'))
    if path.name != f'{v}.{k}.{t}.txt':
        raise ValueError(f'Bad filename {path.name}')
    if not 0 < t <= k <= v <= 64:
        raise ValueError(f'Invalid parameters for {path.name}')
    bitsets = [0] * (v + 1)
    blocks = set()
    for number, line in enumerate(path.read_text(encoding='ascii').splitlines(), 1):
        tokens = line.split()
        if any(not token.isascii() or not token.isdecimal() for token in tokens):
            raise ValueError(f'Bad label in {path.name}')
        block = tuple(sorted(map(int, tokens)))
        if (len(block) != k or len(set(block)) != k or
                min(block) < 1 or max(block) > v or block in blocks):
            raise ValueError(f'Invalid or repeated block on line {number} of {path.name}')
        bit = 1 << len(blocks)
        blocks.add(block)
        for x in block:
            bitsets[x] |= bit
    if expected is not None and len(blocks) != expected:
        raise ValueError(f'Expected {expected} blocks in {path.name}')
    # Bit j of the intersection is set exactly when block j contains the target.
    unique = [0] * len(blocks)
    tested = 0
    for target in combinations(range(1, v + 1), t):
        joint = bitsets[target[0]]
        for x in target[1:]:
            joint &= bitsets[x]
        if joint == 0:
            raise ValueError(f'{path.name} misses target {target}')
        if joint & (joint - 1) == 0:
            unique[joint.bit_length() - 1] += 1
        tested += 1
    if tested != comb(v, t):
        raise RuntimeError('Incorrect enumeration length')
    print(f'{path.stem}   {len(blocks)} blocks   {tested:,} targets   '
          f'0 missed   {sum(unique):,} covered once   '
          f'minimum private count {min(unique)}', flush=True)
    return tested


def main():
    files = [(Path(s), None) for s in sys.argv[1:]]
    if not files:
        files = [(ROOT / 'blocks/24.12.7.txt', 812), (ROOT / 'blocks/40.20.7.txt', 618)]
    print(f'{sum(verify(path, n) for path, n in files):,} targets verified')


if __name__ == '__main__':
    main()
