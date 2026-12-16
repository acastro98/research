"""Reproduce the *earlier* C-149 in order to compare with the new eight-subset example.

This is a new implementation of the recipe by gabrielmartinezwp in Cairn Commons
C-149, https://cairn-commons.com/claims/C-149, 12 December 2026, CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/). The earlier normal indexing and
cyclic placement conventions are kept. This file is separate from src/eight.py.
"""
from collections import Counter
from itertools import product, combinations
from pathlib import Path
import sys

E = [1, 2, 4, 8, 3, 6, 12, 11, 5, 10, 7, 14, 15, 13, 9]


def half(i, bit):
    return {x for x in range(16) if bin(x & E[i % 15]).count('1') % 2 == bit}


def encode(groups):
    return tuple(sorted(16*g + x + 1 for g, local in enumerate(groups) for x in local))


def prior():
    whole = set(range(16))
    shifts = [(7, 1), (10, 5), (0, 0), (14, 6), (13, 4), (9, 8), (11, 9), (5, 10), (6, 2)]
    triples = [(i, i+j, i+k) for i in range(15) for j, k in shifts
               if not (i % 5 in (2, 3) and (j, k) in [(0, 0), (5, 10)])]
    for seed in [(2, 3, 5), (0, 3, 7)]:
        for i in range(3):
            for shift in (0, 5, 10):
                triples.append(tuple(a + shift for a in seed[i:] + seed[:i]))
    for triple in triples:
        for signs in product(range(2), repeat=3):
            yield encode([half(i, bit) for i, bit in zip(triple, signs)])
    for i in range(5):
        quarters = [half(i, a) & half(i+5, b) for a, b in product(range(2), repeat=2)]
        for p, r, group in product(quarters, quarters, range(3)):
            parts = [p, r]
            parts.insert(group, whole)
            yield encode(parts)
    for i in range(3):
        for step, exclude in [(1, [10]), (2, [1, 2, 3, 4, 8, 11, 12, 14])]:
            for a, bit in product(range(15), range(2)):
                if a in exclude:
                    continue
                groups = [(), (), ()]
                groups[i] = whole
                groups[(i+step) % 3] = half(a, bit)
                yield encode(groups)


def main():
    rows = sorted(prior())
    if sys.argv[1:] == ['--print']:
        for row in rows:
            print(*row)
        return
    ours = Path(__file__).resolve().parents[1] / 'blocks/48.24.8.txt'
    new = [tuple(map(int, row.split())) for row in ours.read_text().splitlines()]
    for tag, data in [('C-149', rows), ('This note', new)]:
        if len(set(data)) != 1494 or any(len(set(row)) != 24 for row in data):
            raise ValueError('Malformed covering')
        for k in (1, 2, 3):
            counts = Counter(s for block in data for s in combinations(block, k))
            print(tag, k, 'fixed labels, minimum', min(counts.values()), 'maximum', max(counts.values()))


if __name__ == '__main__':
    main()
