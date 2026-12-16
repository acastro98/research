"""Reconstruct the principal coverings. Default mode is read-only."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys
from binary import family, link, dot
from eight import eight

ROOT = Path(__file__).resolve().parents[1]
FIXED = (1, 17, 33, 3)


def five_groups():
    choices = {'X': [()], '0': [tuple(range(8))]}
    for a in range(1, 8):
        choices[str(a)] = [tuple(x for x in range(8) if dot(a, x) == bit)
                           for bit in (0, 1)]
    words = (ROOT / 'inputs/40.words').read_text().split()
    if any(len(w) != 5 for w in words) or len(set(words)) != 84:
        raise ValueError('Expected 84 distinct words of length five')
    if Counter(w.count('X') for w in words) != {0: 7, 1: 40, 2: 37}:
        raise ValueError('Bad word counts')
    for word in words:
        if word.count('0') != word.count('X'):
            raise ValueError('Each empty group requires one full group')
        for parts in product(*(choices[c] for c in word)):
            yield tuple(8 * group + x + 1 for group, part in enumerate(parts) for x in part)


def designs():
    yield (24, 12, 7), family(3), 812
    yield (40, 20, 7), five_groups(), 618
    other = sorted(eight())
    for j, fixed, count in [(0, (), 1494), (1, (33,), 740), (2, (1, 17), 348),
                            (3, (1, 17, 33), 156)]:
        yield (48-j, 24-j, 8-j), link(other, fixed), count
    large = sorted(family(4))
    for j, count in enumerate([3660, 1830, 795, 330, 154]):
        yield (48-j, 24-j, 9-j), link(large, FIXED[:j]), count


def main():
    if sys.argv[1:] not in ([], ['--write']):
        raise SystemExit('Usage: python3 src/rebuild.py [--write]')
    for (v, k, t), source, expected in designs():
        path = ROOT / 'blocks' / f'{v}.{k}.{t}.txt'
        rows = sorted(source)
        if len(set(rows)) != expected or len(rows) != expected:
            raise ValueError('Unexpected block count')
        if any(len(row) != k or tuple(sorted(set(row))) != row or row[0] < 1 or row[-1] > v
               for row in rows):
            raise ValueError('Malformed generated block')
        text = ''.join(' '.join(map(str, row)) + '\n' for row in rows)
        if sys.argv[1:]:
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(text.encode('ascii'))
        if path.read_bytes() != text.encode('ascii'):
            raise ValueError(f'Block list mismatch for {path.name}')
        print(f'{path.name}   {len(rows):4d} blocks   identical to reconstruction')


if __name__ == '__main__':
    main()
