"""Reproduce the *lexicographic* result for the five-cube word model.

Standard Python 3.9+ and a C++17 compiler. All temporary data is deleted on exit.
The 618-block upper bound is independently checkable without running this search.
"""
from collections import Counter
from itertools import permutations, product
from pathlib import Path
import os
import subprocess
import tempfile

N = range(1, 8)
COLUMNS = range(4)
SOURCE = Path(__file__).resolve().parent


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def targets(n):
    # A type is (weight, permitted symbols). A non-planar four-set
    # dominates a planar one. A five-set in a 5+1+1 target can be
    # replaced by a non-planar four-set, extending a singleton to a pair.
    types = [(1, '01234567')]
    for d in N:
        types.append((2, '0' + ''.join(str(a) for a in N if bin(a & d).count('1') % 2 == 0)))
    types.extend((3, '0' + str(a)) for a in N)
    types.append((4, '0'))
    for profile in product(types, repeat=n):
        if sum(w for w, _ in profile) != 7:
            continue
        choices = tuple(s for _, s in profile)
        if not any(all(str(c) in s for s in choices) for c in N):
            yield choices


class Masks:
    """Bit t is one exactly when a word can cover target t."""
    def __init__(self, n):
        cases = list(targets(n))
        self.n = n
        self.full = (1 << len(cases)) - 1
        self.lookup = {(j, symbol): sum(1 << t for t, p in enumerate(cases) if symbol in p[j])
                       for j in range(n) for symbol in '01234567'}
        self.cache = {}

    def cover(self, words):
        union = 0
        for word in words:
            if word not in self.cache:
                mask = self.full
                for j, symbol in enumerate(word):
                    mask &= self.lookup[j, symbol]
                self.cache[word] = mask
            union |= self.cache[word]
        return union


def single_full():
    # Place a once-full column first. Label the other seven rows by c.
    for p in [(1, 2, 3), (1, 2, 4)]:
        rest = [c for c in N if c not in p]
        for allocation in product(range(3), repeat=4):
            full = dict(zip(p, range(3)))
            full.update(zip(rest, allocation))
            rows = ['0' + ''.join(map(str, p))]
            for c in N:
                rows.append(str(c) + ''.join('0' if full[c] == j else str(c ^ p[j])
                                             for j in range(3)))
            yield tuple(sorted(rows))


def pairings(missing, j):
    # Column j. The two rows full in i have entries summing to missing[i].
    def fill(i, unused, pairs):
        if i == 4:
            yield pairs
        elif i == j:
            yield from fill(i + 1, unused, pairs + [(0, 0)])
        else:
            for a in sorted(unused):
                b = a ^ missing[i]
                if a < b and b in unused:
                    yield from fill(i + 1, unused - {a, b}, pairs + [(a, b)])
    yield from fill(0, set(N) - {missing[j]}, [])


def double_full(masks):
    for missing in [(1, 1, 1, 1), (1, 1, 2, 2), (1, 2, 4, 7)]:
        for cols in product(*(pairings(missing, j) for j in COLUMNS)):
            # For each pair of rows, orient three nonzero pairs, up to a row swap.
            choices = []
            for i in COLUMNS:
                variants = []
                for a, b in product(range(2), repeat=2):
                    flip = [0, a, b]
                    flip.insert(i, 0)
                    pair = tuple(''.join(str(cols[j][i][flip[j] ^ bit]) for j in COLUMNS)
                                 for bit in (0, 1))
                    variants.append((masks.cover(pair), pair))
                choices.append(variants)
            for (p, s), (q, t), (r, u), (v, w) in product(*choices):
                if p | q | r | v == masks.full:
                    yield tuple(sorted(s + t + u + w))


def linear_group():
    # Images of the three basis vectors 1, 2, 4 determine the linear map.
    return sorted((0, a, b, a ^ b, c, a ^ c, b ^ c, a ^ b ^ c)
                  for a, b, c in permutations(N, 3) if a ^ b != c)


GL = linear_group()
TRANS = {g: str.maketrans('01234567', ''.join(map(str, g))) for g in GL}


def permute(face, order):
    return tuple(''.join(w[i] for i in order) for w in face)


def transform(face, g):
    return tuple(sorted(w.translate(TRANS[g]) for w in face))


def generate_faces():
    masks = Masks(4)
    reps = {w for w in single_full() if masks.cover(w) == masks.full}
    reps.update(double_full(masks))
    check(len(reps) == 242, 'Representative generation')
    all_faces = set()
    orbits = 0
    for face in sorted(reps):
        if face in all_faces:
            continue
        orbits += 1
        for p in permutations(COLUMNS):
            w = permute(face, p)
            all_faces.update(transform(w, g) for g in GL)
    check(len(all_faces) == 53760 and orbits == 28, 'Face orbit counts')
    check(all(masks.cover(w) == masks.full for w in all_faces), 'Invalid face')
    print(f'{masks.full.bit_length()} four-group targets after diagonals. '
          f'{len(all_faces)} faces in {orbits} orbits.', flush=True)
    return sorted(all_faces)


def inverse(p):
    return tuple(p.index(i) for i in range(len(p)))


def compose(a, b):
    # Permuting slots acts by reading them in a specified order, whereas
    # relabelling a normal acts directly on its value. Apply b first.
    p, g = a
    q, h = b
    return tuple(q[i] for i in p), tuple(g[i] for i in h)


def write_problem(out, faces):
    def line(*values):
        print(*values, file=out)

    m = Masks(3)
    residual = {f: tuple(m.full ^ m.cover(w[:j] + w[j+1:] for w in f)
                         for j in COLUMNS) for f in faces}
    distinct = sorted({x for row in residual.values() for x in row})
    ids = {x: i for i, x in enumerate(distinct)}
    group = list(product(permutations(range(3)), GL))
    order = {g: i for i, g in enumerate(group)}
    actions, representatives, locator = [], [], {}
    for f in faces:
        x = ids[residual[f][3]]
        if x in locator:
            continue
        pos = len(actions)
        representatives.append(x)
        row = []
        for j, (p, g) in enumerate(group):
            y = ids[residual[transform(permute(f, p + (3,)), g)][3]]
            locator[y] = (pos, j)
            row.append(y)
        actions.append(row)
    seeds, seen, first = [], set(), Counter()
    for i, f in enumerate(faces):
        if f not in seen:
            seeds.append(i)
            orbit = {transform(f, g) for g in GL}
            check(not seen & orbit, 'Overlapping first-face orbits')
            seen.update(orbit)
            first[len(orbit)] += 1
    check(seen==set(faces) and first=={168:310,84:18,42:4}, 'First-face orbits')
    print('First-face orbit size and frequency:',sorted(first.items()),flush=True)
    check(len(locator) == len(distinct) == 32802 and len(actions) == 47, 'Residual count')
    check(len(seeds) == 332 and len(group) == m.full.bit_length() == 1008, 'Group size')
    print(f'{len(distinct)} three-group masks in {len(actions)} orbits. '
          f'{len(seeds)} first-face choices.', flush=True)
    line(len(distinct), len(actions), len(group), len(faces), len(seeds), m.full.bit_length())
    line(*representatives)
    # First 21 missing-target masks for the candidate two-full words.
    # Then all residual masks. All masks use the same bit order.
    for j in range(3):
        for a in N:
            line(format(m.full ^ m.cover(['0' * j + str(a) + '0' * (2-j)]), '01008b'))
    for x in distinct:
        line(format(x, '01008b'))
    for i in range(len(distinct)):
        line(*locator[i])
    for row in actions:
        line(*row)
    for p, g in group:
        inv = (inverse(p), inverse(g))
        line(*(order[compose(inv, b)] for b in group))
    for f in faces:
        line(*(ids[x] for x in residual[f]))
    line(*seeds)


def main():
    with tempfile.TemporaryDirectory() as work:
        binary = Path(work) / 'costs'
        compiler = os.environ.get('CXX', 'c++')
        subprocess.run([compiler, '-O3', '-std=c++17', str(SOURCE / 'costs.cpp'), '-o', str(binary)],
                       check=True)
        data = Path(work) / 'problem.txt'
        with data.open('w') as stream:
            write_problem(stream, generate_faces())
        with data.open('r') as stream:
            subprocess.run([str(binary)], stdin=stream, check=True)


if __name__ == '__main__':
    main()
