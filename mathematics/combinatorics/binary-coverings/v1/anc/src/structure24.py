"""Sanity checks for the arbitrary-slice classification on eight-point groups.

Enumerate every Steiner quadruple system directly as an exact cover of triples.
Independently enumerate the binary affine systems and compare both outputs.
Also exhaustively test an example with six different C orientations.
"""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import tempfile
from verify import verify

V = tuple(range(8))
T = tuple(combinations(V, 3))
Q = tuple(combinations(V, 4))
ROOT = Path(__file__).resolve().parents[1]


def need(value, message):
    if not value:
        raise RuntimeError(message)


def all_systems():
    # Always take the first missing triple. Its four-set is unique in an SQS.
    options = {t: [] for t in T}
    for q in Q:
        triples = frozenset(combinations(q, 3))
        for t in triples:
            options[t].append((q, triples))

    def visit(missing, blocks):
        if not missing:
            yield frozenset(blocks)
        else:
            for q, triples in options[min(missing)]:
                if triples <= missing:
                    yield from visit(missing-triples, blocks+[q])
    return set(visit(frozenset(T), []))


def affine_classes():
    # The binary four-sets summing to zero are the fourteen affine planes.
    planes = [(a,b,c,d) for a,b,c,d in Q if a ^ b ^ c ^ d == 0]
    # Translation permits the first point to be fixed.
    result = {}
    for rest in permutations(range(1,8)):
        p = (0,) + rest
        system = frozenset(tuple(sorted(p[y] for y in q)) for q in planes)
        if system in result:
            continue
        matchings = frozenset(frozenset(tuple(sorted((p[i], p[i ^ d])))
                                        for i in V if i < (i ^ d)) for d in range(1,8))
        result[system] = matchings
    return result


def main():
    systems = all_systems()
    models = affine_classes()
    need(set(models) == systems and len(systems) == 30, 'Systems disagree')
    for x, y in combinations(systems, 2):
        need(len(x & y) <= 6, 'Distinct bases have over three common partitions')
        need(len(models[x] & models[y]) <= 1, 'Two common matchings')
    print('30 systems from direct exact cover and 30 from the binary model. '
          'All 435 pairs passed the intersection tests.')
    fixed = []
    counts = Counter()
    for line in (ROOT / 'blocks/24.12.7.txt').read_text().splitlines():
        block = tuple(map(int, line.split()))
        profile = tuple(sorted(sum((x-1)//8 == i for x in block) for i in range(3)))
        counts[profile] += 1
        if profile[0] != 0:
            fixed.append(block)
    need(counts == {(4,4,4):392, (2,2,8):336, (0,4,8):84}, 'Profile counts')
    # Keep all A and B rows. Install six different quadruple systems in C.
    example = list(fixed)
    for (i,j), system in zip(permutations(range(3),2), sorted(tuple(sorted(s)) for s in systems)):
        whole = tuple(8*i+1+x for x in V)
        for q in system:
            example.append(tuple(sorted(whole + tuple(8*j+1+x for x in q))))
    with tempfile.TemporaryDirectory() as work:
        path = Path(work)/'24.12.7.txt'
        path.write_text(''.join(' '.join(map(str, b))+'\n' for b in sorted(example)))
        print('Same 728-block core, six individually chosen C systems')
        verify(path, 812)


if __name__ == '__main__':
    main()
