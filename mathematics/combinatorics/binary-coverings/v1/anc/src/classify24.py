"""Finite permutation check for the equality case of the three-cube theorem.

Only the incidence structure on seven nonzero binary triples is used here.
All 7! permutations are tested. Nothing about the input designs is assumed.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product

N = tuple(range(1, 8))
LINES = {d: frozenset(a for a in N if bin(a & d).count('1') % 2 == 0)
         for d in N}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def linear(p):
    q = (0,) + p
    return all(q[a ^ b] == q[a] ^ q[b] for a, b in combinations(N, 2))


def defects(p):
    bad = []
    for d, line in LINES.items():
        image = {p[a - 1] for a in line}
        disjoint = [e for e, target in LINES.items() if not image & target]
        require(len(disjoint) == int(image not in LINES.values()), 'Disjoint line count')
        bad.extend((d, e) for e in disjoint)
    require(len({e for d, e in bad}) == len(bad), 'Not a partial bijection')
    return dict(bad)


def completions(partial):
    domain = [d for d in N if d not in partial]
    unused = [e for e in N if e not in partial.values()]
    for perm in permutations(unused):
        full = dict(partial)
        full.update(zip(domain, perm))
        yield tuple(full[i] for i in N)


def tau(a, b):
    return a ^ b if a != b else a


def main():
    distribution = Counter()
    compatible = defaultdict(list)
    gl = []
    for sigma in permutations(N):
        bad = defects(sigma)
        distribution[len(bad)] += 1
        require(linear(sigma) == (not bad), 'Linearity check')
        if not bad:
            gl.append(sigma)
            continue
        for pi in completions(bad):
            compatible[pi].append(sigma)
    require(distribution == {0: 168, 4: 1176, 6: 2352, 7: 1344}, 'Defect counts')
    print('Defects per permutation', sorted(distribution.items()))

    counts = Counter()
    comparisons = 0
    for pi in permutations(N):
        family = compatible[pi]
        counts[len(family)] += 1
        require((len(family) == 7) == linear(pi), 'Seven exceptional maps')
        if not linear(pi):
            for left, right in combinations(family, 2):
                comparisons += 1
                require(any(a == b for a, b in zip(left, right)), 'Disjoint nonlinear pair')
    require(counts == {1: 3696, 5: 1176, 7: 168}, 'Completion counts')
    require(set(compatible[N]) == {tuple(tau(a, b) for b in N) for a in N},
            'Identity case')
    print('Size of exceptional family', sorted(counts.items()))
    print(f'{comparisons:,} pairs for nonlinear completions all agree somewhere')

    # Cross-check the labelled count by constructing all the normal tables.
    tables = {bytes(tau(a, b) for a in p for b in q) for p, q in product(gl, repeat=2)}
    require(len(tables) == 168**2, 'Duplicate tables')
    print(f'{len(tables):,} distinct labelled normal tables from the construction')


if __name__ == '__main__':
    main()
