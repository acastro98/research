"""The remaining permutation facts for arbitrary slices in the 24-point theorem.
Run with standard Python 3.9+. Every test concerns seven-letter permutations.
"""
from itertools import combinations, permutations
from collections import Counter, defaultdict
from classify24 import N, linear, defects, completions, require, LINES

GL = [p for p in permutations(N) if linear(p)]


def compose(p, q):
    return tuple(p[i-1] for i in q)


def inverse(p):
    return tuple(p.index(i)+1 for i in N)


def equal_locations(p, q):
    return tuple(i for i in range(7) if p[i] == q[i])


def xor(a, b, c):
    return tuple(x ^ y ^ z for x, y, z in zip(a, b, c))


def quartets(first, allowed):
    # Choose the next two in increasing order and force the fourth by XOR.
    # A nonconstant quartet with common coincidence sets has no repeated map.
    inv = {p: inverse(p) for p in allowed}
    for b, c in combinations(sorted(allowed-{first}), 2):
        same = equal_locations(first, b)
        if same != equal_locations(first, c) or same != equal_locations(b, c):
            continue
        d = xor(first, b, c)
        if d not in allowed or d <= c:
            continue
        if not all(equal_locations(d, e) == same for e in (first, b, c)):
            continue
        if xor(inv[first], inv[b], inv[c]) == inv[d]:
            yield len(same)


def main():
    all_maps = set(permutations(N))
    nonlinear = defaultdict(set)
    cuts = [set(N)-set(line) for line in LINES.values()]
    for p in all_maps:
        bad = defects(p)
        if bad:
            require(any(c <= bad.keys() for c in cuts), 'Defect directions lack a cut')
            for pi in completions(bad):
                nonlinear[pi].add(p)
    print('Every nonlinear map has a full four-direction cut among its defects.')
    counts = Counter(quartets(N, set(GL)))
    require(counts == {3: 7}, 'Linear quartets')
    print('Linear quartets containing identity by common positions:', dict(counts))
    left = all_maps.copy()
    lengths = []
    while left:
        pi = min(left)
        orbit = {compose(t, g) for h in GL for t in (compose(h, pi),) for g in GL}
        require(orbit <= left, 'Intersecting double orbits')
        left -= orbit
        lengths.append(len(orbit))
        E = nonlinear[pi]
        candidates = set(GL) | E
        for first in E:
            require(not list(quartets(first, candidates)), 'Nonlinear quartet')
        print('Representative', ''.join(map(str, pi)), 'orbit', len(orbit),
              'nonlinear maps', len(E), 'nonconstant quartets involving them: 0')
    require(sorted(lengths) == [168, 1176, 1344, 2352], 'Orbit sizes')
    print('All quartet checks passed.')


if __name__ == '__main__':
    main()
