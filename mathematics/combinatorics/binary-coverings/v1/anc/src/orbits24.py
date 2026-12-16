"""Count isomorphism classes using the proved form of the minimum schedules.
Check Burnside's sum both by individual group elements and a compressed formula.
"""
from collections import Counter
from itertools import permutations, product, combinations
from structure24 import all_systems, ROOT, need


def compose(p, q):
    return tuple(p[t] for t in q)


def generators():
    for a,b,c in permutations(range(1,8), 3):
        if a ^ b != c:
            yield (0,a,b,a ^ b,c,a ^ c,b ^ c,a ^ b ^ c)


def shift(g, t):
    return tuple(x ^ t for x in g)


def act(g, system):
    return frozenset(tuple(sorted(g[x] for x in block)) for block in system)


def direct(g, p, fixed):
    # The source of a permutation of groups is i; g[i] carries group i to p[i].
    seen = set()
    value = 1
    for i, j in permutations(range(3), 2):
        if (i,j) in seen:
            continue
        action = tuple(range(8))
        while (i,j) not in seen:
            seen.add((i,j))
            action = compose(g[j], action)
            i, j = p[i], p[j]
        value *= fixed[action]
    return value


def main():
    rows = (ROOT / 'blocks/24.12.7.txt').read_text().splitlines()
    pairs = Counter(t for line in rows for t in combinations(map(int, line.split()),2))
    need(all(pairs[i,j] == (238 if (i-1)//8 == (j-1)//8 else 175)
             for i, j in combinations(range(1,25), 2)), 'Pair counts')
    systems = all_systems()
    group = list(generators())
    fixed = {u:sum(act(u,s)==s for s in systems)
             for g in group for u in (shift(g,t) for t in range(8))}
    need(len(group)==168 and len(fixed)==1344, 'Affine group')
    groups = list(permutations(range(3)))
    sums, compressed = Counter(), Counter()
    for g in group:
        square = compose(g,g)
        cube = compose(g,square)

        def moment(a):
            return sum(fixed[shift(a,t)]**2 for t in range(8))

        aff = [shift(g,t) for t in range(8)]
        compressed[1] += moment(g)**3
        compressed[2] += 3*8*moment(square)*sum(fixed[compose(f,f)] for f in aff)
        compressed[3] += 2*64*moment(cube)
        for p in groups:
            order = 1 if p == (0,1,2) else (2 if any(p[i]==i for i in range(3)) else 3)
            sums[order] += sum(direct(choices, p, fixed) for choices in product(aff,repeat=3))
    need(sums == compressed, 'Cycle computations disagree')
    group_size = len(group)*8**3*6
    orbits, residue = divmod(sum(sums.values()), group_size)
    need(residue == 0, 'Nonintegral Burnside count')
    need(orbits == 33220 and sums == {1:16850878464, 2:274563072, 3:19267584},
         'Different orbit counts from the manuscript')
    print('Fixed assignments summed by order of the group permutation:', sorted(sums.items()))
    print('Order of core group', group_size, 'isomorphism classes', orbits)


if __name__ == '__main__':
    main()
