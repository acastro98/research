"""Finite line checks for the eight-subset theorem on 48 points.

Python 3.9 or later, standard library. Run time is shorter with Python 3.10+.
All search is over normal directions. For raw schedules see verify.py or check.cpp.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from eight import OMIT, FORWARD, BACKWARD, SPREAD, decode

N = tuple(range(1, 16))
LINES = sorted({tuple(sorted((a, b, a ^ b))) for a, b in combinations(N, 2)})
INDEX = {line: i for i, line in enumerate(LINES)}
POPCOUNT = getattr(int, 'bit_count', lambda x: bin(x).count('1'))


def require(cond, message):
    if not cond:
        raise RuntimeError(message)


def spaces():
    # Store only the nonzero elements. Adjoin one independent vector per step.
    groups = [{frozenset()}]
    for _ in range(4):
        groups.append({a | {b} | {x ^ b for x in a} for a in groups[-1] for b in N if b not in a})
    require(list(map(len, groups)) == [1, 15, 35, 15, 1], 'Subspace counts')
    return groups


def line_mask(indices):
    return sum(1 << i for i in indices)


def obstructions(groups, omitted):
    forbidden = set()
    residual = Counter()
    for dims in combinations_with_replacement(range(5), 3):
        if sum(dims) != 7:
            continue
        for x, y, z in product(*(groups[d] for d in dims)):
            if x & y & z:
                continue  # Some diagonal is possible.
            size = max(len(x & y), len(y & z), len(x & z))
            lines = frozenset(INDEX[tuple(sorted((a, b, a ^ b)))]
                              for a in x for b in y if a ^ b in z)
            if size < 3:
                # A pair of quarters with the same normals is impossible.
                forbidden.add(lines)
            if lines.issubset(omitted):
                require(size == 7, 'Residual with no common hyperplane')
                residual[dims] += 1
    require(residual == {(0, 3, 4): 15, (1, 3, 3): 120}, 'Residual profiles')
    require(Counter(map(len, forbidden)) == {4: 105, 5: 2520}, 'Obstruction counts')
    print(f'{len(forbidden)} forbidden collections. Residual profiles {sorted(residual.items())}',
          flush=True)
    return forbidden


def enumerate_omissions(forbidden):
    # Build omissions in increasing order. When adding the penultimate
    # member of an obstruction, exclude its last member if the others
    # are all already present. Smaller missing members cannot be added later.
    cut = [[] for _ in LINES]
    for choices in forbidden:
        *prefix, j, last = sorted(choices)
        cut[j].append((line_mask(prefix), 1 << last))
    stars = [line_mask(i for i, line in enumerate(LINES) if a in line) for a in N]
    total = Counter()
    maximal = set()

    def extend(chosen, available, size):
        if size >= 13:
            total[size] += 1
            small = sum(POPCOUNT(chosen & x) <= 1 for x in stars)
            require(size <= 14, 'More than 14 omitted lines')
            require(small <= 14 - size, 'Too many points of small degree')
            if size == 14:
                maximal.add(chosen)
            else:
                permutation_witness(chosen)
        while available and size + POPCOUNT(available) >= 13:
            bit = available & -available
            available -= bit
            future = available
            for prefix, last in cut[bit.bit_length()-1]:
                if chosen & prefix == prefix:
                    future &= ~last
            extend(chosen | bit, future, size+1)

    extend(0, (1 << len(LINES)) - 1, 0)
    require(total == {13: 52080, 14: 840} and len(maximal) == 840, 'Omission counts')
    print('Admissible sets of at least 13 omissions', sorted(total.items()), flush=True)
    return maximal


def orbit(omitted):
    # Map 1, 2, 4, 8 to an ordered basis, then extend by XOR.
    values = set()
    for a, b, c, d in permutations(N, 4):
        if c == a ^ b or d in (a ^ b, a ^ c, b ^ c, a ^ b ^ c):
            continue
        g = (0, a, b, a ^ b, c, a ^ c, b ^ c, a ^ b ^ c)
        g += tuple(x ^ d for x in g)
        values.add(line_mask(INDEX[tuple(sorted(g[x] for x in LINES[j]))] for j in omitted))
    return values


def example(omitted):
    # These conditions suffice for the stated example only.
    for words in ((FORWARD, BACKWARD), (BACKWARD, FORWARD)):
        p, q = (set(N) - set(decode(w)) for w in words)
        require(not any(p.issuperset(line) for line in LINES), 'Example misses a line')
        require(not any(a in p and b in q for i in omitted
                        for a, b in permutations(LINES[i], 2)), 'Example cross conflict')
    forced = [{i for i in omitted if x in LINES[i]} for x in N]
    least = min(len(set.union(*four)) for four in combinations(forced, 4))
    require(least == 7, 'Four stars in the 14-line example')
    print('Minimum union of four stars in O*:', least, flush=True)


def permutation_witness(chosen):
    # Find a permutation whose directed edges run along omitted lines.
    # Check the returned permutation directly, regardless of search order.
    adj = {x: [] for x in N}
    for i, line in enumerate(LINES):
        if chosen >> i & 1:
            for a, b in permutations(line, 2):
                adj[a].append(b)
    preimage = {}

    def augment(x, visited):
        for y in adj[x]:
            if y not in visited:
                visited.add(y)
                if y not in preimage or augment(preimage[y], visited):
                    preimage[y] = x
                    return True
        return False

    for a in N:
        require(augment(a, set()), 'No matching for a 13-line set')
    require(sorted(preimage.values()) == list(N) and sorted(preimage) == list(N)
            and all(a != b and chosen >> INDEX[tuple(sorted((a, b, a ^ b)))] & 1
                    for a, b in preimage.items()), 'Invalid permutation')


def main():
    omitted = {INDEX[decode(word)] for word in OMIT.split()}
    require(len(omitted) == 14, 'Example omission count')
    spread = [decode(word) for word in SPREAD.split()]
    require(all(l in INDEX for l in spread) and sorted(x for l in spread for x in l) == list(N),
            'Example spread')
    geom = spaces()
    forbidden = obstructions(geom, omitted)
    # No admissible omission contains all the lines on a plane, or
    # seven lines among just eight points.
    for pts in combinations(N, 8):
        pts = set(pts)
        inside = {i for i, l in enumerate(LINES) if pts.issuperset(l)}
        if len(inside) >= 7:
            require(len(inside) == 7 and any(c <= inside for c in forbidden), 'Eight-point check')
    example(omitted)
    maximal = enumerate_omissions(forbidden)
    require(orbit(omitted) == maximal, 'More than one orbit')
    print('All 52,080 size-13 sets have permutation witnesses. The 840 largest form one orbit.')


if __name__ == '__main__':
    main()
