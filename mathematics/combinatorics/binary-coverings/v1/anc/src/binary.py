"""Generate the three-group construction for any m >= 2. No dependencies."""
from itertools import combinations, permutations, product


def dot(a, x):
    return bin(a & x).count('1') % 2


def family(m):
    """Yield sorted tuples with labels 1, ..., 3 * 2**m."""
    if m < 2:
        raise ValueError('Use m >= 2')
    q = 2 ** m
    all_points = tuple(range(q))
    nonzero = range(1, q)
    planes = {a: [tuple(x for x in all_points if dot(a, x) == bit)
                  for bit in (0, 1)] for a in nonzero}

    def join(parts):
        return tuple(q * group + x + 1 for group, part in enumerate(parts) for x in part)

    for a, b in product(nonzero, repeat=2):
        c = a ^ b if a != b else a
        for parts in product(planes[a], planes[b], planes[c]):
            yield join(parts)

    # A two-dimensional space of normals has exactly three nonzero
    # vectors. Select its two smallest ones once.
    for a, b in combinations(nonzero, 2):
        if (a ^ b) < b:
            continue
        chunks = [[] for _ in range(4)]
        for x in all_points:
            chunks[2 * dot(a, x) + dot(b, x)].append(x)
        for i in range(3):
            for part1, part2 in product(chunks, repeat=2):
                parts = [part1, part2]
                parts.insert(i, all_points)
                yield join(parts)
    for i, j, _ in permutations(range(3)):
        for normal in nonzero:
            for half in planes[normal]:
                parts = [(), (), ()]
                parts[i] = all_points
                parts[j] = half
                yield join(parts)


def link(rows, fixed):
    """Keep blocks through the given set. Delete it and close gaps in labels."""
    locked = frozenset(fixed)
    for block in rows:
        if locked.issubset(block):
            yield tuple(x - sum(y < x for y in locked) for x in block if x not in locked)


if __name__ == '__main__':
    import sys
    if len(sys.argv) != 2:
        raise SystemExit('Usage: python3 src/binary.py m > my-design.txt')
    for row in family(int(sys.argv[1])):
        print(*row)
