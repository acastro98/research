"""Two counts of isomorphism classes in the 48-point line model.

First use the fixed point formula. Then quotient spread triples directly,
and count assignments of pairs under each triple's stabilizer.
"""
from collections import Counter
from itertools import combinations, permutations, product
from optimal48 import LINES, INDEX, N, POPCOUNT, require
from eight import SPREAD, FORWARD, BACKWARD, decode
from sections48 import spreads, ones
from cost48 import mask, O, FULL, permissible


def transformations(parts):
    # All automorphisms of the omitted lines, acting on normals and spreads.
    target = set(O)
    for a, b, c, d in permutations(N, 4):
        base = (0, a, b, a ^ b, c, a ^ c, b ^ c, a ^ b ^ c)
        if c == a ^ b or d in base:
            continue
        g = base + tuple(x ^ d for x in base)
        if {tuple(sorted(g[x] for x in l)) for l in O} != target:
            continue
        ids = [INDEX[tuple(sorted(g[x] for x in line))] for line in LINES]
        action = tuple(parts.index(tuple(sorted(ids[j] for j in s))) for s in parts)
        yield g, action


def assignments():
    parts = [tuple(sorted(s)) for s in spreads()]
    size = len(parts)
    lines = [mask(l) for l in LINES]
    containers = [sum(1 << i for i in s) for s in parts]
    # Which spreads can serve each set of omitted C normals?
    fits = {}
    for p in range(FULL+1):
        need = sum(1 << j for j, l in enumerate(lines) if l & p == l)
        if POPCOUNT(need) <= 5:
            fits[p] = [i for i, t in enumerate(containers) if not need & ~t]
    pairs = []
    opts = {(i, j): [] for i, j in product(range(size), repeat=2)}
    for p, free in permissible():
        if p not in fits or POPCOUNT(p) > 9:
            continue
        for seq in combinations(ones(free), 9-POPCOUNT(p)):
            q = sum(1 << a for a in seq)
            if not fits[p] or not fits.get(q):
                continue
            for i, j in product(fits[p], fits[q]):
                opts[i, j].append(len(pairs))
            pairs.append((p, q))
    require(len(pairs) == 30 and len(set(pairs)) == 30, 'Opposite pairs')
    require(Counter(map(len, opts.values())) ==
            {6: 576, 7: 1152, 8: 504, 9: 432, 10: 312, 11: 96, 12: 64}, 'Pair table')
    s = parts.index(tuple(sorted(INDEX[decode(w)] for w in SPREAD.split())))
    example = (FULL ^ mask(decode(FORWARD)), FULL ^ mask(decode(BACKWARD)))
    review = (mask((7, 9, 14)), mask((6, 7, 9, 11, 13, 14)))
    require(len(opts[s, s]) == 10 and all(pairs.index(t) in opts[s, s] for t in (example, review)),
            'Two examples and the common spread')
    print('56 spreads, 30 ordered omission pairs. Counts per ordered spread pair:',
          sorted(Counter(map(len, opts.values())).items()), flush=True)
    flips = tuple(pairs.index((q, p)) for p, q in pairs)
    transforms = []
    for g, moves in transformations(parts):
        def apply(p):
            return mask(g[a+1] for a in ones(p))
        swap = tuple(pairs.index((apply(p), apply(q))) for p, q in pairs)
        transforms.append((moves, swap))
    require(len(transforms) == 24, 'Stabilizer')
    return opts, flips, transforms


def fixed_counts(opts, transforms):
    # For one g, a group 3-cycle fixes an assignment precisely if the first
    # spread and the first pair are fixed by g^3 and their images fit.
    counts = Counter()
    for f, h in transforms:
        fixed = [i for i in range(56) if f[i] == i]
        m = {(i, j): sum(h[t] == t for t in opts[i, j])
             for i, j in product(fixed, repeat=2)}
        no_move = sum(m[i, j] * m[j, k] * m[k, i]
                      for i, j, k in product(fixed, repeat=3))
        rotate = sum(1 for i in range(56) if f[f[f[i]]] == i
                     for t in opts[i, f[i]] if h[h[h[t]]] == t)
        counts[no_move, rotate] += 1
    require(counts == {(86923104, 456): 1, (761952, 96): 3, (373248, 72): 1,
                       (0, 0): 3, (0, 72): 8, (0, 432): 8}, 'Fixed point table')
    total = sum((a+2*b)*n for (a, b), n in counts.items())
    require(total == 144*622166, 'Orbit sum')
    print('Fixed counts (identity on groups, one cycle), frequencies:', sorted(counts.items()))
    print('Per O*: 86,923,104 labelled. Across 840 omission sets:', 86923104*840)
    return total//144


def direct(opts, flips, transforms):
    # Indices for the three unordered pairs are the opposite vertices.
    # Orient them (1,2), (2,0), (0,1). Odd group permutations reverse all.
    actions = []
    for f, h in transforms:
        for p in permutations(range(3)):
            move = h if (p[1]-p[0]) % 3 == 1 else tuple(flips[a] for a in h)
            actions.append((f, p, move))
    seen = set()
    orbits = classes = labelled = 0
    for v in product(range(56), repeat=3):
        if v in seen:
            continue
        classes += 1
        stab = []
        size = len(seen)
        for f, (a, b, c), move in actions:
            image = (f[v[a]], f[v[b]], f[v[c]])
            seen.add(image)
            if image == v:
                stab.append((a, b, c, move))
        orbit = len(seen)-size
        require(orbit*len(stab) == 144, 'Orbit-stabilizer mismatch')
        x, y, z = opts[v[1], v[2]], opts[v[2], v[0]], opts[v[0], v[1]]
        count = len(x)*len(y)*len(z)
        labelled += orbit*count
        if len(stab) == 1:
            orbits += count
        else:
            marked = set()
            for u in product(x, y, z):
                if u not in marked:
                    orbits += 1
                    for a, b, c, h in stab:
                        marked.add((h[u[a]], h[u[b]], h[u[c]]))
            require(len(marked) == count, 'Pair assignment not closed')
    require(labelled == 86923104 and len(seen) == 56**3, 'Total labelled count')
    print('Spread triple orbits:', classes, 'Direct count of covering classes:', orbits)
    return orbits


def main():
    opts, flips, transforms = assignments()
    require(fixed_counts(opts, transforms) == direct(opts, flips, transforms),
            'Orbit counts disagree')


if __name__ == '__main__':
    main()
