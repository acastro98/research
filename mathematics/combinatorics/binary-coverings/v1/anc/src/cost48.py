"""Integer bounds for sections, opposite C orientations and missing diagonals."""
from collections import Counter
from itertools import combinations_with_replacement
from math import comb
from eight import OMIT, decode
from optimal48 import LINES, N, POPCOUNT, require
from sections48 import spreads

O = [decode(word) for word in OMIT.split()]
FULL = (1 << 15)-1
MIN_EXTRA = [0]*9 + [3, 4, 4, 4, 5, 8, 15]


def mask(points):
    return sum(1 << (x-1) for x in points)


def permissible():
    # For every P give the largest opposite set, by inclusion.
    neighbors = [0]*15
    for line in O:
        for x in line:
            neighbors[x-1] |= mask(line) ^ (1 << (x-1))
    choices = [FULL]
    yield 0, FULL
    for p in range(1, FULL+1):
        bit = p & -p
        choices.append(choices[p ^ bit] & ~neighbors[bit.bit_length()-1])
        yield p, choices[-1]


def line_counts():
    lines = [mask(l) for l in LINES]
    partitions = [sum(1 << i for i in s) for s in spreads()]
    minima = [36]*7
    outside = [36]*7
    for p in range(FULL+1):
        i = POPCOUNT(p)-9
        if i < 0:
            continue
        required = sum(1 << j for j, l in enumerate(lines) if p & l == l)
        minima[i] = min(minima[i], POPCOUNT(required))
        outside[i] = min(outside[i], min(POPCOUNT(required & ~s) for s in partitions))
    require(minima == [4, 8, 12, 16, 22, 28, 35] and
            outside == [3, 6, 9, 12, 18, 24, 30], 'Line count')
    print('Minimum contained lines at sizes 9 to 15:', minima)
    print('Minimum outside a spread:', outside)
    # The extra unit at size 13 in MIN_EXTRA is proved in the paper.
    return minima


def coarse_bounds():
    # Bound using pairs outside and inside the intersection.
    for o in (11, 12):
        candidates = []
        for p in range(16):
            for q in range(16):
                for i in range(max(0, p+q-15), min(p, q)+1):
                    h = 15-p-q+i
                    if 3*o <= comb(15-i, 2) - (p-i)*(q-i) + 2*comb(h, 2):
                        candidates.append((p+q, 3*(p+q)-2*(MIN_EXTRA[p]+MIN_EXTRA[q])))
        maxima = tuple(map(max, zip(*candidates)))
        require(maxima == (21, 60-o), 'Coarse pair bounds')
        print(o, 'omitted lines. Pair bounds:', maxima)


def flags(special):
    # Choose s (normal,bit) pairs, ignoring which bit if a normal occurs once.
    # A line forced by one flag needs two cosets, by two different normals
    # at least three, and by both bits of one normal all four.
    min_cost = {}
    exceptional = [100]*len(special)
    for count in (4, 7):
        smallest = 100
        checked = 0
        for seq in combinations_with_replacement(N, count):
            if any(seq[i] == seq[i+2] for i in range(count-2)):
                continue
            checked += 1
            r = Counter(seq)
            lower = []
            for a, b, c in O:
                if max(r[a], r[b], r[c]) == 2:
                    lower.append(4)
                else:
                    n = r[a]+r[b]+r[c]
                    lower.append(0 if not n else 1 + min(2, n))
            cost = sum(max(0, k-1) for k in lower)
            smallest = min(smallest, cost)
            if count == 4:
                for j, p in enumerate(special):
                    extra = sum(max(0, k-int(mask(l) & p == mask(l)))
                                for k, l in zip(lower, O))
                    exceptional[j] = min(exceptional[j], extra)
        min_cost[count] = smallest
        print(count, 'flags:', checked, 'multisets, minimum extra cost', smallest)
    require(min_cost == {4: 9, 7: 16} and exceptional == [12, 12, 12], 'Flag lower bounds')
    print('Extra cost of four flags at the three exceptional sets:', exceptional)
    return min_cost


def weights():
    minima = line_counts()
    coarse_bounds()
    allowed = list(permissible())
    opp = [max(POPCOUNT(q) for p, q in allowed if POPCOUNT(p) == i) for i in range(16)]
    require(opp == [15, 11, 7, 6, 4, 3, 3, 2, 1, 1, 1, 1, 0, 0, 0, 0], 'Opposite sizes')
    print('Maximum opposite sizes at sizes 0 to 15:', opp)
    special = [p for p, q in allowed if POPCOUNT(p) == 11 and q]
    require(len(special) == 3 and
            all(sum(mask(l) & p == mask(l) for l in LINES) == 13 for p in special),
            'Exceptional sets')
    add = flags(special)
    # Independent arithmetic check of the implications used in the paper.
    for p, opposite in allowed:
        n = POPCOUNT(p)
        if n < 9:
            continue
        charge = max(0, n + POPCOUNT(opposite) - 9)
        require(MIN_EXTRA[n] > charge, 'Strictness without missing diagonals')
        for e in range(MIN_EXTRA[n], 2*charge):
            # A larger charge would need at least s flags.
            s = 3*(e - charge)+1
            bound = (13 if p in special else minima[n-9])
            if s >= 7:
                bound += add[7]
            elif s >= 4:
                bound += (12 if p in special else add[4])
            require(bound > 20+e, 'Unpaid deficit')
    print('All compensation bounds passed.')


if __name__ == '__main__':
    weights()
