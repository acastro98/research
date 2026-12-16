"""Integer proof for the three-profile theorem. Standard Python 3.9+ only.
Run graphs24.cpp as well to check the small graph facts used in graph_types().
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, product


def up(a, b):
    return -(-a // b)


def graph_types(h):
    # For 18 <= h <= 22 and a cover of length four:
    # lower bound on mu, upper bound on L, independent four-set guaranteed.
    return {
        18: [(20, 16, 0), (21, 40, 0)],
        19: [(21, 20, 0), (21, 24, 1)],
        20: [(21, 8, 0), (22, 20, 0), (22, 24, 1)],
        21: [(22, 8, 0)],
        22: [(22, 8, 0)]
    }.get(h, [(14+up(h, 3), 70, 0)])


def local(h, k):
    """For fixed z, yield lower bounds on (n, mu(H), mu(K)). Assume h <= k."""
    p, q = 14+up(h, 3), 14+up(k, 3)

    def paired(a, b):
        return max(up(70*h + 3*(28-h)*b, 6), up(70*k + 3*(28-k)*a, 6))

    bound = paired(p, q)
    if k >= 23:
        yield max(bound, 362 if h >= 23 and k == 24 else 350), p, q
        return
    if k < 18:
        yield bound, p, q
        return
    # If either graph with at least 18 edges needs five or more four-sets.
    yield max(bound, 350), p, q
    for (a, m, e), (b, j, f) in product(graph_types(h), graph_types(k)):
        n = paired(a, b)
        if h >= 18:
            # Apply both short-list inequalities.
            n = max(n, 350 - (4*m+j-12*e)//4, 350 - (4*j+m-12*f)//4)
            if h >= 21:
                n = max(n, 345)
        elif h >= 13:
            # At least max(0,56-4j) triples avoid the eligible four-sets.
            # For a triple of Y, its combined list lies on X and requires mu(H) >= a.
            outside = 3*(70-j) + up(max(0,56-4*j)*(a-15), 4)
            n = max(n, up(1400+outside, 5))
        yield n, a, b


def reduce_pairs(pairs):
    # Keeping coordinatewise minima can only weaken lower bounds.
    lowest = float('inf')
    for cost, weight in sorted(pairs):
        if weight < lowest:
            yield cost, weight
            lowest = weight


def profiles():
    """For each r=h+k keep (n-196, w), w a common lower bound for either side."""
    choices = defaultdict(set)
    for h, k in combinations_with_replacement(range(25), 2):
        for n, a, b in local(h, k):
            w = min(3*(a-14)-h, 3*(b-14)-k)
            if w < 0 or n < 196 + 3*(h+k):
                raise RuntimeError('Invalid local bound')
            choices[h+k].add((n-196, w))
    return {r: list(reduce_pairs(row)) for r, row in choices.items()}


def sum_eight(choices):
    # For a fixed third group, add the eight contributions from its points.
    sums = {0: [(0, 0)]}
    for _ in range(8):
        raw = defaultdict(set)
        for i, left in sums.items():
            for j, right in choices.items():
                for (u, w), (v, r) in product(left, right):
                    raw[i+j].add((u+v, w+r))
        sums = {r: list(reduce_pairs(row)) for r, row in raw.items()}
    return sums


def limits(s, sums):
    # w[r] is the least possible total penalty at sum h+k >= r.
    w = [None] * 385
    best, last = None, None
    for r in range(384, -1, -1):
        for cost, weight in sums[r]:
            if cost <= 4*s:
                if last is None:
                    last = r
                best = weight if best is None else min(best, weight)
        w[r] = best
    return last // 2, w


def count_c(s):
    # For any pair of groups use 14 in each orientation as a fallback.
    # A stronger row-count bound is needed only for a total below 28.
    a = 392+s

    def possible(c, d, m):
        c = min(c, 14)
        return a >= (14-c)*(70-d) + c*m

    @lru_cache(None)
    def minimum(m, t):
        for total in range(28):
            for c in range(total+1):
                d = total-c
                if possible(c, d, m) and possible(d, c, t):
                    return total
        return 28
    return minimum


def test(s, sums):
    # D = sum of the three deficits; a+b+c = 728+s-D+c.
    # U bounds the sum of any two deficits, even when one is negative.
    U, w = limits(s, sums)
    minimum = count_c(s)
    counts = [0, 0, 0, 0]
    for D in range(s-84, 3*U//2+1):
        counts[0] += 1
        low = D-U
        # Each deficit is >= low. Pair it with the larger of the other
        # two: twice the sum of this pair is at least D + low.
        penalty = w[max(0, D+low)]
        if penalty is None:
            continue
        least = 28+max(0, up(2*low+penalty, 12))
        if a_bound(s, D, 3*minimum(least, least)) > 812:
            continue
        counts[1] += 1
        for x in range(low, D//3+1):
            for y in range(x, (D-x)//2+1):
                z = D-x-y
                if z > 96:
                    continue
                counts[2] += 1
                def guard(i, j):
                    penalty = w[max(0, 2*(i+j))]
                    if penalty is None:
                        raise RuntimeError('Pair beyond U')
                    return 28+max(0, up(2*i+penalty, 12))
                X, Y, Z = guard(x, z), guard(y, z), guard(z, y)
                stars = minimum(X, Y)+minimum(Y, Z)+minimum(Z, X)
                if a_bound(s, D, stars) <= 812:
                    counts[3] += 1
                    data = (s, D, x, y, z, X, Y, Z, stars)
                    if data != (0, 0, 0, 0, 0, 28, 28, 28, 84):
                        raise RuntimeError(f'Additional candidate {data}')
                    print('Survivor (s,D,d1,d2,d3,m1,m2,m3,C minimum):', data)
    return counts


def a_bound(s, D, stars):
    return 728+s-D+stars


def main():
    choices = profiles()
    sums = sum_eight(choices)
    print('Local and eight-point counts after removing dominated pairs:',
          sum(map(len, choices.values())), sum(map(len, sums.values())))
    print('r   (n - 196, w) for the dense cases')
    for r in range(34, 49):
        print(r, choices[r])
    totals = [0]*4
    for s in range(421):
        totals = [x+y for x, y in zip(totals, test(s, sums))]
    print('Pairs (s,D), pairs after first bound, triples checked, survivors:', *totals)
    if (sum(map(len, choices.values())), sum(map(len, sums.values()))) != (78, 4109):
        raise RuntimeError('Unexpected pair counts')
    if totals != [24248, 57, 1067, 1]:
        raise RuntimeError('Lower bound incomplete')
    print('Minimum 812. Equality requires 392 A, 112 B per group and 84 C.')


if __name__ == '__main__':
    main()
