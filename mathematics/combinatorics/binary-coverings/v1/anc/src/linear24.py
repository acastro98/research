"""The four local inequalities in Section 4, using only integer arithmetic.

One state per undifferentiated small graph, one long state at each size
18 to 24 and nine short states from the graph lemma. This script uses no
recurrence or dominance test. It takes the graph lemma as input.
"""
from collections import Counter
from itertools import product
from typing import NamedTuple


class State(NamedTuple):
    edges: int
    mu: int
    limit: int  # 0 = long, 70 = no short-list bound on this side
    independent: int


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def states():
    for h in range(25):
        yield State(h, 14+(h+2)//3, 70 if h < 18 else 0, 0)
    for h, row in [
        (18, [(20,16,0), (21,40,0)]),
        (19, [(21,20,0), (21,24,1)]),
        (20, [(21,8,0), (22,20,0), (22,24,1)]),
        (21, [(22,8,0)]),
        (22, [(22,8,0)]),
    ]:
        for triple in row:
            yield State(h, *triple)


def one_side(n, H, K, omit):
    h, a, i, e = H
    k, b, j, _ = K
    if 6*n < 70*h + 3*(28-h)*b:
        return False
    if i == 0 or j == 0:
        return n >= (362 if h >= 23 and k == 24 else 350)
    if h >= 18 and k >= 18:
        if h >= 21 and k >= 21 and n < 345:
            return False
        return 4*(350-n) <= 4*i + j - (0 if omit == 'independent' else 12*e)
    if 13 <= h <= 17 and k >= 18 and omit != 'outside':
        # The list lies on H. Use a, the bound for H, and j, the limit for K.
        return 20*n >= 5600 + 12*(70-j) + max(0,56-4*j)*(a-15)
    return True


def first_n(H, K, omit=None):
    for n in range(196, 491):
        if one_side(n, H, K, omit) and one_side(n, K, H, omit):
            return n
    raise ArithmeticError((H, K))


def local():
    table = list(states())
    require(len(table) == len(set(table)) == 34, 'State inventory')
    sizes, tight, negative = set(), [Counter() for _ in range(4)], Counter()
    groups = {}
    for H, K in product(table, repeat=2):
        h, k = H.edges, K.edges
        sizes.add((h,k))
        N, R, W = first_n(H,K)-196, h+k, H.mu+K.mu-28
        margins = (40*N-127*R, N+2*W+1-4*R, 2*N+6*W+11-9*R, N+33-4*R)
        require(min(margins) >= 0, (H,K,margins))
        for i, diff in enumerate(margins):
            if diff == 0:
                tight[i][h,k] += 1
        key = 'long' if min(H.limit,K.limit)==0 else (
            'two short' if min(h,k)>=18 else 'one short' if max(h,k)>=18 else 'small')
        groups.setdefault(key, []).append(margins)
        # Negative controls for two easily overlooked terms.
        if H.independent or K.independent:
            n = first_n(H,K,'independent')
            if 40*(n-196) < 127*R:
                negative['independent',h,k,n] += 1
        if 13 <= min(h,k) <= 17 and max(h,k) >= 18:
            n = first_n(H,K,'outside')
            if 2*(n-196)+6*W+11 < 9*R:
                negative['outside',h,k,n] += 1
    require(len(sizes)==625 and sum(map(len,groups.values()))==1156, 'Ordered pairs')
    require(tight==[{(0,0):1, (20,20):1}, {(20,20):1},
                    {(17,22):1, (22,17):1}, {(20,20):1}], tight)
    require(negative['independent',20,20,322] == 1 and
            any(z[0]=='outside' for z in negative), negative)
    print('Local inequalities: 625 ordered size pairs and 1,156 branches.')
    for key in ('small','long','one short','two short'):
        rows = groups[key]
        print(key, len(rows), 'minimum margins', tuple(map(min, zip(*rows))))
    print('Zero margins by (h,k):', [sorted(t.elements()) for t in tight])
    print('Negative controls detected without the independence and outside terms.')


def cap(s, c, other):
    """Upper bound on m-28 from averaging and the two-group target count."""
    r = max(0,14-c)
    room = s-r*(70-other-28)
    if room < 0:
        return None
    return min(s//14, room//(14-r)) if r < 14 else s//14


def global_check():
    # A finite check in addition to the proof by inequalities. When s>0
    # and c+c' >= 28 the first slope alone gives strictness.
    checked = possible = 0
    best = None
    for s, c, d in product(range(1,421),range(28),range(28)):
        if c+d >= 28:
            continue
        checked += 1
        v, w = cap(s,c,d), cap(s,d,c)
        if v is None or w is None:
            continue
        possible += 1
        M = v+w
        t = min(80*s//127, min(96,6*v)+min(96,6*w), s//2+M+1,
                (4*s+12*M+44)//9, s//2+33)
        margin = 2*s-3*t-6*(28-c-d)
        require(margin>0, (s,c,d,v,w,t))
        row = (margin,s,c,d,v,w,t)
        if best is None or row<best:
            best = row
    require((checked,possible,best)==(170520,62431,(1,56,13,14,2,4,35)), best)
    zero = [(c,d) for c,d in product(range(29),repeat=2) if c+d<=28 and
            cap(0,c,d) is not None and cap(0,d,c) is not None]
    require(zero==[(14,14)], zero)
    print('Positive s: 170,520 triples, 62,431 after feasibility, minimum margin 1.')
    print('At s=0 the only pair with sum at most 28 is (14,14).')


if __name__ == '__main__':
    local()
    global_check()
