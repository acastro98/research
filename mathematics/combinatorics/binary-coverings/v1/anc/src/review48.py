"""Regression test for the non-line-free example from the technical review.

Only the combinatorial choices described in the review are used. The file
prints the full block list on request. The companion test below checks
normal-space obligations separately from either C++ verifier.
"""
from collections import Counter
from itertools import product
import sys
from eight import eight, OMIT, SPREAD, decode

X = set(range(1,16))
P = {7, 9, 14}
Q = {6, 7, 9, 11, 13, 14}
TARGET = {1, 2, 3, 5, 9, 17, 23, 28}


def generate():
    def retained(missing):
        return ''.join(format(x, 'X') for x in sorted(X-missing))

    rows = sorted(eight(retained(P), retained(Q)))
    if len(set(rows)) != 1494 or len(rows) != 1494:
        raise ValueError('Example length')
    layers = Counter()
    witnesses = []
    for row in rows:
        counts = tuple(sum((x-1)//16 == i for x in row) for i in range(3))
        layers[tuple(sorted(counts))] += 1
        if TARGET.issubset(row):
            witnesses.append(counts)
    if layers != {(8,8,8): 1128, (4,4,16): 240, (0,8,16): 126} or witnesses != [(16,4,4)]*4:
        raise ValueError('Review witness failed')
    return rows


def independent_test():
    # Build subspaces by orthogonality instead of adjoining vectors.
    def plane(u):
        return frozenset(a for a in X if bin(a & u).count('1') % 2 == 0)

    planes = {plane(u) for u in X}
    lines = {a & b for a in planes for b in planes if a != b}
    spaces = [{frozenset()}, {frozenset({a}) for a in X}, lines, planes, {frozenset(X)}]
    omit = {frozenset(decode(s)) for s in OMIT.split()}
    spread = {frozenset(decode(s)) for s in SPREAD.split()}
    if not P in spread or not {6, 11, 13} in spread:
        raise ValueError('Example spread')
    if list(map(len, spaces)) != [1,15,35,15,1]:
        raise ValueError('Space count')

    def group3(a,b,c):
        if a & b & c or any(x ^ y in c and {x,y,x ^ y} not in omit for x in a for y in b):
            return True
        return any(sum(l <= s for s in (a,b,c)) >= 2 for l in spread)

    def group2(a,b):
        # First group full -> test b against P. Second full -> test a against Q.
        if a-Q or b-P or a & b:
            return True
        if any({x,y,x ^ y} not in omit for x in a for y in b):
            return True
        return any(l <= a or l <= b for l in spread)

    for r, total, check, expected in ((2, 2, group2, 295), (3, 7, group3, 68490)):
        count = 0
        for dims in product(range(5), repeat=r):
            if sum(dims) == total:
                for args in product(*(spaces[t] for t in dims)):
                    if not check(*args):
                        raise ValueError(f'Uncovered {args}')
                    count += 1
        if count != expected:
            raise ValueError('Obligation count')
        print(f'{r} groups: {count} ordered minimal obligations, none missed.')


if __name__ == '__main__':
    rows = generate()
    if sys.argv[1:] == ['--print']:
        for block in rows:
            print(*block)
    else:
        independent_test()
        print('Non-line-free example: 1494 blocks. The witness has exactly four B completions.')
