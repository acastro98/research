"""Locate the earlier C-149 in the classification by an explicit isomorphism.

Start from the prior author's own labelling (via c149.py), map all points
and compare every resulting block with the normalized recipe.
"""
from pathlib import Path
from itertools import permutations, product
from collections import Counter
import sys
from c149 import prior

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from binary import dot, link
from eight import decode, eight, OMIT
from optimal48 import LINES, require

IMAGES = ('234C', 'A59B', '86D7')
SPREAD = '145 29B 3DE 6AC 78F'
C_OMISSIONS = {(0,1): '3', (1,0): '12568BCF',
               (1,2): 'D', (2,1): '12479ACF',
               (2,0): 'E', (0,2): '456789AB'}


def point_map(word):
    table = [0]
    for v in decode(word):
        table.extend([x ^ v for x in table])
    require(sorted(table) == list(range(16)), 'Point permutation')
    return table


def normalized(omissions=C_OMISSIONS):
    # Keep the A layer of Proposition 12 verbatim.
    for block in eight():
        if sum(x <= 16 for x in block) == 8 and sum(16 < x <= 32 for x in block) == 8:
            yield block

    def labels(i, group):
        return {16*i+1+x for x in group}

    space = range(16)
    lines = [decode(word) for word in SPREAD.split()]
    require(all(line in LINES for line in lines) and
            sorted(x for line in lines for x in line) == list(range(1,16)), 'Spread')
    for i in range(3):
        j, k = (i+1) % 3, (i+2) % 3
        for a,b,_ in lines:
            cosets = [[x for x in space if dot(a,x) == u and dot(b,x) == v]
                      for u,v in product(range(2),repeat=2)]
            for p,q in product(cosets,repeat=2):
                yield tuple(sorted(labels(i,space) | labels(j,p) | labels(k,q)))
    # Test the three conditions on opposite omission sets from the theorem.
    missing = {decode(word) for word in OMIT.split()}
    for i,j in permutations(range(3),2):
        P, Q = set(decode(omissions[i,j])), set(decode(omissions[j,i]))
        require(len(P)+len(Q)==9, 'Omission count')
        require(not any(tuple(sorted((a,b,a^b))) in missing
                        for a,b in product(P,Q) if a != b), 'Crossing')
        require(all(l in lines for l in LINES if P.issuperset(l)), 'Omitted line')
        for a in set(range(1,16))-set(decode(omissions[i,j])):
            for bit in (0,1):
                part = [x for x in space if dot(a,x) == bit]
                yield tuple(sorted(labels(i,space) | labels(j,part)))


def main():
    maps = [point_map(s) for s in IMAGES]

    def move(n):
        i,x = divmod(n-1,16)
        return 16*i+1+maps[i][x]

    earlier = {tuple(sorted(move(n) for n in b)) for b in prior()}
    reference = set(normalized())
    require(len(earlier) == 1494 and earlier == reference, 'C-149 membership')
    overlap = Counter(tuple(sorted(sum((x-1)//16 == i for x in b) for i in range(3)))
                      for b in earlier & set(eight()))
    require(overlap == {(8,8,8): 1128, (0,8,16): 88}, 'Overlap under displayed change')
    # Reverse just the two C omission lists for groups 1 and 2.
    swapped = dict(C_OMISSIONS)
    swapped[0,1], swapped[1,0] = swapped[1,0], swapped[0,1]
    varied = sorted(normalized(swapped))
    degrees = Counter(n for row in varied for n in row)
    child = sorted(link(varied, (1,)))
    require(len(set(varied)) == len(varied) == 1494 and
            Counter(degrees.values())=={740:16,747:16,754:16} and
            len(set(child))==len(child)==740, 'Changed orientation')
    if sys.argv[1:]:
        if sys.argv[1:] not in (['--parent'], ['--link']):
            raise SystemExit('Use --parent or --link to print the one-edge change')
        for row in (child if sys.argv[1]=='--link' else varied):
            print(*row)
        return
    print('Exchanging the C lists on one pair in C-149 gives a 740-block link at label 1.')
    print('C-149 after the displayed point changes equals the classified recipe in all 1494 rows.')
    print('Shared rows with the paper example under these maps: A 1128, B 0, C 88.')


if __name__ == '__main__':
    main()
