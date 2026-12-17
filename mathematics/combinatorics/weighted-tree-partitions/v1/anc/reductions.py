"""Tiny tests of the attempted direct reductions on small paths and a star."""
from itertools import combinations
from collections import Counter
from math import comb

def blocks(lengths):
    labels=[]
    for i,a in enumerate(lengths):labels.extend([i]*a)
    # A test at each boundary, return a binary signature per unit vertex.
    signatures=[(1<<j)-1 for j in labels]
    k=len(lengths)-1
    def normal(z):return max(Counter(v&z for v in signatures).values())
    mask=(1<<k)-1
    a=normal(mask)
    return a,max([a]+[normal(mask^(1<<i)) for i in range(k)])

def reference(lengths):
    return len(lengths)-1,len(lengths),lengths[0]

def parts(lengths):
    start=0
    for a in lengths:
        yield (start,start+a)
        start+=a

def main():
    a=(1,3,3,1);b=(1,3,1,3);c=(3,1,3,1)
    assert reference(a)==reference(b)==(3,4,1)
    assert blocks(a)==(3,6) and blocks(b)==blocks(c)==(3,4)
    assert set(parts(a))<=set(parts(b))|set(parts(c))
    print('same root, count and height. Independent block tests fail',blocks(a),blocks(b))
    left=(1,3,1,2);right=(1,1,3,2)
    assert reference(left)==reference(right)
    assert blocks(left)==(3,4) and blocks(right)==(3,5)
    assert blocks((3,)+left[1:])==(3,6) and blocks((3,)+right[1:])==(3,5)
    print('admissible partial partitions separated by two unmarked units')
    # Compare two partitions of the same unit path.
    p=(5,5,1,1);q=(6,2,2,2)
    assert sum(p)==sum(q)==12 and max(p)<max(q)
    assert [sum(comb(t,2) for t in s) for s in (p,q)]==[20,18]
    print('pair and maximum objectives order two same-size instances differently')
    assert all(blocks(z)[1]==3 for z in [(2,1,1),(1,2,1),(1,1,2)])
    assert blocks((2,2))==(2,4) and blocks((1,1,1,1))==(1,2)
    print('nominal and restored thresholds 2 on four unit vertices need 1 and 3 cuts')
    # The only overweight event set in the zero-centre star at A=B=2 uses all leaves.
    X=set(range(3))
    family=[X-{v} for v in X]
    assert all(A&B for A,B in combinations(family,2)) and not set.intersection(*family)
    for k in range(4):
        for P in combinations(X,k):
            assert all(set(P)&A for A in family)==(k>=2)
    print('three-spoke two-hit family produces all pairs and violates Helly')
if __name__=='__main__':main()
