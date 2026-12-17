"""Independent arithmetic and signature check of the counts in Section 5.2.

Run python3 -E -B anc/ties.py Balerma.inp or use the full verification command
in Section 6. This program imports no other manuscript module.

Why the following product counts every tie, with branch indices starting at 1.

Detaching 164 of the 442 demand points after every possible loss is equivalent
to R <= 278, because the intact supply block is heavier than any branch. A
disjoint-set computation suppresses one pipe at a time and records the demand
points no longer connected to any supply. All 292 nonempty sets are distinct
and laminar. Each of the 68 maximal sets has a point outside the union of its
proper subtests. Thus completely detaching a branch requires its top cut.

Write f for the number of branches with at least two cuts and m=10-f. Write
b_i for the ordered branch masses and S_i for their prefix sums. Lemma 6
leaves f=2 or 3. In both cases S_m-b_(f+1)=164.

(1) If a branch among the first f receives at most one cut, erase that cut
if present. If absent and m branches are occupied, erase a singleton cut
elsewhere. Otherwise leave the placement intact. At most m-1 branches then
remain occupied, missing one of the first f. Their weight is at most
S_m-b_f < 164. Thus the first f branches must be the multiply cut ones.

(2) Branch f+1 must receive one cut. If absent, there must be a singly cut
branch since the first f together have weight less than 164. Losing any
single cut leaves weight at most S_m-b_(f+1)=164 detached. Attaining equality
requires the unique branch of weight b_(f+2) to survive with its single cut.
Losing that cut instead gives a strict deficit.

(3) Erase the cut in branch f+1. Equality now forces all m-1 other branches
to occur and to be completely detached. There were m occupied branches, so
the first f receive exactly two cuts each. The branches left after this
loss are exactly the first six except f+1, plus 4-f of the four six-point
branches. They all use top cuts.

(4) Let q be the detached weight from branch f+1 before a loss. Then N=278-q.
No other singleton may return more than q, so b_(f+2) <= q <= b_(f+1).
For i <= f, losing its top returns b_i-z_i, where z_i is the weight of the
other cut in that branch. Losing its lower cut returns nothing to the root.
Thus the remaining necessary and sufficient condition is z_i >= b_i-q.
For each q multiply the number of ways to select the six-point branches,
the number of tests of mass q on branch f+1, and the proper test counts
meeting the thresholds on the first f. The categories are disjoint.

The program also constructs every resulting placement and explicitly groups
demand signatures after each loss. This checks only individual branch tests.
"""
from collections import defaultdict, Counter
from decimal import Decimal
from hashlib import sha256
from pathlib import Path
from itertools import product,combinations
from math import prod
import sys

def instance(p):
    data=p.read_bytes()
    assert sha256(data).hexdigest()=='f18248aa7b1deff7646018a1081fcb98554e634dd9135259c86518f4eac99743'
    groups=defaultdict(list)
    key=None
    for line in data.decode('latin1').splitlines():
        bits=line.split(';',1)[0].split()
        if bits and bits[0].startswith('['):key=bits[0]
        elif bits:groups[key].append(bits)
    sites=[v for v,x in groups['[DEMANDS]'] if Decimal(x)>0]
    src={x[0] for x in groups['[RESERVOIRS]']}
    pts=src|{x[0] for x in groups['[JUNCTIONS]']}
    links=[x[1:3] for x in groups['[PIPES]']]
    assert (len(pts),len(sites),len(src),len(links))==(447,442,4,454)
    tests=[]
    for j in range(len(links)):
        lab={v:v for v in pts}
        def head(v):
            while lab[v]!=v:
                lab[v]=lab[lab[v]]
                v=lab[v]
            return v
        for i,(a,b) in enumerate(links):
            if i!=j:
                lab[head(a)]=head(b)
        live={head(v) for v in src}
        block=frozenset(v for v in sites if head(v) not in live)
        if block: tests.append(block)
    assert len(set(tests))==len(tests)==292
    assert all(not a&b or a<b or b<a for a,b in combinations(tests,2))
    branches=sorted([t for t in tests if not any(t<u for u in tests)],key=len,reverse=True)
    family=[[u for u in tests if u<=b] for b in branches]
    assert len(branches)==68 and sum(map(len,family))==292
    assert len(set(sites)-set.union(set(),*branches))==120
    # Positive top and unique top placement for each branch.
    assert all(b.difference(*(v for v in group if v<b)) for b,group in zip(branches,family))
    return branches,family,sites

def literal(tests,sites):
    groups=Counter(sum(1<<j for j,t in enumerate(tests) if v in t) for v in sites)
    N=max(groups.values())
    R=N
    for bit in range(10):
        fewer=Counter()
        for code,count in groups.items():fewer[code & ~(1<<bit)]+=count
        R=max(R,max(fewer.values()))
    return N,R

def count(path):
    if not __debug__: raise SystemExit('Use assertions')
    top,allsets,sites=instance(path)
    b=list(map(len,top))
    assert b[:11]==[64,58,17,11,10,9,6,6,6,6,5]
    limits=[sum(b[:10-f])-(b[f] if 2*f<10 else 0) for f in range(6)]
    assert limits==[129,129,164,164,159,160]
    print('guaranteed-detachment upper bounds by f',limits)
    numbers=Counter()
    generated=set()
    for f in (2,3):
        m=10-f
        forced=[top[i] for i in range(6) if i!=f]
        assert sum(map(len,forced))+(4-f)*6==164
        assert sum(b[:m])-b[f-1]<164
        for q in range(b[f+1],b[f]+1):
            main=[v for v in allsets[f] if len(v)==q]
            secondary=[[v for v in allsets[i] if v<top[i] and len(v)>=b[i]-q] for i in range(f)]
            options=list(combinations(top[6:10],4-f))
            factors=[len(options),len(main),*map(len,secondary)]
            number=prod(factors)
            print('f',f,'q',q,'N',278-q,'factors',factors,'product',number)
            if number:numbers[278-q]+=number
            old=len(generated)
            for sixes,mainset,*extras in product(options,main,*secondary):
                z=frozenset([*forced,*sixes,mainset,*extras])
                assert len(z)==10 and z not in generated
                assert literal(z,sites)==(278-q,278)
                generated.add(z)
            assert len(generated)-old==number
    print('failure-optimal multiplicity by N',sorted(numbers.items()))
    assert numbers=={261:126,262:126,263:126,265:126,267:420,268:420}
    assert len(generated)==sum(numbers.values())==1344
    print('PASS 1344 distinct designs, 13440 one-loss checks and 126 at the efficient endpoint.')
    return generated
if __name__=='__main__':
    import os
    chosen=sys.argv[1] if len(sys.argv)>1 else os.environ.get('BALERMA_INP','Balerma.inp')
    count(Path(chosen))
