"""Checks for Binary coverings with a one-dimensional label kernel.
Python 3.9+ standard library. Run with assertions enabled.
All inputs are generated here. These finite checks do not prove the theorem.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


# Pair projections and additional triples.
def subsets(items):
    return [frozenset(c) for r in range(len(items) + 1)
            for c in combinations(items, r)]


def check_extras():
    vertices = (0, 1)  # two nonzero normals with the same nonzero label
    choices = subsets(vertices)
    valid = instances = tests = 0
    for triples in subsets(list(product(vertices, repeat=3))):
        if any(len({z[i] for z in triples}) < 2 for i in range(3)):
            continue
        valid += 1
        e = len(triples) - 2
        for i, j in combinations(range(3), 2):
            has_matching = False
            for f in permutations(vertices):
                representatives = [[z for z in triples if z[i] == a and z[j] == f[a]]
                                   for a in vertices]
                for keep in product(*representatives):
                    instances += 1
                    has_matching = True
                    extra = triples.difference(keep)
                    charged = {z[j] for z in extra}
                    assert len(charged) <= len(extra) == e
                    for left, right in product(choices, repeat=2):
                        tests += 1
                        original = any(z[i] in left and z[j] in right for z in triples)
                        relaxed = bool(charged & right) or any(f[x] in right for x in left)
                        swapped = bool(charged & right) or any(f.index(y) in left for y in right)
                        assert relaxed == swapped and (not original or relaxed)
            assert has_matching
    assert (valid, instances, tests) == (193, 1488, 23808)
    print("positive 2x2x2 supports, pair/representative choices, ordered side tests:",
          valid, instances, tests)


# Dimension choices and strict numerical bounds.
def from_sources(m):
    j=m-2
    q=2**m
    Q=2**(m-j-1)
    a,b=(j+3)//2,(j+4)//2
    T1=2**(m-a+1)+2**(m-b+1)-2
    B1=8*(Q-1)*(q+Q-3)+6*T1
    # Morello II, h=2 and two balanced codimensions with sum m-1
    n1=sum(2**(m-c)-1 for c in ((m-1)//2, m//2))
    tmin=min(2**u + 2**(m+1-u)-2 for u in range(1,m+1))
    s=2**((m+1)//2)
    T=(2 if m%2 else 3)*s-2
    assert T==T1==n1==tmin and T<q and Q==2 and B1==8*(q-1)+6*T
    return T,B1


def basis(m,d,x):
    return prod(F(2**m-(1+x)*2**i,2**d-2**i) for i in range(d))


def regress():
    for m in range(3,129):
        T,B=from_sources(m)
        if m<=8:
            print("m, T, B:",m,T,B)
    print("Source substitutions and minimization verified for m=3..128.")
    total=survive=0
    for m in range(5,21):
        T,B=from_sources(m)
        r=(m+1)//2
        s=1<<r
        worst={}
        for a in range((T-1)//2+1):
            total+=T-2*a
            # Exclude only the odd auxiliary branch and the MAIN y<N test.
            if m%2 and a<s//2-1:
                assert a<=2**(m-r)-2 and T-1-a<2*s
                continue
            reverse=not (m%2 or a<s-1)
            d=r+int(not m%2 and not reverse)
            k=m-d
            N,M=2**d,2**k
            assert 2<=k<=d and d>=3 and T==N+2*M-2
            for b in range(a,T-a):
                x,y=(b,a) if reverse else (a,b)
                assert x<=2*M-2
                if y<N:
                    continue
                survive+=1
                assert x<=2*M-3 and N<=y<=3*N//2-2
                assert 4*(y+N-1)<10*N-4<11*N-4
                assert 2*N-1-y>N//2-1 and 2*N-y>N//2-1
                assert 4*max(N*y,y*(y-1))<9*N*N
                worst[d]=max(x,worst.get(d,-1))
        assert set(worst)==({r} if m%2 else {r,r+1})
        for d,x in sorted(worst.items()):
            k=m-d
            N,M=2**d,2**k
            low=F(M**(d-1)*N,N-1)
            assert basis(m,d,x)>low>=F(N**3,4*(N-1))>F(9*N,4)
            if m<=6:
                print("m, d, max x, basis, uniform strict benchmark, ceiling:",
                      m,d,x,basis(m,d,x),low,F(9*N,4))
    assert total==4538660 and survive==1218738
    print("m=5..20 sorted pairs, survivors after the two specified filters:", total,survive)


# Direct normal systems from point sets, with vectors encoded as integers.
def dot(x,y):
    return bin(x & y).count('1') % 2


def normal_space(points,q):
    # Evaluate the two half choices directly, as opposed to using row reduction.
    return frozenset(x for x in range(1,q)
                     if len({dot(x,p) for p in points}) <= 1)


def systems(m):
    # Actual point sets in each occupied group, keeping all sizes even if dependent.
    q=1<<m
    by_size={s:{normal_space(a,q) for a in combinations(range(q),s)}
             for s in range(1,m+2)}
    return {(u,w) for s in by_size for u in by_size[s] for w in by_size[m+2-s]
            if not u & w}


def exact(m):
    # A family with |X|+|Y|<T can be padded to T-1 and swapped if needed.
    # Enumerate X. Store all Y of the remaining budget as a bit vector.
    t=(1<<((m+1)//2))+(1<<((m+2)//2))-2
    pts=range(1,1<<m)
    must=systems(m)
    assert (frozenset(),frozenset(pts)) in must
    assert (frozenset(pts),frozenset()) in must
    assert all((w,u) in must for u,w in must)
    # A missed actual target must give complementary normal spaces.
    assert all((len(u)+1)*(len(w)+1)==1<<m for u,w in must)
    assert all(u & set(range(1,1<<((m+1)//2))) or
               w & set(range(1,1<<((m+2)//2))) for u,w in must)
    count=0
    for i in range((t-1)//2+1):
        possible=list(combinations(pts,t-1-i))
        all_y=(1<<len(possible))-1
        contains={x:sum(1<<j for j,y in enumerate(possible) if x in y) for x in pts}
        def covers(w):
            result=0
            for z in w: result |= contains[z]
            return result
        tests=[(u,covers(w)) for u,w in sorted(must,key=lambda p:(len(p[1]),tuple(sorted(p[1])),tuple(sorted(p[0]))))]
        for xset in combinations(pts,i):
            viable=all_y
            for u,choices in tests:
                if u.isdisjoint(xset):
                    viable &= choices
                    if not viable: break
            assert not viable,(xset,viable)
            count+=len(possible)
    assert (len(must),count,t)=={3:(58,1001,6),4:(802,7153575,10)}[m]
    assert 2*count == comb(2*len(pts),t-1)  # odd budget, no ties
    print('q=%d, complementary tests=%d, padded families excluded (up to swap)=%d, minimum=%d' %
          (1<<m,len(must),count,t))
    return must


def actual_copy(must):
    # q=8. Build actual 12-point blocks. Check every possible target against
    # every completion via bitsets. Both placements on each pair are allowed.
    q=8
    groups=[frozenset(range(i*q,(i+1)*q)) for i in range(3)]
    def half(i,x,e):
        return frozenset(p for p in groups[i] if dot(x,p%q)==e)
    diagonal=[frozenset().union(*(half(i,x,es[i]) for i in range(3)))
              for x in range(1,q) for es in product(range(2),repeat=3)]
    assert len(diagonal)==len(set(diagonal))==56
    assert all(len(b)==12 for b in diagonal)
    def both(i,j):
        return [(groups[j]|half(i,x,0),groups[j]|half(i,x,1)) for x in range(1,q)]
    words={(i,j):both(i,j)+both(j,i) for i in range(3) for j in range(3) if i!=j}
    assert all(len(b)==12 for seq in words.values() for word in seq for b in word)
    assert len(set(diagonal).union(*(set(b for word in ws for b in word)
                         for (i,j),ws in words.items() if i<j)))==56+3*28
    clauses={sum(1<<(x-1) for x in u)+sum(1<<(x+6) for x in w) for u,w in must}
    families=[f for f in range(1<<14) if all(f & c for c in clauses)]
    assert families and min(bin(f).count('1') for f in families)==6
    assert all(f & 127 and f >> 7 for f in families)
    @lru_cache(None)
    def universal(c):
        return all(f&c for f in families)
    counts=[0,0,0,0]
    for target in combinations(range(24),5):
        S=frozenset(target)
        if any(S<=b for b in diagonal): continue
        occ={p//8 for p in S}
        assert len(occ) in (1,2)
        counts[len(occ)] += 1
        for ij,ws in words.items():
            if occ.issubset(ij):
                c=sum(1<<i for i,(l,r) in enumerate(ws) if S<=l or S<=r)
                assert universal(c),(S,ij)
    assert len(families)==4691 and counts==[0,168,8064,0]
    print('q=8, all %d completing families, all %d targets, either order per pair, missed by D (1,2,3 occupied)=%s' %
          (len(families),comb(24,5),counts[1:]))


if __name__ == "__main__":
    check_extras()
    regress()
    actual_copy(exact(3))
    exact(4)
