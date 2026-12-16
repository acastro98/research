#!/usr/bin/env python3
"""Witness-level audit of the finite reduction, independent of the C++ searches.
Standard library only. Indices in comments and input tuples start at 1.
"""
from collections import Counter
from itertools import product,combinations
from math import ceil,prod,gcd
from random import Random
from fractions import Fraction

if not __debug__: raise RuntimeError('Assertions required')
A=range(5)
NZ=range(1,5)
def h(i):return 1+i%2
def P(i):return i+(i+1)//2
def check(x):return sum(h(i)*d for i,d in enumerate(x,1))%5
def correct(x,s):
    x[s-1]=(x[s-1]-check(x)*pow(h(s),-1,5))%5
def dec(x):return ''.join(str(6*u%10) for u in x)
def valid(x):
    return sum(int(z)*(1+2*(j%2)) for j,z in enumerate(x))%10==0
def drop(x,i):return x[:i-1]+x[i:]
def args(x):return tuple((b-a)%5 for a,b in zip(x,x[1:]))+(x[-1],)
def pair(x,y,i,j):
    assert x!=y and drop(x,i)==drop(y,j)
    assert valid(dec(x)) and valid(dec(y))
    return [(u,a,b) for u,(a,b) in enumerate(zip(args(x),args(y)),1) if a!=b]

def saturation(k):
    n=10*k+3
    assert P(n)==15*k+5 and P(n)%5==0
    zero={j for j in range(1,n) if not P(j)%5}
    assert len(zero)==2*k and max(zero)<n-2
    for j in sorted(zero|{n}):
        inspected=set()
        for d,a in product(NZ,A):
            x=[(a+u*d)%5 for u in range(j)]+[0]*(n-j)
            y=[(a+(u+1)*d)%5 for u in range(j)]+[0]*(n-j)
            if j<n:
                correct(x,n);correct(y,n)
                assert x[-1]==y[-1]
            [(u,b,c)]=pair(x,y,1,j)
            assert u==j
            inspected.add((b,c))
        assert inspected==set((u,v) for u,v in product(A,repeat=2) if u!=v)
    pairs=[(i+10*b,j+10*b) for b in range(k) for (i,j) in ((1,8),(2,5),(4,7),(6,9))]
    used=set()
    for i,j in pairs:
        assert j+1<n and P(i)%5==P(j)%5!=0
        used|={i,j}
        seen=set()
        for a,b,d in product(A,A,NZ):
            # Put a shifted progression strictly between two fixed neighbours.
            x=[0]*n
            x[i-1]=(-a)%5
            x[i:j]=[v*d%5 for v in range(j-i)]
            x[j]=(x[j-1]+b)%5
            y=x.copy();y[i:j]=[(v+d)%5 for v in x[i:j]]
            correct(x,n);correct(y,n)
            assert pair(x,y,i+1,j)==[(i,a,(a+d)%5),(j,b,(b-d)%5)]
            seen.add((a,b,(a+d)%5,(b-d)%5))
        assert len(seen)==100 # every possible repeated projected sum, in both orders
    assert len(used)==8*k and (used|zero)==set(range(1,n-2))
    print('A.1 k',k,'injections checked',20*(len(zero)+1),'two-table comparisons',100*len(pairs))

def exceptions():
    n=13; checked=0;least=99;subset=0
    for size in range(4):
        for ex in combinations(range(1,n+1),size):
            subset+=1
            keep=set(range(1,n+1))
            safe=set(range(1,n))
            for i in ex:
                if i==n:keep.discard(n)
                else:
                    keep-= {i,i+1}
                    safe-= {i-1,i,i+1}
            assert len(safe)>=12-3*size
            for p,d in product(sorted(safe),NZ):
                y=[0]*(n-1); y[p-1]=d
                rows=set();same=set()
                for s in range(1,n+1):
                    x=y[:s-1]+[0]+y[s-1:]
                    correct(x,s)
                    assert valid(dec(x)) and drop(x,s)==y
                    rows.add(tuple(x))
                    if s in keep:
                        v=args(x)
                        same.add(tuple(v[i-1] for i in ex))
                assert len(rows)==n and len(same)==1 and len(keep)>=n-2*size
                for m in range(13,21):
                    for z in range(5,11):
                        if (m%z==0 and size<=m//z-1):
                            assert len(keep)>z
                checked+=1;least=min(least,len(keep))
    print('A.1 exceptional sets',subset,'admissible marked traces',checked,'minimum retained completions',least)
    assert subset==378

def margins():
    # Linear margins for the two uses of Kneser. r>=5 minimized at 5.
    rsmall=[]
    for r in range(1,6):
        slope=4*r*(max(5,ceil(25/r))-1)-75
        margin=slope+5*r-25
        assert slope>0 and margin>0
        rsmall.append(margin)
    hsmall=[]
    for h0 in range(1,5):
        d=ceil(5/h0)-1
        slope=6*h0*d-15
        margin=slope+h0*(1+d)-5
        assert slope>0 and margin>0
        hsmall.append(margin)
    # slack n+2 - (h+2H/h) at h=5,H/2 is 4k-2 and (5k-3)/2.
    for k in (1,2,100,10**18):
        H=15*k+5
        assert 10*k+5-5-Fraction(2*H,5)==4*k-2
        assert 10*k+5-Fraction(H,2)-4==Fraction(5*k-3,2)>0
    print('Smallest Kneser margins by r = 1..5 and h = 1..4',rsmall,hsmall)
    # Missing hypothesis tests: arbitrarily large target groups can host
    # very small images. The 2-value nonlinear map is deliberately incorrect.
    assert len({int(i==1)%101 for i in A})==2
    print('Dropping properness: endpoint indicator has image 2 and generates a kernel of order 101.')

def partitions(n,lo=1):
    if n==0:yield ()
    for i in range(lo,n+1):
        for x in partitions(n-i,i):yield (i,)+x
def types():
    out=[]
    for m in range(13,21):
        n=m*5;choices=[]
        for p in (2,3,5,7,13,17,19):
            v=0
            while n%p==0:v+=1;n//=p
            choices.append([tuple(p**a for a in b) for b in partitions(v)])
        assert n==1
        for case in product(*choices):
            # independent prime-power coordinates, *last* 5-power projects
            f=tuple(x for t in case for x in t)
            pivot=max(x for x in f if x%5==0)
            q=list(f);q.remove(pivot)
            out.append((pivot,)+tuple(q))
    assert len(out)==17
    return out

class Group:
    def __init__(self,f):
        self.f=f;self.n=prod(f);self.m=self.n//5
        assert self.f[0]%5==0
        def add(i,j):
            x=0;r=1
            for u in f:
                x+=((i//r+j//r)%u)*r
                r*=u
            return x
        self.add=[[add(i,j) for j in range(self.n)] for i in range(self.n)]
        self.neg=[r.index(0) for r in self.add]
        self.sub=[[self.add[i][z] for z in self.neg] for i in range(self.n)]
        for i in range(self.n):
            assert all(x%5==(i+j)%5 for j,x in enumerate(self.add[i]))
            assert len(set(self.add[i]))==self.n
    def total(self,x):
        s=0
        for e in x:s=self.add[s][e]
        return s
    def value(self,x,F):
        c=args(x)
        return self.sub[self.total(F[j][d] for j,d in enumerate(c[:-1],1))][F[-1][c[-1]]]

def aug_tables(group,rng):
    return [[0]*5]+[[0]+[P(i)*d%5+5*rng.randrange(group.m) for d in NZ] for i in range(1,14)]
def diff(g,f,d,v):return g.sub[f[(v+d)%5]][f[v]]
def initial(g,F,start,k):
    S={0}
    for i in range(start,k+1):
        inc=[g.sub[F[i][d]][F[i-1][d]] for d in A]
        S={g.add[s][t] for s in S for t in inc}|{
            g.sub[F[i][d]][diff(g,F[i-1],d,v)] for v in A for d in A}
    return S
def realized(g,F,start,k):
    # Only *literal* differences of two changed substrings. The neighbour
    # on the right is left open. Remove its unused last term separately.
    real={0}
    for i in range(start,k+1):
        for w in product(A,repeat=k-i+1):
            for left in (A if i>1 else (0,)):
                u=0
                if i>1:u=g.sub[F[i-1][left]][F[i-1][(left+w[0])%5]]
                for j,(d,e) in enumerate(zip(w,w[1:]),i):
                    u=g.add[u][g.sub[F[j][d]][F[j][e]]]
                real.add(g.add[u][F[k][w[-1]]])
    return real

def closure(g,F,i,j,steps,v,w):
    # Make the actual originals, with a free checksum symbol outside
    # the neighbours. At j=13 the two endpoints themselves are w,w+d.
    x=[0]*13
    z=[0]
    for e in steps:z.append((z[-1]+e)%5)
    if j==13:z=[(u+w-z[-2])%5 for u in z]
    if i>1:x[i-2]=(z[0]-v)%5
    if j<13:x[j]=(z[-1]+w)%5
    y=x.copy();x[i-1:j]=z[:-1];y[i-1:j]=z[1:]
    anchor=13 if j<=11 else 1
    assert (j<=11 or i>=3)
    correct(x,anchor);y[anchor-1]=x[anchor-1]
    direct=g.sub[g.value(x,F)][g.value(y,F)]
    assert drop(x,i)==drop(y,j) and x!=y
    assert check(x)==0 and direct%5==check(y)
    upper=g.sub[F[i-1][steps[0]]][diff(g,F[i-1],steps[0],v)]
    open_sum=g.total([upper]+[g.sub[F[l][e]][F[l-1][e]] for l,e in enumerate(steps,i)])
    predicted=g.add[open_sum][g.sub[diff(g,F[j],steps[-1],w)][F[j][steps[-1]]]]
    assert direct==predicted
    if not direct:
        assert valid(dec(x)) and valid(dec(y))
    return direct

def adversarial():
    rng=Random(169904)
    comparisons=Counter(); literal=0;ok=bad=0;sets=0
    for factors in types():
        g=Group(factors)
        F=aug_tables(g,rng)
        # Compare the symbolic state to every actual short segment. Cover
        # asymmetric boundaries as well as a fresh start in the interior.
        for start,k in [(1,1),(1,3),(1,4),(2,5),(5,8),(8,11),(9,12)]:
            s=initial(g,F,start,k)
            real=realized(g,F,start,k)
            assert s==real
            sets+=1
            j=k+1
            for d,w in product(NZ,A):
                test=g.sub[F[k][d]][diff(g,F[j],d,w)]
                # Check existential rejection for every right boundary.
                # A nonempty path producing the required open element
                # is then tested with true decimal originals.
                found=False
                for i in range(k,start-1,-1):
                    if found: break
                    for tail in product(A,repeat=k-i+1):
                        z=0
                        for slot,(e,u) in enumerate(zip(tail,tail[1:]),i):
                            z=g.add[z][g.sub[F[slot][e]][F[slot][u]]]
                        z=g.add[z][F[k][tail[-1]]]
                        for v in A if i>1 else (0,):
                            l=0 if i==1 else g.sub[F[i-1][v]][F[i-1][(v+tail[0])%5]]
                            if g.add[z][l]==test:
                                assert closure(g,F,i,j,tail+(d,),v,w)==0
                                found=True
                                break
                        if found:break
                assert found==(test in s)
                comparisons['reject' if found else 'accept']+=1
        # Long shifts, free symbol at either end. Every permitted interval,
        # all terminal nonzero steps, arbitrary exterior letters.
        for j in range(2,14):
            for i in range(1 if j<=11 else 3,j):
                for v,w,d in product(A,A,NZ):
                    step=tuple(rng.randrange(5) for _ in range(j-i))+(d,)
                    val=closure(g,F,i,j,step,v,w)
                    literal+=1
                    if val%5==0:ok+=1
                    if not val:bad+=1
    assert comparisons['reject'] and comparisons['accept'] and bad
    print('Independent group types',len(types()),'literal open sets',sets)
    print('Local derivative tests',sum(comparisons.values()),'blocked with actual collisions',comparisons['reject'],
          'allowed for that boundary only',comparisons['accept'])
    print('Boundary pairs',literal,'both checksum-valid',ok,'actual tag collisions with deliberately arbitrary tables',bad)

def forms():
    for a,l,r in product(range(1,100),range(2),range(2)):
        if gcd(a,100)!=1:continue
        row=[[0]*5 for _ in range(14)]
        for i in range(1,14):
            for d in A:
                u=P(i)*d+5*(d>=3)*((i==12)*r-(i==1)*l)
                row[i][a*d%5]=(a*u)%100
        yield row

def future():
    g=Group((100,))
    gaps=Counter();minima={};extra=0;tested=0
    for F in forms():
        for k in range(1,12):
            S=initial(g,F,1,k)
            for t in range(5):
                fibre={s for s in S if s%5==t}
                begin=k+1+(t==0)
                offset=0 if t else g.sub[F[k+1][1]][F[k][1]]
                target=(t+offset)%5
                tail=set()
                for p in range(begin,12):
                    d=-target*pow(h(p),-1,5)%5
                    assert d
                    for w in (A if p==11 and k<=9 else ((-d)%5,)):
                        loss=g.sub[diff(g,F[p],d,w)][F[p-1][d]]
                        tail.add(g.add[offset][loss])
                conventional=max(0,11-k-(t==0))
                bonus=int(k<=9)
                assert len(tail)>=conventional+bonus
                assert all(z%5==(-t)%5 for z in tail)
                assert not fibre.intersection(g.neg[x] for x in tail)
                room=g.m-len(fibre)-conventional-bonus
                assert room>=0
                minima[k]=min(room,minima.get(k,20))
                gaps[room]+=1
                tested+=1
                extra+=bonus
    print('Explicit suffix packings for the 160 accepted candidates',tested,'including sharpenings',extra)
    print('Minimum slack by step (trivial bound at final zero fibre capped at m)',sorted(minima.items()))
    print('Tight fibre inequalities',gaps[0])
    # Count masks that would reject a real construction if uniformly tightened.
    # This diagnoses sensitivity, and supplies no evidence about unvisited states.

if __name__=='__main__':
    for k in (1,2,3,7):saturation(k)
    exceptions()
    margins()
    adversarial()
    future()
    print('PASS structural and adversarial checks')
