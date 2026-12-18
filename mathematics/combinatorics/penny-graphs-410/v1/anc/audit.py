#!/usr/bin/env python3
"""Standalone verifier for integer cell tables. Uses no project modules.

Point columns give x, y (physical height sqrt(3)y) in the basis
1, sqrt(33), sqrt(321), sqrt(10593), with global denominator D.
Input positions are zero-based. Each interface H m n L refers to H+mU+nV
relative to that block, with local artificial edge to interior L.
"""
import json
from argparse import ArgumentParser
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import isqrt
from pathlib import Path
if not __debug__: raise RuntimeError("Run without -O")

def require(b,msg):
    if not b: raise ValueError(msg)
def read(path):
    doc=json.loads(Path(path).read_text(encoding="ascii"))
    require(set(doc)=={"rows","marks"},"unexpected fields")
    require(all(type(x) is int for row in doc["rows"]+[doc["marks"]] for x in row),"expected integers")
    rows=iter(map(tuple,doc["rows"]))
    def row(k):
        a=next(rows,None)
        require(a is not None and len(a)==k,"malformed row")
        return a
    N,D,B=row(3)
    require(min(N,D,B)>0,"header")
    U,V=row(8),row(8)
    P=[row(8)for _ in range(N)]
    blocks=[]
    for _ in range(B):
        a,b,k=row(3)
        require(a>0 and b>=0 and 0<=k<=a+b,"sizes")
        blocks.append((row(a),[row(4)for _ in range(b)],k))
    require(next(rows,None) is None,"trailing data")
    return P,D,U,V,blocks,doc["marks"]
def subtract(a,b):return tuple(x-y for x,y in zip(a,b))
def shift(p,m,U,n,V):return tuple(x+m*u+n*v for x,u,v in zip(p,U,V))

def square(c):
    # Square (a+b sqrt(33))+(e+f sqrt(33))sqrt(321) by collecting monomials.
    a,b,e,f=c
    return (a*a+33*b*b+321*(e*e+33*f*f),2*(a*b+321*e*f),
            2*(a*e+33*b*f),2*(a*f+b*e))
def norm2(p):
    return tuple(x+3*y for x,y in zip(square(p[:4]),square(p[4:])))
def equals_distance(p,q,d2,D):
    return norm2(subtract(p,q))==(D*D*d2,0,0,0)

def box(c,S):
    lo=hi=c[0]*S
    for v,z in zip(c[1:],(33,321,33*321)):
        a=isqrt(z*S*S)
        lo+=v*a+min(v,0)
        hi+=v*a+max(v,0)
    return lo,hi
def sign(c):
    if not any(c):return 0
    S=1<<40
    while True:
        a,b=box(c,S)
        if a>0:return 1
        if b<0:return -1
        S*=S
def magnitude(x):return max(abs(z)for z in x)
def multiply(x,y):
    r=[a*b for a in x for b in y]
    return min(r),max(r)
def bounds(P,D,U,V):
    # det((x,y),(X,Y)) in these coordinates, no sqrt(3) factor.
    S=1<<72
    u,v,X,Y=[box(a,S)for a in (U[:4],U[4:],V[:4],V[4:])]
    a,b=multiply(u,Y);c,d=multiply(v,X)
    lo=max(a-d,c-b)
    require(lo>0,"singular or too ill-conditioned period matrix")
    xp=[box(p[:4],S)for p in P];yp=[box(p[4:],S)for p in P]
    def width(t):return max(r for l,r in t)-min(l for l,r in t)+D*S
    w,h=width(xp),width(yp)
    # Both component differences after translation must be <= 1
    # for any actual distance <= 1. Invert this rectangle by Cramer.
    return (w*magnitude(Y)+h*magnitude(X))//lo,(w*magnitude(v)+h*magnitude(u))//lo
def contacts(P,D,U,V):
    S=1<<64
    A,B=bounds(P,D,U,V)
    T=D*S
    px=[box(p[:4],S)for p in P]
    order=sorted(range(len(P)),key=lambda i:px[i][0])
    xs=[px[i][0]for i in order]
    error=max(b-a for a,b in px)
    py=[box(p[4:],S)for p in P]
    edges=[]
    for m in range(A+1):
        for n in range(-B if m else 0,B+1):
            for j,q in enumerate(P):
                r=shift(q,m,U,n,V)
                a,b=box(r[:4],S);c,d=box(r[4:],S)
                for k in range(bisect_left(xs,a-T-error),bisect_right(xs,b+T)):
                    i=order[k]
                    if not (m or n) and i>=j:continue
                    y,t=py[i]
                    if y>d+T or t<c-T:continue
                    f,*g=norm2(subtract(P[i],r))
                    s=sign((f-D*D,*g))
                    require(s>=0,("overlap",i,j,m,n))
                    if s==0:edges.append((i,j,m,n))
    return (A,B),edges
def alpha(points,D,artificial):
    # Every maximum independent set meets N[v] for every v.
    # Split on its representative there, taking the smallest N[v].
    n=len(points)
    closed=[1<<i for i in range(n)]
    links=list(artificial)
    for i,j in combinations(range(n),2):
        if equals_distance(points[i],points[j],1,D):links.append((i,j))
    for i,j in links:
        closed[i]|=1<<j
        closed[j]|=1<<i
    def members(s):
        while s:
            yield (s&-s).bit_length()-1
            s&=s-1
    @lru_cache(None)
    def value(s):
        if not s:return 0
        h=min((s&closed[i] for i in members(s)),key=lambda b:bin(b).count('1'))
        return 1+max(value(s&~closed[i]) for i in members(h))
    result=value((1<<n)-1)
    return result,value.cache_info().currsize
def verify(P,D,U,V,blocks,marks=None,strict=False,verbose=False):
    N=len(P)
    own=Counter()
    jaws=defaultdict(list)
    K=0;states=0
    for number,(ids,ports,k) in enumerate(blocks):
        require(len(set(ids))==len(ids)and all(0<=i<N for i in ids),"bad interior index")
        own.update(ids)
        pts=[P[i]for i in ids]
        fake=[]
        for h,m,n,l in ports:
            require(0<=h<N and l in ids,"bad interface index")
            q=shift(P[h],m,U,n,V)
            require(equals_distance(q,P[l],3,D),("bad local link",number,h,l))
            jaws[h].append((shift(P[l],-m,U,-n,V),m,n))
            fake.append((len(pts),ids.index(l)))
            pts.append(q)
        require(len(set(pts))==len(pts),"repeated local site")
        a,r=alpha(pts,D,fake)
        require(a<=k,("understated local cap",number,a,k))
        if verbose:print("block",number,"size",len(pts),"max",a,"claimed",k,"states",r)
        K+=k;states+=r
    require(all(x==1 for x in own.values()) and not own.keys()&jaws.keys()
            and own.keys()|jaws.keys()==set(range(N)),"incorrect partition")
    loss=0
    for h,L in jaws.items():
        require(len(L)==2,("interface multiplicity",h))
        (x,i,j),(y,k,t)=L
        require(equals_distance(x,y,1,D),("missing actual joint edge",h))
        loss+=abs(i-k)+abs(j-t)
    limits,E=contacts(P,D,U,V)
    if marks is not None:
        require(len(marks)==K==len(set(marks)) and set(marks)<=own.keys(),"mark counts")
        g=set(marks)
        require(not any(i in g and j in g for i,j,m,n in E),"marked collision")
    score=69*N-221*K
    if strict:require(score>0,"insufficient gain")
    return dict(sites=N,blocks=len(blocks),interiors=len(own),joins=len(jaws),
                cap=K,score=score,loss_at_most_per_side_length=loss,
                marked=K if marks is not None else None,states=states,
                shifts=limits,total_contacts=len(E),
                counts=sorted(Counter((m,n)for i,j,m,n in E).items()))
def main():
    parser=ArgumentParser()
    parser.add_argument('table')
    parser.add_argument('--verbose',action='store_true')
    parser.add_argument('--strict',action='store_true')
    a=parser.parse_args()
    print(verify(*read(a.table),strict=a.strict,verbose=a.verbose))
if __name__=='__main__':main()
