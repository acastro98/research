"""Verify the finite covers of EP.Flag.Scalar in Algebra.lean exactly, using the new data directly."""
from collections import Counter
from itertools import product
from pathlib import Path
from math import prod
from hashlib import sha256
import sys,json,time

def need(a,b):
    if not a:raise ValueError(b)

def valid(terms,d,q):
    for w,l in terms:
        need(type(w)==int and len(l)<=d and all(type(i)==int and 0<=i<q for i in l),(w,l))
def value(terms,z):
    return sum(w*prod(z[i] for i in l) for w,l in terms)

def players(m):
    for a in range(m+1):
        for marked in (False,True):
            if (m==4 and not marked) or (m==26 and (a>=1 if marked else a<=1)):
                yield marked,a

def edges(u,v):
    A,a=u;B,b=v
    if A and (B or b!=1):return []
    if B and (A or a!=0):return []
    d,e=25+a,24+b
    # law2 forces 0 <= x <= 38, including the endpoints.
    return [x for x in range(39) if 12+x<=min(d,e) and d+e-(12+x)<=50 and
            not (x and ((not a and not B) or (not b and not A)))]

def reduce_one(p,j):
    q=Counter()
    for l,w in p.items():
        q[l[1:]]+=j**l[0]*w
    return q

def check3(m,t,terms,vs,edge):
    # Iterate the three oriented edge domains. Test the seven exterior inequalities
    # together with 5+u >= 5. Sort the polynomial into exponents for x,y,z,u.
    n=0
    best=None
    for A,B,C in product(vs,repeat=3):
        X=edge[A,B];Y=edge[A,C] if t else edge[C,A];Z=edge[B,C]
        if not X or not Y or not Z:continue
        d=A[1],B[1],C[1]
        a,b,c=(d[0]+25,d[1]+24,d[2]+23) if t else (d[0]+24,d[1]+24,d[2]+24)
        p=Counter()
        for w,l in terms:
            p[tuple(l.count(k) for k in (3,4,5,6))]+=w*prod(d[i] for i in l if i<3)
        for x in X:
            i=12+x
            q=reduce_one(p,x)
            for y in Y:
                j=12+y
                r=reduce_one(q,y)
                for z in Z:
                    k=12+z-t
                    low=max(5,i+j-a,i+k-b,j+k-c)
                    high=min(i,j,k,49-a-b-c+i+j+k)
                    if low>high:continue
                    f=[0]*5
                    for (g,h),w in r.items():f[h]+=w*z**g
                    for v in range(low,high+1):
                        u=v-5
                        total=(((f[4]*u+f[3])*u+f[2])*u+f[1])*u+f[0]
                        if best is None or total<best:best=total
                        if total<0:raise ValueError((t,A,B,C,x,y,z,u,total))
                        n+=1
    print(m,'triple',t,n,'min',best)
    need(best>=0 and n==((481006,501745) if m==4 else (33201,111084))[t],(m,t,n))

def check(path):
    tic=time.monotonic()
    t=json.loads(path.read_bytes())
    m=t['param']
    need(m in (4,26),'m')
    print(path,sha256(path.read_bytes()).hexdigest())
    valid(t['p1'],6,1)
    valid(t['p2'],5,3)
    vs=list(players(m));edge={(a,b):edges(a,b) for a,b in product(vs,repeat=2)}
    s1=[value(t['p1'],(a,)) for _,a in vs]
    s2=[value(t['p2'],(a[1],b[1],x)) for (a,b),xs in edge.items() for x in xs]
    print(m,'one',len(s1),'two',len(s2),'minima',min(s1),min(s2))
    need(min(s1+s2)>=0 and (len(s1),len(s2))==((5,253) if m==4 else (28,549)),'scalar')
    need(len(t['p3'])==2,'p3')
    for j in (0,1):
        valid(t['p3'][j],4,7)
        check3(m,j,t['p3'][j],vs,edge)
    print('SCALAR OK',m,round(time.monotonic()-tic,3))
if __name__=='__main__':
    for p in sys.argv[1:]:check(Path(p))
