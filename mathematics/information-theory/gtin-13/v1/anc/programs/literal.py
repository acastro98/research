"""Small independent end verifier for G01, using only two data files.
No generator, recurrence, fibre bound, orbit search or per-prefix witness list.
Usage: python3 -B literal.py [prefix-file] [fixed-pairs.csv]
"""
from pathlib import Path
from itertools import product
from math import gcd
from collections import Counter
import csv,sys
if not __debug__:raise RuntimeError('omit -O')
V=Path(__file__).resolve().parents[1]
P=(2,3,5,6,8,9,11,12,14,15,17,18,20)
def indices(x):
    assert len(x)==13 and set(x)<=set('02468')
    a=list(map(int,x))
    assert sum(i*w for i,w in zip(a,[1,3]*6+[1]))%10==0
    return tuple((v-u)%5 for u,v in zip(a,a[1:]))+(a[-1]%5,)
def traces(x):return {x[:i]+x[i+1:] for i in range(13)}
def read_pairs(path):
    tests={12:[],13:[]};seen=set()
    with path.open() as stream:
        r=csv.reader(stream)
        assert next(r)==['row','first','second']
        for k,x,y in r:
            k=int(k)
            assert x<y and traces(x)&traces(y) and (x,y) not in seen
            seen.add((x,y))
            a,b=indices(x),indices(y)
            assert a[k-1]!=b[k-1] and (k==13 or a[-1]==b[-1])
            tests[k].append((a,b))
    return tests
def read_rows(path):
    for line in path.read_text().splitlines():
        p=line.split()
        if p[0]=='kernel':
            m=int(p[1]);dims=tuple(map(int,p[3:p.index('symmetries')]))
        if p[0]=='prefix':
            assert dims==((100,) if m==20 else (5,m))
            nums=tuple(map(int,p[2:]))
            assert len(nums)==44
            f=tuple((0,)+nums[i:i+4] for i in range(0,44,4))
            assert all(x%5==P[i]*d%5 and 0<=x<5*m for i,r in enumerate(f) for d,x in enumerate(r))
            yield m,int(p[1]),f
def extend(m,f,pairs):
    # For F5 x C_m, two valid words already agree in the first
    # coordinate. Compare five times their second coordinates. For C_100
    # use the integer labels themselves, since there can be a carry.
    n=len(f)
    prior=f if m==20 else [[(z//5)*5 for z in row] for row in f]
    offset=[P[n]*i%5 if m==20 else 0 for i in range(5)]
    bad=[[set() for _ in range(5)] for _ in range(5)]
    for x,y in pairs:
        total=sum(row[a]-row[b] for row,a,b in zip(prior,x,y))
        a,b=x[n],y[n]
        if n==12:a,b=b,a     # last stored row is minus c
        total+=offset[a]-offset[b]
        assert total%5==0
        # The free entries are 5u_i plus the fixed offsets. Forbid a
        # single difference of two free entries, in both orientations.
        bad[a][b].add((-total//5)%m)
        bad[b][a].add((total//5)%m)
    # Try all possible values, with input zero fixed to zero.
    domains=[sorted(set(range(m))-bad[a][0]) for a in range(1,5)]
    for t in product(*domains):
        u=(0,)+t
        if all((u[i]-u[j])%m not in bad[i][j] for i in range(2,5) for j in range(1,i)):
            yield f+(tuple(5*u[i]+P[n]*i%5 for i in range(5)),)
def images(rows):
    for a in range(1,100):
        if gcd(a,100)==1:
            yield tuple(tuple(a*r[d*pow(a,-1,5)%5]%100 for d in range(5)) for r in rows)
def templates():
    for l,r in product(range(2),repeat=2):
        f=tuple(tuple((p*d+5*(d>2)*(r*(i==12)-l*(i==1)))%100
                for d in range(5)) for i,p in enumerate(P,1))
        yield from images(f)
def verify(rows,pairs):
    out=set();ct=Counter();raw=Counter()
    for m,w,f in rows:
        ct[m,11]+=1;raw[m,11]+=w
        for g in extend(m,f,pairs[12]):
            ct[m,12]+=1;raw[m,12]+=w
            for b in extend(m,g,pairs[13]):
                ct[m,13]+=1;raw[m,13]+=w
                assert m==20
                out.update(images(b))
    for m in range(17,21):
        print('kernel',m,'levels 11 12 13',*(ct[m,k] for k in (11,12,13)),
              'raw',*(raw[m,k] for k in (11,12,13)))
    assert [sum(ct[m,k] for m in range(17,21)) for k in (11,12,13)]==[484,72,6]
    assert [sum(raw[m,k] for m in range(17,21)) for k in (11,12,13)]==[16176,2368,160]
    assert len(out)==160 and out==set(templates())
    print('PASS single fixed list per step, 160 full chains. Assumes complete level-11 inputs.')
if __name__=='__main__':
    source=Path(sys.argv[1]) if len(sys.argv)>1 else V/'base/clean10/results/difference_tables.txt'
    tests=read_pairs(Path(sys.argv[2]) if len(sys.argv)>2 else V/'registros/fixed_pairs.csv')
    print('Distinct literal pairs at rows 12 and 13',len(tests[12]),len(tests[13]))
    verify(read_rows(source),tests)

