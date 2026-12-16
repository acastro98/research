"""Verify the G01 terminal certificate by literal decimal pairs and full row loops.
No interval recurrence, no path filter, no derivative formula and no bound on
an open set are used here. The archived 484 prefixes are the inputs.
"""
from pathlib import Path
from itertools import product
from collections import Counter
from functools import lru_cache
from math import gcd
from hashlib import sha256
import gzip
import json
import argparse
if not __debug__:raise RuntimeError('omit -O')
V=Path(__file__).resolve().parents[1]
C=V/'base/clean10/results/difference_tables.txt'

@lru_cache(None)
def tables(m):
    # Split groups use residues mod 5 and a second coordinate mod m.
    # For 20 the surviving group uses just a single coordinate mod 100.
    assert 17<=m<=20
    def add(a,b):
        if m==20:return (a+b)%100
        return (a+b)%5+5*((a//5+b//5)%m)
    plus=tuple(tuple(add(a,b) for b in range(5*m)) for a in range(5*m))
    minus=tuple(tuple(plus[a][plus[b].index(0)] for b in range(5*m)) for a in range(5*m))
    return plus,minus

def prefixes():
    out={}
    for line in C.read_text().splitlines():
        p=line.split()
        if p[0]=='kernel':
            m=int(p[1]);dims=tuple(map(int,p[3:p.index('symmetries')]))
        if p[0]=='prefix':
            assert dims==((100,) if m==20 else (5,m))
            data=tuple(map(int,p[2:]))
            f=tuple((0,)+data[j:j+4] for j in range(0,44,4))
            assert (m,f) not in out
            out[m,f]=int(p[1])
    assert len(out)==484 and sum(out.values())==16176
    return out

def digits(word):
    assert len(word)==13 and set(word)<=set('02468')
    z=tuple(map(int,word))
    assert sum(a*b for a,b in zip(z,[1,3]*6+[1]))%10==0
    return tuple(a%5 for a in z)

def bans(m,f,pairs):
    k=len(f)+1
    assert k in (12,13)
    plus,minus=tables(m)
    P=(2,3,5,6,8,9,11,12,14,15,17,18,20)
    for i,r in enumerate(f):
        assert len(r)==5 and r[0]==0 and all(0<=v<5*m and v%5==j*P[i]%5 for j,v in enumerate(r))
    # Mark differences of the two relevant table entries by *actual index*.
    block=[[set() for _ in range(5)] for _ in range(5)]
    def past(z):
        val=0
        for r,a,b in zip(f,z,z[1:]):val=plus[val][r[(b-a)%5]]
        return val
    for first,second in pairs:
        assert first!=second
        x,y=digits(first),digits(second)
        traces={first[:i]+first[i+1:] for i in range(13)}
        assert any(second[:j]+second[j+1:] in traces for j in range(13))
        # At row 12 move the common last symbol and compensate in slot
        # 1. At row 13 translate both words. Whole-word translation alone
        # would not vary the index of a *difference* table at row 12.
        for t in range(5):
            if k==12:
                assert x[:2]==y[:2] and x[-1]==y[-1]
                u,v=[((z[0]-t)%5,)+z[1:-1]+((z[-1]+t)%5,) for z in (x,y)]
                assert any(u[1:i]+u[i+1:-1]==v[1:j]+v[j+1:-1] for i in range(2,12) for j in (11,))
            else:
                u,v=[tuple((a+t)%5 for a in z) for z in (x,y)]
            for z in (u,v):assert sum(d*w for d,w in zip(z,[1,3]*6+[1]))%5==0
            if k==12:
                assert u[-1]==v[-1]           # any endpoint cancels
                a,b=(u[-1]-u[-2])%5,(v[-1]-v[-2])%5
            else:
                a,b=v[-1],u[-1]             # stored final row is minus c
            assert a!=b
            ab=minus[past(v)][past(u)]
            assert ab%5==P[k-1]*(a-b)%5
            block[a][b].add(ab)
            block[b][a].add(minus[0][ab])
    return block

def trial(m,k,block):
    shift=3 if k==12 else 0
    domains=[range(shift*i%5,5*m,5) for i in range(1,5)]
    _,minus=tables(m)
    rows=[]
    # Enumerate ALL m^4 choices, without generating them by derivative sets.
    for a,b,c,d in product(*domains):
        if a in block[1][0] or b in block[2][0] or c in block[3][0] or d in block[4][0]:continue
        row=(0,a,b,c,d)
        if all(minus[row[i]][row[j]] not in block[i][j] for i in range(2,5) for j in range(1,i)):
            rows.append(row)
    return rows

def obstruction(m,k,block):
    plus,minus=tables(m)
    shift=3 if k==12 else 0
    sizes=[]
    reason='joint'
    for d in (1,2):
        permit=set(range(shift*d%5,m*5,5))-block[d][0]
        assert all(set(range(shift*d%5,m*5,5))-block[(j+d)%5][j]==permit for j in range(5))
        sizes.append(len(permit))
        S={0}
        for j in range(5):S={plus[u][v] for u in S for v in permit}
        if not permit:reason='empty'
        elif 0 not in S and reason!='empty':reason='cycle'
    return tuple(sizes),reason

def check_full(raw):
    actual=set()
    for (m,f),w in raw.items():
        assert m==20
        old=set()
        for a in range(1,100):
            if gcd(a,100)!=1:continue
            u=pow(a,-1,5)
            z=tuple(tuple(a*r[d*u%5]%100 for d in range(5)) for r in f)
            old.add(z[0]);actual.add(z)
        assert len(old)==w
    explicit=set()
    for a,l,r in product(range(1,100),range(2),range(2)):
        if gcd(a,100)!=1:continue
        F=[[0]*5 for _ in range(13)]
        for i,p in enumerate((2,3,5,6,8,9,11,12,14,15,17,18,20)):
            for d in range(5):
                v=p*d
                if d>=3 and i==0:v-=5*l
                if d>=3 and i==11:v+=5*r
                F[i][a*d%5]=a*v%100
        explicit.add(tuple(tuple(u) for u in F))
    assert len(explicit)==160 and actual==explicit

def verify(src):
    incoming={12:prefixes(),13:{},14:{}}
    full={12:set(),13:set()}
    paircount=raw=0
    tight=[]
    summaries=Counter();profiles=Counter();decisions=Counter()
    with gzip.open(src,'rt') as stream:
        for record in stream:
            m,w,rows,pairs=json.loads(record)
            f=tuple(map(tuple,rows))
            k=len(f)+1
            assert incoming[k][m,f]==w and (m,f) not in full[k]
            full[k].add((m,f))
            b=bans(m,f,pairs)
            paircount+=len(pairs)
            ext=trial(m,k,b)
            raw+=m**4
            profile,reason=obstruction(m,k,b)
            assert not ext or reason=='joint'
            if m==19 and k==13 and reason=='cycle':
                sets=tuple(sorted(v//5 for v in set(range(0,95,5))-b[d][0]) for d in (1,2))
                assert len(sets[0])==1 and 5*sets[0][0]%19!=0
                tight.append((sets[0][0],sets[1][0],pairs[0]))
            profiles[k,m,profile,reason,len(ext)]+=1
            decisions[k,m,'passes' if ext else reason]+=1
            for r in ext:
                h=(m,f+(r,))
                assert h not in incoming[k+1]
                incoming[k+1][h]=w
                summaries[k,m,0]+=1
                summaries[k,m,1]+=w
    for k in full:assert full[k]==set(incoming[k])
    assert len(incoming[13])==72 and sum(incoming[13].values())==2368
    assert len(incoming[14])==6 and sum(incoming[14].values())==160
    check_full(incoming[14])
    print('G01 terminal certificate, v01. Base result SHA256',sha256(C.read_bytes()).hexdigest())
    print('Prefix inputs',len(incoming[12]),'pair uses',paircount,'boundary choices including initial',5*paircount,'trial tables',raw)
    for k in (12,13):
        for m in range(17,21):
            vals=[w for (v,f),w in incoming[k].items() if v==m]
            if not vals:continue
            print('step',k,'kernel',m,'inputs',len(vals),sum(vals),'survivors',summaries[k,m,0],summaries[k,m,1],
                  'excluded by empty, cycle, joint, or passes',*(decisions[k,m,s] for s in ('empty','cycle','joint','passes')))
    for key,v in sorted(profiles.items()):
        k,m,shape,why,n=key
        if k==13:print('last',m,'choice counts d=1,2',shape,why,'extensions',n,'occurs',v)
    assert sorted((e,f) for e,f,_ in tight)==[(2,18),(9,18)]
    for e,f,pair in sorted(tight):
        print('order 19, step 13, forced increments',e,f,'5 times the first modulo 19',5*e%19,'sample pair',*pair)
    print('PASS 6 complete records generate exactly 160 expected chains. The 484 incoming prefixes are assumed.')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--input',type=Path,default=V/'registros/ends.jsonl.gz')
    verify(p.parse_args().input)
