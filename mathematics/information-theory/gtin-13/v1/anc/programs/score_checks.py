"""Independent score and decoding checks for G01 v01. No third-party packages."""
from collections import defaultdict
from csv import DictReader
from itertools import product,combinations,accumulate
from pathlib import Path
from math import gcd
import sys
V=Path(__file__).resolve().parents[1]
BASE=V/'base/clean10'
sys.path.insert(0,str(BASE/'src'))
import gtin
if not __debug__:raise RuntimeError('omit -O')

def histograms():
    first=(BASE/'results/all_pairs.txt').read_text().splitlines()[0]
    hist={(0,0):list(map(int,first.split('difference_histogram=')[1].split(',')))}
    for line in (BASE/'results/end_adjustments.txt').read_text().splitlines():
        p=line.split()
        hist[int(p[0][-1]),int(p[1][-1])]=list(map(int,p[5:]))
    with (V/'registros/pairs.csv').open() as f:
        seen=set()
        for d in DictReader(f):
            n,a,l,r,z,b,off=(int(d[k]) for k in ('n','scale','left','right','pairs','bad','off_grid'))
            assert (n,a,l,r) not in seen
            seen.add((n,a,l,r))
            h=list(map(int,d['histogram_in_fifths'].split()))
            assert b==h[0]==0 and off==0 and sum(h)==z
            if n==13:
                assert z==64260000000000 and h==hist[l,r]
            # n=3,5 are cross-checked against the literal scan inside the C++ program.
        assert seen==set(product((3,5,13),range(1,5),range(2),range(2)))
    W=[1,3]*6+[1]
    row=[W[:i]+[W[i]+W[i+1]]+W[i+2:] for i in range(12)]
    for i,j in combinations(range(12),2):
        t=0 if i>0 else j+1 if j<11 else 1
        assert gcd(row[i][i]*row[j][t]-row[j][i]*row[i][t],10)==1
    assert 10**10*(12*90+66*81)==64260000000000
    print('All 66 duplication-check pairs have invertible minors. Independent count',10**10*(12*90+66*81))
    print('16 length-13 histograms matched. 64260000000000 trace/pair incidences each, zero collisions.')
    print('32 short histograms checked in run_pairs.cpp.')

def score(x,a,b,h,scale=1,desc_ties=True,threshold=3,left=0,right=0):
    # Return the exact numerator of the lift. The target need not be zero.
    P=list(accumulate(h))
    r=[scale*d%a for d in x]
    tie=[int(r[i]==r[i+1] and x[i]%b>x[i+1]%b) for i in range(len(x)-1)]
    delta=[int(s>t)+int(desc_ties)*j for s,t,j in zip(r,r[1:],tie)]
    arcs=[t-s+a*z for s,t,z in zip(r,r[1:],delta)]
    v=a*sum(k*u for k,u in zip(P,delta))-sum(k*u for k,u in zip(h,r))
    assert v==sum(k*u for k,u in zip(P,arcs))-P[-1]*r[-1]
    if desc_ties:
        # Differential VT on the expanded, complemented residue sequence.
        w=[a-1-u for count,u in zip(h,r) for _ in range(count)]+[0]
        dvt=sum(i*((s-t)%a) for i,(s,t) in enumerate(zip(w,w[1:]),1))
        assert v==dvt-(a-1)*P[-1]+a*sum(k*u for k,u in zip(P,tie))
    if left:v-=a*(arcs[0]>=threshold)
    if right:v+=a*(arcs[-1]>=threshold)
    return v

def general():
    cases=[(9,1,(1,4,7,1),3),(4,3,(1,7,1,7),2),
           (5,2,(3,1,3,1),2),(6,1,(5,1,5,1,5),3),
           (3,2,(1,5,5,1,5),0),(5,2,(1,3,1),7)]
    for a,b,W,c in cases:
        q=a*b;n=len(W)
        h=[(c*w-1)%a+1 for w in W]
        if c==7:h[1]+=a
        bins={};nwords=ties=0
        for x in product(range(q),repeat=n):
            t=sum(w*u for w,u in zip(W,x))%q
            raw=score(x,a,b,h)+(c*t)%a
            assert raw%a==0
            k=raw//a%sum(h)
            for i in range(n):
                y=x[:i]+x[i+1:]
                if i and x[i]==x[i-1]:
                    ties+=1
                assert bins.setdefault((t,k,y),x)==x
            nwords+=1
        assert nwords==q**n
        print('CRT',a,b,'weights',*W,'scale',c,'H',sum(h),'all targets, words',nwords,'distinct incidences',len(bins))
    print('Expanded differential VT identity checked on every word above.')

def check(x):
    return sum(int(z)*(1 if i%2==0 else 3) for i,z in enumerate(x))%10

def special():
    h=[2,1]*6+[2]
    def t(s,**opts):
        v=score(list(map(int,s)),5,2,h,**opts)
        assert v%5==0
        return v//5%20
    trace='123123123123'
    example='1231232123123'
    extra='12312392123123'
    digits='0123456789'
    cands=[trace[:i]+d+trace[i:] for i in range(13) for d in digits
           if check(trace[:i]+d+trace[i:])==0]
    assert len(set(cands))==13 and [t(s) for s in cands]==list(range(6,19))
    assert [s[i] for i,s in enumerate(cands)]==list('2802462802462')
    assert all([gtin.recover(y,12)==example==gtin.decode(y,12) for y in (trace,extra)])
    assert len({gtin.baseline(x) for x in cands})==13
    print('Example',trace,extra,'stored 12 ->',example,'gaps 1..13 yield 6..18')
    for why,x,xp,y,opts in [
        ('forget parity on residue ties','55'+'0'*11,'505'+'0'*10,'5'+'0'*11,dict(desc_ties=False)),
        ('left threshold 2','02'+'0'*10+'4','28'+'0'*10+'4','2'+'0'*10+'4',dict(left=1,threshold=2))]:
        assert not check(x) and not check(xp) and x!=xp
        assert all(y in {w[:i]+w[i+1:] for i in range(13)} for w in (x,xp))
        a,b=t(x,**opts),t(xp,**opts)
        orig=t(x,left=opts.get('left',0)),t(xp,left=opts.get('left',0))
        assert a==b and orig[0]!=orig[1]
        print('Negative control',why,x,xp,'share',y,'altered',a,b,'correct',*orig)
    # The integer position moment underlying a related class-screening
    # problem over F5 does not colour this whole linear component.
    x,xp='8080000000004','0820000000004'
    assert not check(x) and not check(xp) and x[1:]==xp[:2]+xp[3:]=='080000000004'
    assert all(sum(i*(int(a)%5) for i,a in enumerate(z,1))==64 for z in (x,xp))
    assert t(x)==3 and t(xp)==5
    print('Ordinary positional moment on F5',x,xp,'moment 64, class 11 modulo 53, actual tags 3 and 5')
    words=set(cands)
    for body in ['0'*12,'090909090909','505050505050','050505050505',
                 '543210123456','000001111100','987654321098','100000000000',
                 '055505555550','455904449994']+[k*12 for k in digits]:
        words.add(body+str(-check(body)%10))
    trials=matches=0
    for x in sorted(words):
        correct=t(x)
        assert gtin.tag(x)==correct
        for a,l,r in product(range(1,5),range(2),range(2)):
            assert gtin.difference_tag(x,a,bool(l),bool(r))==t(x,scale=a,left=l,right=r)
        for i in range(13):
            y=x[:i]+x[i+1:]
            assert gtin.recover(y,correct)==x==gtin.decode(y,correct)
            trials+=1
        for i,d in product(range(14),digits):
            y=x[:i]+d+x[i:]
            assert gtin.recover(y,correct)==x==gtin.decode(y,correct)
            trials+=1
    for y in (trace,extra,'5'*12,'0'*14,'01234567890123','9'*12,'55555055555550','000010000000'):
        if len(y)==12:
            pre={y[:i]+a+y[i:] for i,a in product(range(13),digits)}
        else:pre={y[:i]+y[i+1:] for i in range(14)}
        pre={x for x in pre if not check(x)}
        for label in range(-1,21):
            originals=[x for x in pre if t(x)==label]
            assert len(originals)<=1
            assert gtin.recover(y,label)==gtin.decode(y,label)==next(iter(originals),None)
            matches+=1
    print('Decimal words',len(words),'all digit positions and edit choices',trials,'labels vs direct enumeration',matches)
    # Distinct output partitions even after any permutation of the 20 names.
    def even(d):return str(d+(d%2)*5)
    X=[even(u)+even(v)+'0'*10+even((-u-3*v)%5) for u,v in product(range(5),repeat=2)]
    assert len(set(X))==25 and all(check(x)==0 for x in X)
    signatures=set()
    for a,l,r in product(range(1,5),range(2),range(2)):
        val=[t(x,scale=a,left=l,right=r) for x in X]
        signatures.add(tuple(i==j for i,j in combinations(val,2)))
    assert len(signatures)==16
    print('Distinct equality patterns on 25 even words',len(signatures))
    # A different purpose. A small witness spanning all output names.
    # This set alone does not distinguish all of the partitions.
    low=sorted({y[:i]+d+y[i:] for m in '2468' for y in (m+'0'*11,)
                 for i in range(13) for d in '02468' if check(y[:i]+d+y[i:])==0})
    assert len(low)==48
    low_patterns=set()
    for a,l,r in product(range(1,5),range(2),range(2)):
        val=[t(x,scale=a,left=l,right=r) for x in low]
        assert set(val)==set(range(20))
        low_patterns.add(tuple(i==j for i,j in combinations(val,2)))
    assert len(low_patterns)==10
    print('48 even originals from 4 traces attain all 20 labels under each rule. Equality patterns there:',len(low_patterns))

if __name__=='__main__':
    histograms();special();general()
    print('PASS score, decoder, histograms and negative controls')

