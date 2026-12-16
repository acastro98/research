"""Literal, small verification of the by-aperture and uniqueness tables.
None of the routines from the search or the ledger are imported.
"""
from pathlib import Path
from itertools import combinations
from collections import Counter
import csv, io, json, hashlib, math
from itertools import product
from fractions import Fraction
from math import comb
if not __debug__: raise SystemExit("Enable assertions.")
ROOT=Path(__file__).resolve().parent
def read(key):
    return json.loads((ROOT/(key+'.json')).read_text(encoding='ascii'))
def losses(s,n,D):
    assert len(s)==len(set(s))==n and min(s)==0 and max(s)==D
    assert tuple(sorted(s))==tuple(s) and all(type(x)==int for x in s)
    target=set(range(1,D+1))
    return {x:sorted(target-{abs(a-b) for a,b in combinations(set(s)-{x},2)}) for x in s}
def score(loss):return min(d for ds in loss.values() for d in ds)-1
def mask(s):return format(sum(1<<x for x in s),'X')
def other(s):return tuple(s[-1]-x for x in reversed(s))
def canonical(s):return min(s,other(s))
def two(s):
    f=Counter(abs(a-b) for a,b in combinations(s,2))
    return all(f[d]>=2 for d in range(1,s[-1]))
def run():
    data=read('numbers')
    e=data['examples']
    assert [score(losses(s,n,d)) for s,n,d in zip(e,[22,22,22,23],[86,87,88,87])]==[85,85,87,86]
    assert {x:v for x,v in losses(e[1],22,87).items() if v}=={0:[87],1:[86],87:[86,87]}
    print('Main examples, including all endpoint losses, 89 tests. G = 85, 85, 87, 86.')
    D=88
    classes=sorted(tuple(s) for s in read('double')[-1]['representatives'])
    assert len(classes)==4 and len(set(classes+list(map(other,classes))))==8
    out=[]
    for s in classes:
        assert canonical(s)==s and two(s)
        missing=losses(s,22,D)
        g=score(missing)
        assert score(losses(other(s),22,D))==g
        bad=[x for x in s if g+1 in missing[x]] if g<87 else []
        if bad:
            assert len(bad)==1
            x=bad[0]
            assert [(a,b) for a,b in combinations(s,2) if b-a==g+1]==[(x-g-1,x),(x,x+g+1)]
        out.append([mask(s),g,bad[0] if bad else None,g+1 if bad else None])
    assert [row[1:] for row in out]==[[26,32,27],[33,34,34],[12,35,13],[87,None,None]]
    assert list(classes[-1])==e[2] and read('robust')[-1]['representatives']==[e[2]]
    print('D=88, 8 orientations, 176 deletions. Rows (mask,G,delete,lose)',out)
    pairs={}
    count_deletions=0
    upper=[]
    for n,dn,cn,wn,bn in data['maxima']:
        assert 4<=n<=22 and bn==max(d for d in range(1,n*n) if 2*d-1<=math.comb(n,2) and 80*(2*d-1)<33*n*n)
        upper.extend((n,d) for d in range(dn,bn+1))
        choices={c['L']:c for c in read('intervals')[n-4]['caps']}
        for d in range(n-1,dn+1):
            t=choices[d]
            if (n,d)==(22,87):
                assert t['R']==85
                continue
            assert score(losses(t['marks'],n,d))==t['R']==d-1
            pairs[n,d]=tuple(t['marks'])
            count_deletions+=n
    assert len(upper)==len(set(upper))==108 and sum(d<14 for n,d in upper)==9
    assert (22,87) not in upper and len(pairs)==480 and count_deletions==8351
    print('108 upper cases, 9 below 14. Checked 480 positive witnesses, 8351 deletions.')
    stream=io.StringIO()
    write=csv.writer(stream,lineterminator='\n').writerow
    write(['D','population','occupied_sites'])
    reached=set()
    for d in range(3,89):
        s=min((v for (k,h),v in pairs.items() if h==d),key=len,default=None)
        if s is None:
            assert d==87
            s=tuple(e[-1])
        write([d,len(s),' '.join(map(str,s))])
        for n in range(len(s),min(22,d+1)+1):
            filled=sorted(list(s)+sorted(set(range(d+1))-set(s))[:n-len(s)])
            assert score(losses(filled,n,d))==d-1
            reached.add((n,d))
    assert reached==set(pairs)
    print('One witness per aperture 3..88. Adding vacant sites reconstructs all 480 positive cases through n=22.')
    oriented=sorted(map(tuple,read('layouts')['layers']))
    assert len(oriented)==len(set(oriented))==30 and sorted(map(other,oriented))==oriented
    raw=''.join(mask(s)+'\n' for s in oriented)
    h=hashlib.sha256(raw.encode('ascii')).hexdigest()
    assert h=='d2cd421e25559534fbc2c7951067fc80f676bb9f02505ec9ba4394f1b136ffd7'
    for s in oriented:
        assert two(s) and score(losses(s,22,87))<=35
    assert [mask(s) for s in oriented if canonical(s)==s]==[row[1] for row in data['inventory']]
    print('D=87, 30 ordered coordinate tuples, 660 deletions. SHA-256 of hex lines',h)
    return {'unique.json':json.dumps(out,indent=2)+'\n','by-aperture.csv':stream.getvalue()}

def check_blocks(d, text, placements):
    rows = [list(map(int, row)) for row in csv.reader(text.splitlines())]
    blocks = []
    for a,b in product(range(1,128,2),repeat=2):
        if a>b:
            continue
        fringe = [x for x in range(7) if a>>x&1] + [d-x for x in range(7) if b>>x&1]
        w = Counter(abs(x-y) for x,y in combinations(fringe,2))
        if all(w[g]>=2 for g in range(d-6,d)):
            blocks.append((a,b))
    assert len(blocks)==250 and blocks==[tuple(z[:2]) for z in rows]
    weak,robust = Counter(),Counter()
    solutions,strict = set(),set()
    for line in placements:
        s=tuple(line)
        assert len(s)==22 and s==tuple(sorted(set(s))) and s[0]==0 and s[-1]==d
        assert s not in solutions
        solutions.add(s)
        a=sum(1<<x for x in s if x<=6)
        b=sum(1<<(d-x) for x in s if d-x<=6)
        assert (a,b) in blocks
        w=Counter(y-x for x,y in combinations(s,2))
        assert min(w[g] for g in range(1,d))>=2
        weak[a,b]+=1
        holes=[set(range(1,d))-{abs(x-y) for x,y in combinations(set(s)-{t},2)} for t in s]
        if all(not gaps for gaps in holes):
            robust[a,b]+=1
            strict.add(s)
    for a,b,nodes,leaves,w,t in rows:
        assert nodes>=1 and leaves>=w==weak[a,b] and t==robust[a,b]
    assert sum(row[2] for row in rows)=={87:16214738230,88:10285187412}[d]
    reflect=lambda s:tuple(d-x for x in s[::-1])
    oriented=solutions|set(map(reflect,solutions))
    reps=sorted([s for s in oriented if s<=reflect(s)])
    masks=[format(sum(1<<x for x in s),"X") for s in reps]
    if d==87:
        want=[row[1] for row in read('numbers')["inventory"]]
        assert len(weak)==10 and not strict and len(oriented)==30
    else:
        want=[row[0] for row in read('unique')]
        assert len(strict)==1 and len(oriented)==8
        assert min(next(iter(strict)),reflect(next(iter(strict))))==reps[-1]
    assert masks==want
    print("D",d,"blocks",len(blocks),"scanner placements",len(solutions),"strict",len(strict),
          "oriented closure",len(oriented),"weak classes",len(reps))

def verify():
    for name,value in run().items():
        assert (ROOT/name).read_bytes()==value.encode('ascii')
    for d in (87,88):
        key='scan'+str(d)
        check_blocks(d,(ROOT/(key+'.csv')).read_text(),read('layouts')[key])
    assert 2**63<comb(86,20)<2**64
    assert sum(comb(87,i) for i in range(19))<2**64
    assert 3*Fraction(22,7)/398 < Fraction(1,40)
    assert Fraction(80*199,33)+Fraction(39,20)==Fraction(319687,660)>22**2
    print("Unsigned row bounds and the D=100 refinement checked using integers and fractions.")
