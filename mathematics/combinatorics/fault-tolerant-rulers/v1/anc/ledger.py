"""Literal checks of recorded mathematics, independent of both search kernels.
No imports from the enumerators. Use verify.py --quick for the full set of
consistency checks. These are necessary but insufficient for exclusion.
"""
from pathlib import Path
from collections import Counter
import math, io, csv, json
from itertools import product, combinations
from math import comb
from io import StringIO

if not __debug__:
    raise SystemExit("Assertions required. Run Python without -O.")

ROOT = Path(__file__).resolve().parent

def read(name):
    return json.loads((ROOT / (name+'.json')).read_text(encoding="ascii"))

def layouts(name):
    return [tuple(t) for t in read('layouts')[name]]

def reflect(s):
    return tuple(s[-1] - x for x in reversed(s))

def canonical(s):
    return min(s, reflect(s))

def distances(s):
    return Counter(y-x for x,y in combinations(s,2))

def outcomes(s):
    return {x: sorted(set(range(1,s[-1]+1)).difference(distances(s[:i]+s[i+1:])))
            for i,x in enumerate(s)}

def score(s):
    return min((missing+[s[-1]+1])[0]-1 for missing in outcomes(s).values())

def reconcile(n, D, text, lists, *, start=None, exempt=()):
    if start is None:
        start=(1,n-2)
    assert (start,exempt)==((1,n-2),()) or (n,D,start,exempt)==(22,87,(4,16),(85,))
    assert 3<=D<=87 and D%2 and 2<=n<=min(22,D+1)
    reader=csv.reader(io.StringIO(text))
    assert next(reader)==['depth','remaining','entered','lag_cut','pair_cut','failed','emitted']
    rows={}
    for line in reader:
        j,r,*values=map(int,line)
        assert 1<=j<=(D+1)//2 and 0<=r<=min(n-2,D+1-2*j)
        assert len(values)==5 and min(values)>=0 and values[0]+values[1]>0 and (j,r) not in rows
        # Both admitted starts are reflection-invariant at odd D and retain
        # both orientations. Even a failed child has n-r occupied sites.
        # An odd-sized partial set cannot be fixed by x -> D-x.
        if (n-r) % 2:
            assert all(x % 2 == 0 for x in values), ('parity',j,r,values)
        rows[j,r]=values
    mass=Counter()
    expected=Counter({start:1})
    by_depth=Counter()
    for j in range(1,(D+3)//2):
        space=D+1-2*j
        for r in range(min(n-2,space)+1):
            v,cut,cost,bad,good=rows.get((j,r),(0,)*5)
            assert v+cut==expected.pop((j,r),0), (j,r,v,cut)
            assert cost+bad+good<=v
            if r==0:
                assert v==bad+good and cost==0
                by_depth[j]+=good
            else:
                assert bad==good==0 and space>=2
                for i in [0,1,2]:
                    if 0<=r-i<=space-2:
                        expected[j+1,r-i]+=comb(2,i)*(v-cost)
            if cut: assert j>start[0]
            if cost:
                t=n-r
                assert comb(n,2)-comb(t,2)<2*(D-1) # necessary, not sufficient, for a budget cut
            for key,number in zip(('long','budget','terminal','double'),(cut,cost,bad,good)):
                mass[key]+=number*comb(space,r)
    assert not expected
    assert sum(mass.values())==comb(D+1-2*start[0],start[1])
    assert len(lists)==len(set(lists))==mass['double']
    assert by_depth==Counter(1+max(min(x,D-x) for x in s) for s in lists)
    for s in lists:
        assert len(set(s))==len(s)==n and tuple(sorted(s))==s and s[0]==0 and s[-1]==D
        w=distances(s)
        assert all(w[d]>=2 for d in range(1,D) if d not in exempt)
    assert set(lists)==set(map(reflect,lists))
    if exempt:
        assert all(set(s).intersection({0,1,2,3,84,85,86,87})=={0,1,3,84,86,87} for s in lists)
    return dict(mass)


def audit(root=ROOT):
    n,D=22,87
    marks=layouts('layers')
    mass=reconcile(n,D,(root/'layers.csv').read_text(),marks)
    print("86 choose 20 =",comb(86,20))
    print("layer accounting",mass)
    assert set(marks)==set(map(reflect,marks))
    reps=sorted(set(map(canonical,marks)))
    archive=read('gap')
    expected=[tuple(o['marks']) for o in archive['relaxed']]
    assert reps==expected
    assert sorted(map(canonical,layouts('scan87')))==reps
    assert all(s!=reflect(s) for s in reps)
    scores=[score(s) for s in marks]
    print(len(marks),'oriented sets,',len(reps),'classes,',sum(x>=86 for x in scores),'strict')
    print(len(marks)*n,'single deletions, maximum robust range',max(scores))
    assert len(marks)==30 and len(reps)==15 and max(scores)==35
    for s,record in zip(reps,archive['relaxed']):
        damage=[[x,[d for d in lost if d<D]] for x,lost in outcomes(s).items() if any(d<D for d in lost)]
        assert damage==record['violations']
    print('Record checks passed. Counting alone cannot validate a pruning rule.')
    totals={key:format(v,',') for key,v in mass.items()}
    totals['total']=format(comb(86,20),',')
    data=json.dumps(totals,sort_keys=True,indent=2)+'\n'
    dest=ROOT/'balance.json'
    assert dest.read_text()==data

def mutate(raw,k):
    rows=list(csv.reader(StringIO(raw)))
    seen=[]
    for row in rows[1:]:
        j,r,v,a,b,fail,hit=map(int,row)
        if (j,r) in {(42,1),(43,1)}:
            t=k*(-1 if j==42 else 2)
            v1,a1,b1=v+t,a-t,b+t
            assert min(v1,a1,b1)>=0 and v1+a1==v+a and v1-b1==v-b
            row[2:5]=map(str,(v1,a1,b1))
            seen.append((j,comb(88-2*j,r),v1,a1,b1))
    assert [(j,w) for j,w,*_ in seen]==[(42,4),(43,2)]
    assert sum(w*(-k if j==42 else 2*k) for j,w,*_ in seen)==0
    data=StringIO()
    csv.writer(data,lineterminator='\n').writerows(rows)
    return data.getvalue(),seen

def trial(root=ROOT):
    for suffix,opt,counts in [('',{},(298,142)),('85',dict(start=(4,16),exempt=(85,)),(263,125))]:
        raw=(root/f'layers{suffix}.csv').read_text()
        lists=layouts('layers'+suffix)
        actual=reconcile(22,87,raw,lists,**opt)
        rows=[list(map(int,t)) for t in list(csv.reader(StringIO(raw)))[1:]]
        odd=[row for row in rows if (22-row[1])%2]
        assert (len(rows),len(odd))==counts and all(v%2==0 for t in odd for v in t[2:])
        print('layers'+suffix,'rows',len(rows),'odd-population rows',len(odd),'entered',sum(t[2] for t in rows),'mass',actual)
        if suffix: continue
        for k in (1,2):
            changed,seen=mutate(raw,k)
            print('multiplier',k,'(depth, weight, entered, lag cut, pair cut)',seen)
            assert raw!=changed
            if k==1:
                try: reconcile(22,87,changed,lists)
                except AssertionError as e:
                    assert e.args[0][:3]==('parity',42,1)
                    print('Revised reconciliation rejects the unit mutation on parity at (42,1).')
                else: raise AssertionError('The unit mutation passed')
            else:
                assert reconcile(22,87,changed,lists)==actual
                print('Twice the mutation passes parity and reconciliation. These checks do not certify traversal.')
    # An even selected population need not give even counts. The root is fixed.
    # An odd final population need not mean odd r. This valid n=3 run has
    # a symmetric root with r=1 rejected on budget.
    sample='depth,remaining,entered,lag_cut,pair_cut,failed,emitted\n1,1,1,0,1,0,0\n'
    assert reconcile(3,3,sample,[])['budget']==2
    for args in [(3,4,sample,[],{}),(3,3,sample,[],{'start':(2,0)})]:
        try: reconcile(*args[:4],**args[4])
        except AssertionError: pass
        else: raise AssertionError('unsupported domain accepted')
    print('Odd n control and unsupported-start / even-D guards pass.')


def damage_tests():
    raw=(ROOT/'layers.csv').read_text()
    lists=layouts('layers')
    assert reconcile(22,87,raw,lists)['double']==30
    lines=raw.splitlines()
    tests=[
        ('missing cell','\n'.join(lines[:-1]),lists),
        ('duplicate cell',raw+lines[2]+'\n',lists),
        ('wrong transition',raw.replace('2,19,0,2,0,0,0','2,19,0,3,0,0,0',1),lists),
        ('missing reflection',raw,lists[:-1]),
        ('duplicate witness',raw,lists[:-1]+lists[:1]),
        ('wrong aperture',raw,lists[:-1]+[lists[-1][:-1]+(88,)]),
    ]
    for name,text,sets in tests:
        try:
            reconcile(22,87,text,sets)
        except AssertionError:
            print("Rejected:",name)
        else:
            raise AssertionError(name)
    print('Integrity tests exercise transcription errors. No ledger authenticates the reason for pruning.')
