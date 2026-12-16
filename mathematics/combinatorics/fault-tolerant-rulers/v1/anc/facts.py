"""Paper examples, boundary counts, failures, ceilings, sensitivity and repairs."""
import csv, io, math, json
from collections import Counter
from itertools import combinations, product
from ledger import ROOT, read, layouts, canonical, reflect, distances, score, outcomes, reconcile

def output(path,data):
    assert (ROOT/path).read_bytes()==data.encode(), path
def csvtext(rows):
    f=io.StringIO()
    csv.writer(f,lineterminator='\n').writerows(rows)
    return f.getvalue()
def validate(s,n,D):
    assert all(type(v) is int for v in s)
    assert len(set(s))==len(s)==n and sorted(s)==list(s)
    assert s[0]==0 and s[-1]==D
def first(s):
    return min(d for d in range(1,s[-1]+1)
               if len({x for x in s if x+d in s})<2 or
               set.intersection(*[{x,x+d} for x in s if x+d in s]))-1

def prefix(s):
    return (sum(1<<x for x in s if x<=6),sum(1<<(87-x) for x in s if x>=81))

def outer(sols):
    # Ordered left and right choices, starting with the endpoints only.
    counts=Counter()
    masks=set()
    for a,b in product(range(1,128,2),repeat=2):
        l=[x for x in range(7) if a>>x&1]
        r=[87-x for x in range(7) if b>>x&1]
        count=math.comb(74,22-len(l)-len(r))
        freq=Counter(y-x for x in l for y in r)
        defect=next((d for d in range(86,80,-1) if freq[d]<2),0)
        counts[defect]+=count
        if not defect: masks.add((a,b))
    assert sum(counts.values())==math.comb(86,20)
    assert sum(counts.values())-counts[86]==math.comb(84,18)
    retained=sorted((a,b) for a,b in masks if a<=b)
    equal=sum(a==b for a,b in retained)
    assert len(masks)==489 and len(retained)==250 and equal==11
    assert all((b,a) in masks for a,b in masks)
    by_mask=Counter(prefix(s) for s in sols if prefix(s)[0]<=prefix(s)[1])
    table=list(csv.reader((ROOT/'scan87.csv').read_text().splitlines()))
    rows=[list(map(int,z)) for z in table]
    assert [tuple(z[:2]) for z in rows]==retained
    for a,b,nodes,leaves,weak,strict in rows:
        assert nodes>=1 and leaves>=weak==by_mask[a,b] and not strict
    assert sum(z[2] for z in rows)==16214738230
    assert sum(z[3] for z in rows)==sum(z[4] for z in rows)==15
    raw=layouts('scan87')
    assert Counter(raw)==Counter(s for s in sols if prefix(s)[0]<=prefix(s)[1])
    print("All 4096 ordered boundaries: 489 survive, 11 fixed, 250 retained,",len(by_mask),"productive.")
    print("First failed lag (0 means passed the six outer tests), oriented sets:",dict(sorted(counts.items())))
    print("Class orientations of the 15 hits matched individually. Calls",sum(z[2] for z in rows))
    return counts

def data():
    x=read('gap')
    assert (x['n'],x['D'],x['target']) == (22,87,86)
    examples=[x['band'][0],x['exact_85'],x['band'][2],x['padded_23']]
    assert x['band']==[examples[0],examples[0],examples[2],examples[2]]
    rows=[['label','n','D','removed','surviving_prefix','missing_through_D']]
    def add(s,tag):
        for pos,losses in outcomes(s).items():
            rows.append([tag,len(s),s[-1],pos,min(losses+[s[-1]+1])-1,' '.join(map(str,losses))])
    for s,D,r,n in zip(examples,(86,87,88,87),(85,85,87,86),(22,22,22,23)):
        validate(s,n,D)
        assert score(s)==first(s)==r
        add(s,'direct')
        distribution=Counter(min(lost+[D+1])-1 for lost in outcomes(s).values())
        print(n,D,"guaranteed",r,"prefix frequencies",dict(distribution))
    assert [(a,b) for a,b in combinations(examples[1],2) if b-a==86]==[(1,87)]
    repairs=read('repairs')
    reps=[tuple(o['marks']) for o in x['relaxed']]
    assert len(reps)==len(set(reps))==len(repairs)==15
    assert reps==sorted(map(canonical,reps)) and all(reflect(s)!=s for s in reps)
    outer(set(reps)|set(map(reflect,reps)))
    inventory=[]
    for i,(s,rec,fix) in enumerate(zip(reps,x['relaxed'],repairs),1):
        validate(s,22,87)
        assert all(distances(s)[d]>=2 for d in range(1,87))
        damage=[[p,[d for d in lost if d<=86]] for p,lost in outcomes(s).items() if any(d<=86 for d in lost)]
        assert damage==rec['violations']
        assert first(s)==score(s)==rec['guaranteed']==score(reflect(s))
        px,lost=min(damage,key=lambda z:z[1][0])
        lag=lost[0]
        edges=[(a,b) for a,b in combinations(s,2) if b-a==lag]
        assert edges==[(px-lag,px),(px,px+lag)]
        assert fix['index']==i and fix['minimum']==len(fix['sets'][0])
        assert score(sorted(s+tuple(fix['sets'][0])))==86
        hx=f"{sum(1<<j for j in s):022X}"
        inventory.append([i,hx,lag-1,px,lag,fix['sets'][0],len(fix['sets'])])
        add(s,f'class-{i:02d}')
    # Count by (class,removed) and (class,removed,distance).
    assert sum(len(rec['violations']) for rec in x['relaxed'])==40
    assert sum(len(lost) for rec in x['relaxed'] for _,lost in rec['violations'])==52
    assert max(r[2] for r in inventory)==35
    assert inventory[4][2:5]==[35,38,36]
    assert sum(r[6] for r in inventory)==846
    assert sorted(examples[-1])==sorted(reps[0]+(17,))
    print("15 relaxed representatives, 330 literal deletions, all first failures are shared midpoints.")
    table=[]
    gaps=[]
    replay=[]
    exact=brutes=0
    for n in range(4,23):
        strict=read('robust')[n-4]
        weak=read('double')[n-4]
        top=1
        while 80*(2*top+1)<33*n*n and 2*top+1<=math.comb(n,2): top+=1
        for obs in (strict,weak):
            assert [r[:3] for r in obs['queries']]==[[n,h-1,h] for h in range(top,obs['D']-1,-1)]
            sets=[tuple(t) for t in obs['representatives']]
            assert len(sets)==len(set(map(canonical,sets)))==obs['queries'][-1][-1]>0
            assert not any(r[-1] for r in obs['queries'][:-1])
            for s in sets:
                validate(s,n,obs['D'])
                w=distances(s)
                assert all(w[d]>=2 for d in range(1,s[-1]))
                if obs is strict: assert first(s)==score(s)==s[-1]-1
                if n==22 and obs is weak: add(s,'88-double')
        D=strict['D']
        table.append([n,D,len(strict['representatives']),weak['D'],top])
        for a,b,d,*_ in strict['queries']:
            replay.append((a,d))
            if d<14: brutes+=1
        record=read('intervals')[n-4]
        assert record['n']==n and record['D_tight']==D
        band=record['caps']
        assert [q['L'] for q in band]==list(range(n-1,D+1))
        for d in range(n-1,D+1):
            it=[z for z in band if z['L']==d]
            assert len(it)==1
            q=it[0]
            if q['R']==d-1:
                validate(q['marks'],n,d)
                assert first(q['marks'])==score(q['marks'])==d-1
                exact+=1
            else:
                assert q['marks']==examples[0] and q['R']==score(q['marks'])==85
                gaps.append((n,d))
    assert len(replay)==108 and gaps==[(22,87)] and (22,87) not in replay
    runs=[tuple(map(int,row[:2])) for row in list(csv.reader((ROOT/'upper.csv').read_text().splitlines()))[1:]]
    assert runs==[(22,87)]+[p for p in replay if p[1]>=14]
    print('Exact spans with positive witnesses:',exact,'holes:',gaps)
    print('108 descending queries:',brutes,'brute force,',108-brutes,'scanner, plus the 87 query.')
    print('Saved upper rows, including 87:',len(runs),'(excludes small brute-force queries).')
    output('deletions.csv',csvtext(rows))
    return {'examples':examples,'maxima':table,'inventory':inventory,
            'best':list(reps[4]),'positives':exact,'small':brutes}


def tables():
    mat=data()
    output('numbers.json',json.dumps(mat,separators=(',',':'),indent=1)+'\n')

def sensitivity():
    D=87
    dat=ROOT
    a,b,c,t=read('numbers')["examples"]
    assert b[-1]==87 and score(b)==85 and distances(b)[86]==1
    replace=tuple(sorted((set(b)-{5})|{86}))
    assert len(replace)==22 and distances(replace)[86]==2 and score(replace)==47
    assert all(86 not in z for z in outcomes(replace).values())
    print("Replace 5 by 86 in Table 1, middle row. G = 47 and 86 survives all 22 deletions.")
    print(*replace)
    # Enumerate from scratch, assuming nothing beyond two occupied endpoints.
    def masks(s):
        return sum(1<<x for x in s if x<=6),sum(1<<(D-x) for x in s if x>=81)
    outer=set()
    for a,b in product(range(1,128,2),repeat=2):
        marks=tuple(i for i in range(7) if a>>i&1)+tuple(D-i for i in range(6,-1,-1) if b>>i&1)
        w=distances(marks)
        if w[85]<2 and all(w[d]>=2 for d in (81,82,83,84,86)):
            assert a%16==b%16==11 and w[85]==1
            outer.add((a,b))
    assert all((b,a) in outer for a,b in outer)
    expected=sorted((a,b) for a,b in outer if a<=b)
    rows=list(csv.reader((dat/'omit85.csv').read_text().splitlines()))
    assert rows[0]==['left','right','nodes','weak']
    stats=[tuple(map(int,z)) for z in rows[1:]]
    assert len(expected)==len(stats)==24 and sorted(r[:2] for r in stats)==expected
    raw=layouts('omit85')
    assert len(raw)==sum(r[-1] for r in stats)==1
    for a,b,count,w in stats:
        assert count>0 and w==sum(masks(s)==(a,b) for s in raw)
    s=raw[0]
    assert len(s)==len(set(s))==22 and tuple(sorted(s))==s and s[0]==0 and s[-1]==D
    for layout in [s,reflect(s)]:
        w=distances(layout)
        assert w[85]==1 and all(w[d]>=2 for d in (*range(1,85),86))
        assert score(layout)==39
    assert [(x,y) for x,y in combinations(s,2) if y-x==40]==[(0,40),(40,80)]
    assert 40 in outcomes(s)[40]
    print("With multiplicity 1 at 85 and >=2 at the other required distances:")
    print(len(outer),"ordered boundaries,",len(expected),"blocks,",sum(t[2] for t in stats),"calls.")
    print("One additional class, lost distance 40 after removing 40. G = 39.")
    oriented=layouts('layers85')
    assert len(oriented)==2 and set(oriented)=={s,reflect(s)}
    mass=reconcile(22,87,(dat/'layers85.csv').read_text(),oriented,start=(4,16),exempt=(85,))
    assert sum(mass.values())==math.comb(80,16)
    assert all(set(layout)&(set(range(4))|set(range(84,88)))=={0,1,3,84,86,87} for layout in oriented)
    print('Layer audit excluding 85:',mass,'total',sum(mass.values()))
    # Only a witness, checked with absolute differences even on unsorted sets.
    found=layouts('example83')
    assert len(found)==1
    for candidate in found:
        assert len(candidate)==len(set(candidate))==22 and tuple(sorted(candidate))==candidate
        assert candidate[0]==0 and candidate[-1]==87 and score(candidate)==83
        assert all(86 not in z for z in outcomes(candidate).values())
        assert distances(candidate)[84]==0 and distances(candidate)[85]==1 and distances(candidate)[86]==2
        for x in candidate:
            gaps=set(range(1,88))-{abs(y-z) for y,z in combinations(set(candidate)-{x},2)}
            assert min(gaps)==84 and 86 not in gaps
            assert sorted(gaps)==outcomes(candidate)[x]
        print("G = 83 witness, all 22 deletions verified.",*candidate)
    assert masks(candidate)==(19,115)
    assert len(outer)==43 and masks(s)==(27,91)
    mask=format(sum(1<<p for p in s),'022X')
    assert mask=='DB4920012001200120481B'
    # A boundary pair selected by numerical order need not choose the smaller tuple.
    t=reflect(s)
    assert t<s and masks(t)==(91,27)
    assert format(sum(1<<p for p in t),'022X')=='D8120480048004800492DB'
    assert [(x,y) for x,y in combinations(t,2) if y-x==40]==[(7,47),(47,87)]
    assert 40 in outcomes(t)[47]
    print('Ordered boundary',mask,'delete 40. Smaller tuple D8120480048004800492DB delete 47. Both lose 40.')
    paper=json.dumps({'witness':candidate,'mask':mask},indent=1)+'\n'
    dest=ROOT/'sensitivity.json'
    assert dest.read_text()==paper
    print("Given both exclusions, maximum G with distance 86 protected = 83.")

def shorten():
    def edges(S,d):
        return [(x,x+d) for x in sorted(S) if x+d in S]

    s=set(read('numbers')['examples'][2])
    assert len(s)==22 and score(sorted(s))==87
    total=0
    for end,d,unique,choices,e,other in [(88,86,(1,87),{86},36,(39,75)),(0,85,(2,87),{3,86},28,(4,32))]:
        t=s-{end}
        assert max(t)-min(t)==87
        vacant=set(range(min(t),max(t)+1))-t
        assert len(vacant)==67
        assert edges(t,d)==[unique] and edges(t,e)==[other]
        good={y for y in vacant if len(edges(t|{y},d))>=2}
        assert good==choices
        assert all(edges(t|{y},e)==[other] for y in good)
        for y in vacant:
            a=sorted(t|{y})
            assert score([x-a[0] for x in a])<86
            total+=1
        print('Remove',end,'lag',d,'only',unique,'replacements',sorted(choices),
              'lag',e,'still only',other)
    print(total,'endpoint relocations fail. This is a local check only.')

def repairs():
    record=read('repairs')
    raw=list(csv.DictReader((ROOT/'repairs.csv').read_text().splitlines()))
    sets=read('gap')['relaxed']
    assert len(record)==len(sets)==len(raw)==15
    total=valid=ones=deletions=0
    for i,(rec,y,z) in enumerate(zip(record,sets,raw),1):
        S=y['marks']
        assert score(S)<86
        vacant=sorted(set(range(88))-set(S))
        assert len(vacant)==66
        for j in (1,2):
            hit=[]
            for t in combinations(vacant,j):
                total+=1
                deletions+=len(S)+j
                if score(sorted(S+list(t)))>=86:hit.append(list(t))
            if hit:break
        assert hit==rec['sets'] and rec['minimum']==j==int(z['minimum_additions']) and rec['index']==i
        assert hit==[list(map(int,q.split())) for q in z['all_minimum_additions'].split(' | ')]
        assert int(z['ways'])==len(hit)
        assert int(z['class'])==i and list(map(int,z['first_solution'].split()))==hit[0]
        valid+=len(hit)
        ones+=j==1
    assert (ones,total,deletions,valid)==(10,11715,280170,846)
    print('Repair tests, literal deletions',deletions)
    print(total,'sets of additions checked by deleting every single sensor')
    print(ones,'classes need one extra site and',len(record)-ones,'need two')
    print(valid,'minimum repairs across the 15 fixed orientations')
