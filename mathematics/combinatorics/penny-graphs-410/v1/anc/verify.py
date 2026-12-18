"""Verify the construction, finite and asymptotic arithmetic, and controls.
Run python3 -I -B anc/verify.py with Python 3.9 or later, standard library only.
"""
import json
import sys
from pathlib import Path
from copy import deepcopy
from collections import defaultdict, Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product, combinations

if not __debug__:
    raise RuntimeError("Run without -O")
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import audit
from construct import table, make
def reject(name,fn,expected):
    try:
        fn()
    except ValueError as ex:
        assert expected in str(ex),(name,ex)
        print('Rejected',name,'-',str(ex))
    else:
        raise AssertionError('false acceptance '+name)

def check_patches(B,E,marks):
    # The origin of a join representative ranges over the whole lattice.
    # Generate it from both incidences. Only multiplicity two is retained.
    for M in (1,2,3,7):
        inc = Counter()
        for x,y in product(range(M),repeat=2):
            for ids,ports,k in B:
                inc.update((x,y,i) for i in ids)
                inc.update((x+a,y+b,i) for i,a,b,l in ports)
        assert all(w==1 if i<392 else w in (1,2) for (x,y,i),w in inc.items())
        sites = {(x,y,i) for (x,y,i),w in inc.items() if i<392 or w==2}
        chosen = {(x,y,i) for x,y,i in sites if i in marks}
        assert len(sites)==M*(410*M-4) and len(chosen)==M*M*128
        assert {k for (x,y,k) in sites if not 0<=x<M or not 0<=y<M} == set()
        # Explicit contact counts of the induced subgraphs for small M.
        edge = defaultdict(list)
        for i,j,a,b in E:
            edge[i].append((j,a,b))
        contacts = 0
        for x,y,i in sites:
            for j,a,b in edge[i]:
                q = x+a,y+b,j
                if q in sites:
                    contacts += 1
                    assert (x,y,i) not in chosen or q not in chosen
        print('Square',M,'N',len(sites),'h',len(chosen),'contacts',contacts)
    for M in (138,139):
        N,h = M*(410*M-4),M*M*128
        assert 69*N-221*h == 2*M*(M-138)
        assert (N,h,69*N-221*h) == ((7921054,2473088,278) if M==139 else (7807488,2437632,0))
        print('Formula',M,'N',N,'h',h,'margin',69*N-221*h)
    assert Fraction(69,221)-Fraction(128,410)==Fraction(1,45305)

def main():
    data = HERE / 'cell.json'
    obj = json.loads(data.read_text(encoding='ascii'))
    raw = ''.join(' '.join(map(str,row))+'\n' for row in obj['rows']).encode('ascii')
    dots = (' '.join(map(str,obj['marks']))+'\n').encode('ascii')
    assert table().encode('ascii') == raw
    assert sha256(raw).hexdigest()=='af0fa5b30c28185a37d8b2ecdea90ab263cdec04d729824f194f3ab8f6e5f19a'
    assert sha256(dots).hexdigest()=='c62125669d6b028b45ea0bba7cb359153dc6487e1a9d1a614e1d34b6cf17fb5f'
    print('Exact regeneration and digests OK')
    P,D,U,V,B,marks = audit.read(data)
    outcome = audit.verify(P,D,U,V,B,marks,True,True)
    print(outcome)
    assert (outcome['score'],outcome['loss_at_most_per_side_length'])==(2,4)
    assert outcome['total_contacts']==966 and outcome['shifts']==(1,1)
    assert [len(set(i)&set(marks)) for i,_,_ in B]==[k for _,_,k in B]
    special = sorted((i,x,y) for ids,ports,k in B for i,x,y,l in ports if x or y)
    assert special==[(397,1,0),(400,0,-1),(401,0,-1),(406,-1,0)]
    print('Nonzero incidences',special)
    assert len(B)==12 and len(P)==410 and D==2808
    assert list(i for ids,ports,k in B for i in ids)==list(range(392))
    assert outcome['cap']==128 and outcome['joins']==18 and outcome['marked']==128
    assert outcome['counts']==[((0,0),952),((0,1),6),((1,0),8)]
    assert U==(48438,2574,0,0,-1170,78,0,0) and V==(-18954,1638,0,0,-30654,-1638,0,0)
    for p in P:
        for c,h in [(p[:4],17),(p[4:],8)]:
            assert audit.magnitude(audit.box(c,2**60))<=D*h*2**60
    names = 'XYGCxygcBLbl'   # lower case indicates a half-turn
    joins = defaultdict(list)
    for t,(ids,ports,k) in zip(names,B):
        for r,(h,x,y,l) in enumerate(ports):
            joins[h].append((t+str(r),x,y))
        print(t,'marks',*[j-ids[0] for j in ids if j in marks])
    for h in sorted(joins):
        a,b=joins[h]
        assert a[1:]==(0,0)
        print(h,a[0],b[0],'second block offset',-b[1],-b[2])
    for c,expected in zip('XYGCBL',[71,69,81,80,65,65]):
        p = make(c)
        edges = sum((x-y).norm()==type(x)(1) for x,y in combinations(p.pts,2))
        assert edges==expected
        print(c,len(p.pts),'interiors',edges,'internal edges')
    _,E = audit.contacts(P,D,U,V)
    check_patches(B,E,set(marks))
    def verify(p=P,b=B,s=marks):
        audit.verify(p,D,U,V,b,s,True)
    bad = P.copy()
    bad[1] = P[31]
    reject('distinct labels, identical position',lambda:audit.contacts(bad,D,U,V),'overlap')
    bad = P.copy()
    bad[1] = audit.shift(P[31],1,U,0,V)
    reject('coincidence across a period',lambda:audit.contacts(bad,D,U,V),'overlap')
    b = deepcopy(B)
    b[9][1][0] = (397,-1,0,319)
    reject('flipped boundary offset',lambda:verify(b=b),'bad local link')
    b = deepcopy(B)
    b[0][1][0] = (392,0,0,24)
    assert audit.equals_distance(P[392],P[24],3,D)
    # Allow a loose local cap, isolating the missing actual edge.
    b[0] = (*b[0][:2],11)
    reject('wrong opposite endpoints',lambda:verify(b=b),'missing actual joint edge')
    b = deepcopy(B)
    b[0] = (*b[0][:2],9)
    reject('unattainable smaller cap',lambda:verify(b=b),'understated local cap')
    reject('marked unit pair',lambda:verify(s=[1]+marks[1:]),'marked collision')
    print('PASS 64/205 < 69/221')

if __name__=='__main__':
    main()
