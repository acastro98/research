"""Short offline checks on the certificates printed in the article. Standard library only."""
import json
from pathlib import Path
from fractions import Fraction
from zones import decide, pareto, literal
from reductions import main as reductions

def data():
    return json.loads(Path(__file__).with_name('certificates.json').read_text(encoding='utf-8'))

def contacts(ex):
    """The masses in these particular quotient examples are distinct before erasure."""
    pairs=[tuple(p) for p in ex['contacts']]
    supply=ex['supply']
    sizes={a for p in pairs for a in p}
    assert len(sizes)==len(pairs)-1 and sum(sizes)==442
    yield supply, sorted(sizes-{supply})
    for a,b in pairs:
        assert a<b
        left=sizes-{a,b,supply}
        if b==supply:
            yield a+b, sorted(left)
        else:
            assert supply!=a
            yield supply, sorted(list(left)+[a+b])

def box(parts,eps):
    scores=[]
    for root,outside in parts:
        assert root+sum(outside)==442
        unresolved=root+sum(a for a in outside if 2*a*eps>=1)
        scores.append(max([unresolved]+[a for a in outside if 2*a*eps<1]))
    return [scores[0],max(scores)]

def check(d):
    W=d['total']
    b=d['largest_branches']
    child=d['largest_children']
    assert W==442 and len(b)==11 and b==sorted(b,reverse=True)
    assert 0<child[0]<b[0] and 0<child[1]<b[1]
    # The envelope uses only ordered masses. Its two extremal witnesses
    # cut at most the two indicated child edges below their top edges.
    for k in (3,5,9,10):
        lower=[]
        for f in range(k//2+1):
            normal=W-sum(b[:k-f])
            lower.append((normal,normal+(b[f] if k>2*f else 0)))
        attained=[]
        for f in ([0] if k==3 else [0,2]):
            rem=[mass-(child[i] if i<f else 0) for i,mass in enumerate(b[:k-f])]
            root=W-sum(b[:k-f])
            assert root>=b[0]
            attained.append((root,root+max(rem)))
        assert pareto(lower)==attained==[tuple(p) for p in d['efficient'][str(k)]]
        print('branch certificate',k,attained)
    assert len(d['examples'])==2
    for m,ex in enumerate(d['examples'],6):
        parts=list(contacts(ex))
        assert len(parts)==m+1
        L=max(max(a) for r,a in parts)
        assert L==ex['largest_outside']
        assert box(parts,0)==ex['scores']
        assert box(parts,Fraction(1,250))==ex['at_004']
        print('joint example',m,'exact',box(parts,0),'at 0.4%',box(parts,Fraction(1,250)))
    assert d['examples'][0]['at_004']==[190,320] and d['examples'][1]['at_004']==[190,261]

def small_witnesses():
    from itertools import combinations
    from hub import pivot_score
    from test_zones import adjacency,compare_losses
    p=[-1,0,1]
    rows=[]
    for cut in (2,4):
        x,s=pivot_score(p,[1]*3,cut)
        assert literal(p,[1]*3,cut)==(2,3)
        rows.append((x,s-x,min(3-x,4-s)))
    assert rows==[(1,2,1),(2,1,1)]
    assert pareto((x,y) for x,y,L in rows)==[(1,2),(2,1)]
    assert pareto((x,-L) for x,y,L in rows)==[(1,-1)]
    print('Three unit weights: (x,y,L)',rows,'only the first row is needed.')

    # h=1, k=2, d=0. Visit every set within the augmented budget.
    core=[-1,0,1,0,3,0,5]
    w=[5,1,4,1,1,1,1]
    feasible=[]
    for k in range(4):
        for edges in combinations(range(1,8),k):
            mask=sum(1<<v for v in edges)
            if max(literal(core+[0],w+[5],mask))<=12:
                feasible.append(edges)
                assert literal(core,w,mask & 127)==(7,12)
    assert feasible==[(1,3,7),(1,5,7)]
    print('Forced internal pair (7,12), two feasible cut sets',feasible)

    # Relabel two erasures. The intact and worst scores alone miss both swaps.
    for w in ([1,2,3],[0,0,0]):
        groups={}
        pair=literal(p,w,6,observe=groups.__setitem__)
        assert compare_losses(adjacency(p),w,6,groups)==2
        groups[1],groups[2]=groups[2],groups[1]
        assert pair==(max(groups[None].values()),max(max(g.values()) for g in groups.values()))
        try:
            compare_losses(adjacency(p),w,6,groups)
        except AssertionError as exc:
            assert exc.args[0][0]=='partition mismatch'
        else:
            raise AssertionError('swapped erasures went undetected')
    print('Swapped loss labels rejected, including when every weight is zero.')

def main():
    if not __debug__:raise SystemExit('Run with assertions enabled.')
    # Test the stated position as well as the maximum in the opening illustration.
    path=[-1,0,1,2]
    for weights,expected in [([4,4,1,1],[8,5,4]),([4,1,4,1],[5,5,5])]:
        allcuts=0b1110
        actual=[literal(path,weights,allcuts^(1<<i))[0] for i in (1,2,3)]
        assert actual==expected and literal(path,weights,allcuts)==(4,max(expected))
        print('opening path',weights,'maximum by restored edge from left',actual)
    reductions()
    parent=[-1,0,0,0,2]
    w=[1,1,1,1,2]
    wins=[m for m in range(0,32,2) if m.bit_count()==2 and
          all(a<=b for a,b in zip(literal(parent,w,m),(3,4)))]
    assert wins==[20] and decide(parent,w,2,3,4)==20
    assert decide(parent,w,2,3,4,scalar=True) is None
    print('five vertices: unique two-cap solution, scalar pruning fails')
    small_witnesses()
    check(data())
    print('Aggregate certificate verified. Physical input has not been used.')

if __name__=='__main__':main()
