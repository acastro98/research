"""Independent finite tests of the two-cap proofs, thresholds and benchmark counting rules."""
from collections import Counter
from itertools import product,combinations
from fractions import Fraction
import random
from zones import (cutset,children_of,masses,literal,decide,frontier,exact_frontier,
                   hub_bound,nominal_minimum,pareto)
from hub import pivot_score,projection
from certify import spectrum
from benchmark import graph,lowlink

def shapes(maxn):
    # All rooted unordered tree shapes as multisets of smaller rooted shapes.
    all_shapes=[(1,())]
    yield ()
    def forest(start,remaining):
        if not remaining:
            yield ()
        else:
            for i in range(start,len(all_shapes)):
                size,sub=all_shapes[i]
                if size>remaining:break
                for tail in forest(i,remaining-size):
                    yield (sub,)+tail
    for n in range(2,maxn+1):
        block=list(forest(0,n-1))
        assert len(set(block))==len(block)
        all_shapes.extend((n,t) for t in block)
        yield from block

def parent(tree):
    p=[]
    def visit(t,u):
        j=len(p)
        p.append(u)
        for sub in t:visit(sub,j)
    visit(tree,-1)
    return p

def components_score(p,w,mask):
    # Separate direct method. Rebuild component labels by edge contractions.
    tags=list(range(len(p)))
    for i in range(1,len(p)):
        if not mask>>i & 1:
            tags[i]=tags[p[i]]
    totals=Counter()
    for z,a in zip(tags,w):totals[z]+=a
    A=max(totals.values())
    B=max([A]+[totals[tags[i]]+totals[tags[p[i]]] for i in cutset(mask)])
    return A,B

def adjacency(p):
    graph=[[] for _ in p]
    for v in range(1,len(p)):
        graph[p[v]].append((v,v))
        graph[v].append((p[v],v))
    return graph

def blocks(graph,w,blocked):
    """Rebuild from the physical tree, including zero-weight vertices."""
    unseen=set(range(len(w)))
    result={}
    while unseen:
        stack=[unseen.pop()]
        group=mass=0
        while stack:
            v=stack.pop()
            group |= 1 << v
            mass += w[v]
            for u,edge in graph[v]:
                if edge not in blocked and u in unseen:
                    unseen.remove(u)
                    stack.append(u)
        result[group]=mass
    return result

def compare_losses(graph,w,mask,signatures):
    selected={v for v in range(1,len(w)) if mask & (1<<v)}
    assert signatures.keys()==selected | {None}, ('wrong loss labels',mask)
    for lost,groups in signatures.items():
        expected=blocks(graph,w,selected-{lost})
        assert groups==expected, ('partition mismatch',mask,lost,groups,expected)
    return len(signatures)-1

def check(p,w,counts,strong=False):
    n=len(p)
    graph=adjacency(p)
    counts['weighted trees']+=1
    H=[Counter() for _ in p]
    Z=[set() for _ in p]
    for mask in range(0,1<<n,2):
        k=mask.bit_count()
        signatures={}
        raw=literal(p,w,mask,observe=signatures.__setitem__)
        checked=compare_losses(graph,w,mask,signatures)
        assert checked==k
        assert raw==components_score(p,w,mask)
        H[k][raw]+=1
        Z[k].add(pivot_score(p,w,mask))
        counts['designs']+=1
        counts['erased signatures']+=checked
    proj=projection(p,w,n-1)
    sub=masses(p,w)
    b=[sub[v] for v in children_of(p)[0]]
    if max(b,default=0)<=w[0]:
        assert spectrum(p,w,n-1)==H
        counts['heavy-root spectra']+=1
    for k in range(n):
        P=pareto(H[k])
        assert pareto(Z[k])==sorted(proj[k])
        for pair,m in proj[k].items():
            assert pivot_score(p,w,m)==pair and m.bit_count()<=k
        assert all(any(a>=x and b0>=y for x,y in hub_bound(b,sum(w),k)) for a,b0 in P)
        assert all(any(a>=x and b0>=y for x,y in proj[k]) for a,b0 in P)
        if max(b,default=0)<=sum(w)-sum(sorted(b,reverse=True)[:k]):
            assert sorted(proj[k])==P
        if sorted(proj[k])!=P:counts['strict projection gaps']+=1
        result=frontier(p,w,k)
        if strong:
            alt=exact_frontier(p,w,k)
            assert [(x,y) for x,y,m in alt]==P
            assert all(m.bit_count()==k and literal(p,w,m)==(x,y) for x,y,m in alt)
            counts['parametric frontiers']+=1
        assert [(a,b0) for a,b0,m in result]==P
        for a,b0,m in result:
            assert m.bit_count()==k and literal(p,w,m)==(a,b0)
            audit=dict(closed=set(),width=0,labels=0)
            assert decide(p,w,k,a,b0,audit=audit) is not None
            counts['supported labels']+=audit['labels']
            counts['max observed width']=max(counts['max observed width'],audit['width'])
            # Every stair corner must be infeasible, not just immediate predecessors.
        prev=sum(w)+1
        for a,b0 in P:
            assert decide(p,w,k,a-1,prev-1) is None
            prev=b0
        assert decide(p,w,k,sum(w),prev-1) is None
        for a in [P[0][0],P[0][0]-1]:
            m=nominal_minimum(p,w,a)
            best=next((i for i,R in enumerate(H) if any(x<=a for x,y in R)),None)
            assert (None if m is None else m.bit_count())==best
            if m is not None:assert literal(p,w,m)[0]<=a
        counts['tree budgets']+=1

def counterexamples():
    p=[-1,0,0,0,2]; w=[1,1,1,1,2]
    all2={tuple(cutset(m)):literal(p,w,m) for m in range(0,1<<5,2) if m.bit_count()==2}
    assert [c for c,(x,y) in all2.items() if x<=3 and y<=4]==[(2,4)]
    assert decide(p,w,2,3,4,scalar=True) is None
    assert decide(p,w,2,3,4)==20
    print('scalar mutation rejected',all2)
    p=[-1,0,1,2,3];w=[1]*5
    assert list(projection(p,w,1)[1])==[(1,5)] and frontier(p,w,1)[0][:2]==(3,5)
    print('light root projection strict for unit P5 k=1: (1,5) vs (3,5)')
    # Two oriented paths with the same four positive parts in different order.
    e=[-1,0,1,2]
    assert literal(e,[4,4,1,1],14)==(4,8) and literal(e,[4,1,4,1],14)==(4,5)
    assert lowlink(graph(3,[(0,1),(0,1),(1,2)]),0)=={2}
    assert decide([-1],[0],0,0,0)==0 and decide([-1],[1],1,1,1) is None
    path=[-1]+list(range(7))
    assert [literal(path,[1]*8,sum(1<<j for j in c)) for c in [(1,4,7),(1,4,5),(3,4,7)]]==[(3,6),(3,4),(3,4)]
    print('same component multiset, local obstruction, parallel edges, zero and invalid budget checks passed')

def main():
    if not __debug__:raise SystemExit('assertions required')
    counterexamples()
    counts=Counter()
    hist=Counter()
    for T in shapes(9):
        p=parent(T)
        n=len(p)
        hist[n]+=1
        # Multi-sets are not deduplicated after weighting.
        for w in product((0,1,3) if n<=5 else (1,),repeat=n):
            check(p,list(w),counts,strong=(n<=4 or n>=6))
    assert list(hist.values())==[1,1,2,4,9,20,48,115,286]
    print('all rooted shapes by order',list(hist.values()),'assignments through n=5 over {0,1,3}, larger orders all unit')
    r=random.Random(16122026)
    for n in range(6,13):
        for j in range(8):
            p=[-1]+[r.randrange(i) for i in range(1,n)]
            w=[r.randrange(15) for i in p]
            check(p,w,counts,strong=True)
    for n in (5,8,11):
        p=[-1]+[r.randrange(i) for i in range(1,n)]
        huge=[(1<<r.randint(160,220))+r.randrange(100) for _ in p]
        rat=[Fraction(a,r.randrange(1,150)) for a in huge]
        for k in range(n):
            for w in (huge,rat):
                P=pareto(literal(p,w,sum(1<<i for i in c)) for c in combinations(range(1,n),k))
                assert P==[(x,y) for x,y,_ in exact_frontier(p,w,k)]
                if w is huge:
                    assert P==[(x,y) for x,y,_ in frontier(p,w,k)]
                counts['extra big integer or rational frontiers']+=1
    assert (counts['weighted trees'],counts['designs'],counts['erased signatures'])==(3102,161981,592753)
    print('Intact and each identified loss: all vertex sets and masses agree.')
    print('validated',sorted(counts.items()))
if __name__=='__main__':main()
