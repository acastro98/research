"""Independent exact counting for heavy-root networks and branch lower certificates."""
from collections import Counter
import math
from benchmark import tree, raw_masks, raw_score
from zones import children_of, masses, cutset, frontier, literal, pareto, hub_bound, nominal_minimum

def spectrum(p,w,K):
    """Count all designs grouped by budget, detached weight and largest first neighbour.
    This uses no feasibility tests or dominance. Requires heavy root.
    """
    child=children_of(p)
    total=masses(p,w)
    assert all(total[v]<=w[0] for v in child[0])
    def attach(u):
        acc=[Counter({(0,0):1})]+[Counter() for _ in range(K)]
        for v in sorted(child[u],key=total.__getitem__):
            side=attach(v)
            merge=[Counter() for _ in range(K+1)]
            for a,x in enumerate(acc):
                if not x: continue
                for b,y in enumerate(side[:K+1-a]):
                    if not y: continue
                    dest=merge[a+b]
                    for (D,q),cnt in x.items():
                        for (E,r),num in y.items():
                            dest[D+E,max(q,r)]+=cnt*num
            acc=merge
        if u:   # edge into u is cut, regardless of earlier assignments below u
            for k in reversed(range(K)):
                for (d,q),count in acc[k].items():
                    acc[k+1][total[u],total[u]-d]+=count
        return acc
    ans=attach(0)
    return [Counter({(total[0]-d,total[0]-d+q):c for (d,q),c in acc.items()}) for acc in ans]

def direct_plan(p,w,k,d):
    sizes=masses(p,w)
    kids=children_of(p)
    heavy=lambda a:sorted(kids[a],key=sizes.__getitem__,reverse=True)
    branches=heavy(0)
    roots=branches[:k-d]
    assert len(roots)==k-d
    extra=[heavy(u)[0] for u in roots[:d]]
    return sum(1<<u for u in roots+extra)

def summarize(p,w,K,full,sets,edges):
    setspectrum=spectrum(p,w,K)
    branches=[masses(p,w)[v] for v in children_of(p)[0]]
    def validate(mask):
        result=literal(p,w,mask)
        assert raw_score(full,sets,[edges[u] for u in cutset(mask)])==result
        return result
    for k,H in enumerate(setspectrum):
        assert sum(H.values())==math.comb(len(w)-1,k)
        F=pareto(H)
        bounds=hub_bound(branches,sum(w),k)
        assert all(any(a>=x and b>=y for x,y in bounds) for a,b in H)
        print('k',k,'designs',sum(H.values()),'score pairs',len(H),'efficient',[(a,b,H[a,b]) for a,b in F],
              'branch envelope',pareto(bounds))
        if k==9:print('  branches by d',bounds)
        if k not in (3,5,10): continue
        assert sum(c for (a,b),c in H.items() if b==F[-1][1])=={3:4,5:414,10:1344}[k]
        program=frontier(p,w,k)
        assert F==[(a,b) for a,b,_ in program]==pareto(bounds)
        A=F[0][0]
        B=F[-1][1]
        print('  branches by d',bounds)
        print('  all best-normal ties (failure,count)',sorted((b,c) for (a,b),c in H.items() if a==A))
        print('  all best-failure ties (normal,count)',sorted((a,c) for (a,b),c in H.items() if b==B))
        for a,b,m in program:
            assert m.bit_count()==k and validate(m)==(a,b)
            d=bounds.index((a,b))
            basic=direct_plan(p,w,k,d)
            assert basic.bit_count()==k and validate(basic)==(a,b)
            costs=[j for j,J in enumerate(setspectrum[:k+1]) if any(x<=a and y<=b for x,y in J)]
            assert min(costs)==k
            print('  attained by direct sort d',d,'both caps',a,b,'minimum meters',min(costs))
        witness=nominal_minimum(p,w,A)
        assert witness.bit_count()<=k and validate(witness)[0]==A
        smaller=nominal_minimum(p,w,A-1)
        assert smaller is None or smaller.bit_count()>k
        print('  single-cap tree check, minimum cuts for A-1',None if smaller is None else smaller.bit_count(),
              'for A',witness.bit_count(),'score',validate(witness))
    print('All endpoint ties counted, graph signatures and sorted witnesses agree.')
    return setspectrum

if __name__=='__main__':
    p,w,edges=tree()
    full,sets=raw_masks()
    summarize(p,w,10,full,sets,edges)
