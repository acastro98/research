"""Projection onto a chosen root, exact for largest-branch dominated instances."""
from zones import children_of, masses, literal, pareto, hub_bound
from benchmark import tree

def projection(p,w,K):
    """Solve all root-only budgets through K. Return nondominated pairs with masks.
    K is an upper bound. Choices are indexed by maximum additional root load q.
    """
    child=children_of(p)
    size=masses(p,w)
    menus={}
    for v in child[0]:
        residual=size[v]
        mask=1<<v
        options=[(residual,mask)]
        for u in sorted(child[v],key=size.__getitem__,reverse=True):
            residual-=size[u]
            mask|=1<<u
            if mask.bit_count()>K: break
            options.append((residual,mask))
        menus[v]=options
    thresholds={0}|{q for options in menus.values() for q,_ in options}
    choices=[{} for _ in range(K+1)]
    for q in sorted(thresholds):
        best=[(0,0)]*(K+1)
        for v,options in menus.items():
            cut=next((m for r,m in options if r<=q),None)
            if cut is None: continue
            c=cut.bit_count()
            for k in range(K,c-1,-1):
                val,mask=best[k-c]
                if val+size[v]>best[k][0]:
                    best[k]=(val+size[v],mask|cut)
        for k,(saved,mask) in enumerate(best):
            rest=size[0]-saved
            loss=max([0]+[next(x for x,m in reversed(options) if m&mask==m)
                           for v,options in menus.items() if mask&(1<<v)])
            assert loss<=q
            choices[k][rest,rest+loss]=mask
    return [{pair:h[pair] for pair in pareto(h)} for h in choices]

def pivot_score(p,w,mask):
    """Only the zone of the root. Raw tests lost literally."""
    path=[0]
    for v in range(1,len(p)):
        path.append(path[p[v]]|(1<<v))
    def size(z):
        return sum(a for x,a in zip(path,w) if x&z==0)
    return size(mask),max([size(mask)]+[size(mask & ~(1<<v)) for v in range(1,len(w)) if mask&(1<<v)])

def run(H=None):
    p,w,_=tree()
    s=masses(p,w)
    b=sorted([s[v] for v in children_of(p)[0]],reverse=True)
    assert w[0]>=b[0]
    P=projection(p,w,10)
    for k,F in enumerate(P):
        for pair,m in F.items():
            assert pivot_score(p,w,m)==literal(p,w,m)==pair
            assert m.bit_count()==k
        if H is not None: assert sorted(F)==pareto(H[k])
        print(k, 'root envelope',sorted(F),'coarse tight',sorted(F)==pareto(hub_bound(b,sum(w),k)))
    print('Two-level witnesses attain every bound for budgets 0..10.')
if __name__=='__main__': run()
