"""Independent finite tests for necessity, including free placements in the entire completion."""
from collections import Counter
from itertools import product,combinations
from zones import decide, frontier, exact_frontier, literal, pareto, cutset
from hub import pivot_score,projection
from test_zones import shapes,parent,components_score

def shape_h(h):
    b=[3*(h-i)+2 for i in range(h)]+[2]*(2*h)
    p=[-1]; w=[b[0]]
    for mass in b:
        p.extend((0,len(p))); w.extend((1,mass-1))
    return p,w,b

def expected(h,k):
    x0=3*h+2+6*h-2*k
    return [(x0+2*d,x0+3*h+2-d) for d in range(h)]+[(x0+2*h,x0+2*h+(1 if k==2*h else 2))]

def valid_shortcut():
    p=[-1,0,1,2,2,3]
    w=[2,1,1,1,1,2]
    full=[]; sub=[]
    for mask in range(0,1<<6,2):
        j=mask.bit_count()
        if j==3:
            pair=literal(p,w,mask)
            assert pair==components_score(p,w,mask)
            if pair[0]<=3 and pair[1]<=4:full.append(tuple(cutset(mask)))
        if mask<32 and j==2:
            q=[-1,0,1,1,2]
            a,b=literal(q,w[1:],mask)
            if a<=3 and b<=4:sub.append((tuple(cutset(mask)),pivot_score(q,w[1:],mask)))
    assert full==[(2,3,4)] and sub==[((2,4),(3,4))]
    assert pivot_score(q,w[1:],14)==(1,2)
    print('interlacing fails, feasible global and two-cut relative subtree designs',full,sub)

def general_probes():
    tests=Counter()
    for tree in shapes(5):
        p=parent(tree)
        for w in product((0,1,3),repeat=len(p)):
            rows=[[] for _ in p]
            for mask in range(0,1<<len(p),2):
                rows[mask.bit_count()].append((mask,*literal(p,w,mask),*pivot_score(p,w,mask)))
            for layer in rows:
                for m,N,R,x,s in layer:
                    # Include slack governed by either cap and both at equality.
                    for A,B in {(N,R),(N,2*R+1),(R,R),(N+1,R+2)}:
                        ell=min(A-x,B-s);y=s-x
                        assert y<=A and ell>=0
                        q=p+[0,len(p)]
                        z=w+(ell,y)
                        for j,U,V,u,v in layer:
                            if U>A or V>B:continue
                            should=(u<=x and min(A-u,B-v)>=ell)
                            a,b=literal(q,z,j|(1<<(len(p)+1)))
                            assert (a<=A and b<=B)==should
                            tests['fixed probe comparisons']+=1
                            # Free allocation of the specified additional count on a new star.
                            if y:
                                leaves=[y]+[1]*ell
                                options=[j | (1<<(len(p)+l)) for l in range(1+ell)]
                            else:
                                leaves=[ell]; options=[j]
                            alt=any(a<=A and b<=B for a,b in
                                (literal(p+[0]*len(leaves),w+tuple(leaves),t) for t in options))
                            assert alt==should
                            tests['free probe comparisons at fixed internal count']+=1
                            tests['strict rejections']+=not should
    print('literal tests of dominance',dict(tests))

def family(h,stats):
    p,w,b=shape_h(h)
    n=len(p); M=2*b[0]+2*h
    assert n==6*h+1 and w[0]==max(b)
    piv=projection(p,w,3*h)
    for k in range(2*h,3*h+1):
        P=expected(h,k)
        assert sorted(piv[k])==P
        assert [(a,b) for a,b,_ in frontier(p,w,k)]==P
        if h<=2:assert [(a,b) for a,b,_ in exact_frontier(p,w,k)]==P
        stats['layers']+=1
        stats['efficient outcomes']+=len(P)
        if h<=2:
            got=[]
            for vertices in combinations(range(1,n),k):
                mask=sum(1<<j for j in vertices)
                z=literal(p,w,mask)
                assert pivot_score(p,w,mask)==z
                got.append(z)
            assert pareto(got)==P
        for d,(x,s) in enumerate(P):
            pair=literal(p,w,piv[k][x,s])
            assert pair==(x,s) and s<=M
            if d==h:continue
            y=b[d]
            t=M-s
            assert t==2*(k-2*h)+d and s==x+y
            q=p+[0]*(t+1)
            z=w+[y]+[1]*t
            def check(mask):
                assert mask is not None
                assert mask>>n==1 and mask.bit_count()==k+1
                core=mask&((1<<n)-1)
                assert pivot_score(p,w,core)==(x,s)
                assert literal(q,z,mask)==(M-y,M)
            check(decide(q,z,k+1,M,M))
            assert decide(q,z,k,M,M) is None
            stats['forced completions']+=1
            if h<=2:
                # The direct oracle visits all masks below budget too. It does not
                # assume an exterior allocation, a particular incoming cut or DP labels.
                winners=0
                for c in range(k+2):
                    for vertices in combinations(range(1,len(q)),c):
                        m=sum(1<<j for j in vertices)
                        a,r=literal(q,z,m)
                        stats['full placements at or below budget']+=1
                        if a<=M and r<=M:
                            check(m);winners+=1
                assert winners>0
                stats['feasible checked placements']+=winners
    print('h',h,'vertices',n,'common cap',M,'k between',2*h,'and',3*h,'exact sizes',h+1)

if __name__=='__main__':
    valid_shortcut()
    general_probes()
    stats=Counter()
    for h in (1,2,3,5,8):family(h,stats)
    print('independent counters',dict(stats))
