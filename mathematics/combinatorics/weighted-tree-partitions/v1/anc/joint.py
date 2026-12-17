"""Find two existence witnesses with signed joint balances. No minimum-count claims."""
from itertools import combinations
from collections import Counter
from fractions import Fraction as Q
from benchmark import read,graph,components,lowlink,tree
from zones import children_of,masses,pareto

def full():
    E,w,s=read()
    return E,w,graph(len(w)+1,E+[(len(w),v) for v in s])

def restore(G,w,F):
    """Literal re-connection on the full supply-augmented graph in every scenario."""
    for lost in [None]+sorted(F):
        observed=F-{lost}
        tags,g=components(G,observed)
        sizes=[0]*g
        for tag,x in zip(tags,w): sizes[tag]+=x
        yield tags,sizes,observed

def score(E,w,G,F):
    assert set(F)<=set(range(len(E)))
    tags,m=components(G,F)
    a=[0]*m
    for v,z in enumerate(w):a[tags[v]]+=z
    b=max(a)
    for i in F:
        x,y=(tags[j] for j in E[i])
        if x!=y:b=max(b,a[x]+a[y])
    return max(a),b

def skeleton(E,w,G):
    """Contract all side branches, then suppress degree-two paths.
    Each physical edge belongs to one anchor decoration or one decorated path.
    """
    s=len(w)
    tag,_=components(G,lowlink(G,s))
    core=[i for i,(u,v) in enumerate(E) if tag[u]==tag[v]==tag[s]]
    h,n=components(G,set(core))
    M=[0]*n
    local=[set() for _ in range(n)]
    for i,(u,v) in enumerate(E):
        if i not in core:
            assert h[u]==h[v]
            local[h[u]].add(i)
    for i,x in enumerate(w):M[h[i]]+=x
    adj=graph(n,[(h[E[i][0]],h[E[i][1]]) for i in core])
    anchors=[h[s]]+[i for i in range(n) if len(adj[i])!=2 and i!=h[s]]
    paths=[]
    seen=set()
    units=[(M[z],local[z]) for z in anchors]
    covered=set(anchors)
    for a,start in enumerate(anchors):
        for v,e in adj[start]:
            if e in seen:continue
            path=[core[e]]
            seen.add(e)
            interior=[]
            while v not in anchors:
                assert v not in covered
                covered.add(v)
                interior.append(v)
                v,e=next((x,y) for x,y in adj[v] if y!=e)
                path.append(core[e])
                seen.add(e)
            paths.append((a,anchors.index(v),path))
            units.append((sum(M[j] for j in interior),set(path).union(*(local[j] for j in interior))))
    assert len(covered)==n and len(seen)==len(core)
    assert sum(x for x,_ in units)==sum(w)
    assert sorted(e for _,edges in units for e in edges)==list(range(len(E)))
    return len(anchors),paths,units

def boundaries(n,paths):
    # Nontrivial sets of anchors avoiding the super-source.
    for mask in range(2,1<<n,2):
        yield [(path if (mask>>b)&1 else list(reversed(path)))
               for a,b,path in paths if ((mask>>a)^(mask>>b))&1]


def oracle(E,w,G,F,epsilon):
    """Enumerate residual cells, with one candidate per component.
    For a 1-unit event, each interval has endpoints +/-h or 1+/-h.
    A nonempty intersection of a finite family of closed intervals includes an endpoint.
    """
    from itertools import product
    ans=[]
    for tags,weights,live in restore(G,w,F):
        events=[i for i,v in enumerate(weights) if v]
        observed=[i for i in events if i!=tags[-1]]
        choices=[]
        for i in observed:
            h=weights[i]*epsilon
            endpoints={r+t for r in (0,1) for t in (h,-h)}
            choices.append({frozenset(j for j in events if abs(x-int(i==j))<=h) for x in endpoints})
        maximum=max(sum(weights[c] for c in set(events).intersection(*selection)) for selection in product(*choices))
        ans.append(maximum)
    return ans[0],max(ans)



def signature(E,w,G,F):
    labels,a,_=next(restore(G,w,F))
    pairs=[tuple(sorted(a[labels[v]] for v in E[i])) for i in F]
    assert sum(a)==442
    return a[labels[-1]],sorted(pairs)

def find(E,w,G):
    # Search for existence. This narrow enumeration has no exclusion meaning.
    from quick import data
    x,y=data()['examples']
    def target(d):
        return d['supply'], sorted(map(tuple,d['contacts']))
    p,t,inc=tree()
    s=masses(p,t)
    heavy=sorted(children_of(p)[0],key=s.__getitem__,reverse=True)
    branches={inc[i] for i in heavy[:2]}
    n,paths,_=skeleton(E,w,G)
    assert n==14 and len(paths)==22
    for crossing in boundaries(n,paths):
        if sorted(map(len,crossing))[:2]!=[1,1] or len(crossing)!=3:
            continue
        first,second,other=sorted(crossing,key=len)
        fixed=branches|{first[0],second[0]}
        for a,b in combinations(other,2):
            six=fixed|{a,b}
            if signature(E,w,G,six)!=target(x):continue
            for e in range(len(E)):
                if e in six:continue
                seven=six|{e}
                if signature(E,w,G,seven)==target(y):
                    return six,seven
    raise AssertionError("Examples not found")

def main():
    from quick import data, contacts, box
    E,w,G=full()
    for F,ex in zip(find(E,w,G), data()['examples']):
        parts=[]
        for tags,a,_ in restore(G,w,F):
            root=tags[-1]
            parts.append((a[root],sorted(a[:root]+a[root+1:])))
        expected=list(contacts(ex))
        assert parts[0]==expected[0] and sorted(parts[1:])==sorted(expected[1:])
        assert score(E,w,G,F)==tuple(ex['scores'])
        edge=Q(1,2*ex['largest_outside'])
        for eps in (Q(0),edge-Q(1,10**9),edge,Q(1,250)):
            # An independent endpoint enumeration tests the intersection formula.
            assert list(oracle(E,w,G,F,eps))==box(parts,eps)
        print(len(F),'observations. Quotient and every restored graph match.',
              'threshold',edge,'at equality',box(parts,edge),'at 0.4%',box(parts,Q(1,250)))
    print('Existence only. No optimality claim for arbitrary joint balances.')

if __name__=='__main__':main()
