"""Independent adversarial checks joining earlier tests, no saved logs read."""
import math, tempfile
from pathlib import Path
from benchmark import tree,read,INPUT,graph
from zones import (children_of,pareto,frontier,decide,hub_bound,masses,literal)
from certify import spectrum
from hub import projection

def check():
    with tempfile.TemporaryDirectory() as fresh:
        probe=Path(fresh)/'corrupt.inp'
        with probe.open('xb') as f:f.write(INPUT.read_bytes()+b'\n')
        try:
            read(probe)
        except ValueError as exc:
            assert 'mismatch' in str(exc)
        else:
            raise AssertionError('digest protection missed drift')
    print('one-byte drift rejected')
    p,w,_=tree()
    d=spectrum(p,w,10)
    Z=projection(p,w,10)
    S=masses(p,w)
    b=[S[v] for v in children_of(p)[0]]
    for k,H in enumerate(d):
        exact=pareto(H)
        assert sorted(Z[k])==exact==[(a,c) for a,c,_ in frontier(p,w,k)]
        assert sum(H.values())==math.comb(len(w)-1,k)
        assert all(any(A<=x and B<=y for A,B in hub_bound(b,sum(w),k)) for x,y in H)
        last=sum(w)+1
        for a,c in exact:
            assert decide(p,w,k,a-1,last-1) is None
            assert literal(p,w,Z[k][a,c])==(a,c)
            last=c
        assert decide(p,w,k,sum(w),last-1) is None
    print('k=0..10, all exact frontiers and rejection corners agree')
    ref=pareto(d[10])
    adj=graph(len(p),[(v,p[v]) for v in range(1,len(p))])
    for root in (len(w)-1,w.index(31)):
        queue=[root]
        idx={root:0}
        alt=[-1]
        for u in queue:
            for v,_ in adj[u]:
                if v not in idx:
                    idx[v]=len(queue)
                    queue.append(v)
                    alt.append(idx[u])
        assert ref==[(a,c) for a,c,_ in frontier(alt,[w[i] for i in queue],10)]
    print('two independent re-rootings, same 10-meter frontier')
if __name__=='__main__':check()
