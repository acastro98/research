"""Test the restart invariant for every raw level-11 and level-12 prefix.
Compare the paper's A_2={0} with the program's empty initial Q, Q=-A
away from zero. Work over ordinary cyclic coordinates throughout.
No imports from either search or from the certificate generator.
"""
from pathlib import Path
from math import gcd
from collections import Counter
import gzip,json
V=Path(__file__).resolve().parents[1]
if not __debug__:raise RuntimeError('omit -O')
def inputs():
    count=Counter()
    for line in gzip.open(V/'registros/ends.jsonl.gz','rt'):
        m,w,base,_=json.loads(line)
        n=m*5
        # The three split groups surviving at 11 are coprime products.
        def lift(x):
            if m==20:return x
            return next(y for y in range(x%5,n,5) if y%m==x//5)
        rows=[[lift(x) for x in row] for row in base]
        reps=set()
        for u in range(1,n):
            if gcd(u,n)!=1:continue
            inv=pow(u,-1,5)
            image=tuple(tuple((u*r[inv*i%5])%n for i in range(5)) for r in rows)
            reps.add(image[0])
            yield m,image
        assert len(reps)==w
        count[m,len(base)]+=w
    assert sum(count.values())==16176+2368
def main():
    seen=set(inputs())
    assert len(seen)==16176+2368
    seen11={(m,f) for m,f in seen if len(f)==11}
    assert len(seen11)==16176
    count=Counter()
    events=Counter()
    for m,f in seen:
        if len(f)==12:assert (m,f[:11]) in seen11
        n=5*m
        a={0}
        q=set()
        for k in range(3,len(f)+1):
            prev,new=f[k-2:k]
            # Paper: previous paths and starts, including d=0 and v=0.
            updated={(x+new[d]-prev[d])%n for x in a for d in range(5)}
            updated.update((new[d]+prev[v]-prev[(v+d)%5])%n
                           for v in range(5) for d in range(5))
            # Code: copy Q for d=0, add paths and starts only if d!=0.
            other=q.copy()
            for d in range(1,5):
                other.update((x+prev[d]-new[d])%n for x in q)
                other.update((prev[(v+d)%5]-prev[v]-new[d])%n for v in range(5))
            a,q=updated,other
            assert a=={(-x)%n for x in q}|{0}
            events[k,0 in q]+=1
        k=len(f)+1
        prev=f[-1]
        h=2 if k%2 else 1
        for d in range(1,5):
            p=(sum(2 if i%2 else 1 for i in range(1,k+1))*d)%5
            blockedA={(prev[d]-x)%n for x in a if (prev[d]-x)%5==p}
            blockedQ={(prev[d]+x)%n for x in q if x%5==h*d%5}
            assert blockedA==blockedQ
        count[m,k]+=1
    for m in (17,18,19,20):
        print('kernel',m,'checked before row 12 and 13',count[m,12],count[m,13])
    for k in range(3,13):
        print('after row',k,'sets differing by zero',events[k,False],'identical up to sign',events[k,True])
    assert sum(events.values())==9*16176+10*2368
    print('Transitions',sum(events.values()),'oriented forbidden sets checked',len(seen)*4)
    print('PASS A = (-Q) union {0}. The forbidden sets agree at both end steps.')
if __name__=='__main__':main()
