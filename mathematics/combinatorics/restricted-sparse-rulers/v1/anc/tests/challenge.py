"""Adversarial tests on copies, with a transparent cross-check on one box.
Run from the extracted packet root. No original file is modified.
"""
import json,sys,hashlib
from pathlib import Path
src=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(src.resolve()))
import check as c
import dual as d

def require(test,*facts):
    if not test:raise RuntimeError(facts)

def reject(name,run,expected):
    try: run()
    except ArithmeticError as e:
        require(expected in str(e), name,expected,e)
        print('REJECT',name,str(e)[:115],flush=True)
    else: raise RuntimeError(('mutation accepted',name))

def digits():
    # Test the actual packed sign predicate up to both limiting digits.
    vals=[1-d.HALF,-1234,-1,0,1,1234,d.HALF-1]
    count=0
    for i in vals:
        for j in vals:
            for k in vals:
                q=d.pack([i,j,k])
                require(q.a==i+j*d.BASE+k*d.BASE**2)
                b=d.Box([[0]*3,[0]*3],[-1,-1],[1,1])
                # Test the raw bit rule. On nonpositive rows a proposed
                # affine correction could itself exceed the safety cap.
                require(((q.a+b.bias)&b.mask==b.mask)==(min(i,j,k)>0))
                if min(i,j,k)>0:require(b.pos(q))
                count+=1
    print('digit edge triples',count)
    reject('cap overflow',lambda:d.Box([[0]*3,[0]*3],[-1,-1],[1,1]).pos(d.Col(0,d.HALF)),
           'majorant')

class Plain(d.Box):
    # Extract by exact centered digits, never trusting the top-bit check.
    checks=0
    slackchecks=0
    def pos(s,Y):
        ok=super().pos(Y)
        if ok:
            X,Ys=s.guess
            l,r=s.D[0][X<0],s.D[1][Ys<0]
            raw=(Y.a+d.HALF*s.one.a).to_bytes(18*s.n,'little')
            count=0
            for i,(a,b) in enumerate(zip(l,r,strict=True)):
                val=int.from_bytes(raw[18*i:18*(i+1)],'little')-d.HALF
                require(abs(val)<=Y.b and val+X*a+Ys*b>0,s.checks,i)
                count+=1
            require(count==s.n)
            s.checks+=count
            s.slackchecks+=1
        return ok

def challenge():
    raw=(src/'data.json').read_bytes()
    require(hashlib.sha256(raw).hexdigest()=='2ced1557933a87c3a5eee4e2cc3de4a2960f088e100e6babde6e7cc10a0a79d0')
    data=json.loads(raw)
    den,h,t=c.common()
    c.cover(data,h)
    idx=113
    l,u,params,tree=data[idx]
    reject('interior coverage gap',lambda:c.cover(data[:idx]+data[idx+1:],h),'gap')
    p=list(params[0])
    band=Plain(h,l,u)
    bad=list(den);bad[0]=c.B()
    reject('removed denominator',lambda:c.root(p,bad,band),'division')
    reject('zero pivot',lambda:c.root(p[:2]+[0,0]+p[4:],den,band),'division')
    reject('radius at predicted centre bound',lambda:c.root(p[:6]+[p[4]],den,band),'root')
    reject('wrong derivative sign',lambda:c.root(p[:2]+[-p[2],-p[3]]+p[4:],den,band),'gamma')
    b2=c.Box(h,l,u)
    roots=[c.root(p,den,band) for p in params]
    seen=sum(c.branch(k,v,roots,t,band) for k,v in tree.items())
    print('plain successful arithmetic on cell',idx,'coupled rows',seen,'ordinary column checks',
          band.checks,'including slack',band.slackchecks,flush=True)
    k='1'*len(params)
    vec,yt=tree[k]
    neg=[((x.times(-1),y.times(-1)),a,r) for ((x,y),a,r) in roots]
    reject('reversed common displacement',lambda:c.branch(k,[vec,yt],neg,t,b2),'separation')
    reject('theta term reversed',lambda:c.branch(k,[vec[:-1]+[[-v for v in vec[-1]]],yt],roots,t,b2),'separation')
    reject('unusable slack tangent',lambda:c.branch(k,[vec,1],roots,t,b2),'separation')
    # Reuse cached root objects only for the combinatorial traversal tests.
    cache={tuple(p):v for p,v in zip(params,roots,strict=True)}
    prevroot=c.root
    prevbranch=c.branch
    c.root=lambda p,d,b:cache[tuple(p)]
    c.branch=lambda *args:0
    miss=tree.copy()
    del miss[k]
    extra=tree.copy()
    extra['1']=tree[k]
    reject('missing last aligned sign',lambda:c.block([l,u,params,miss],den,h,t),'uncovered prefix')
    reject('redundant signs',lambda:c.block([l,u,params,extra],den,h,t),'redundant prefix')
    c.root=prevroot
    c.branch=prevbranch
    total=0
    for l,u,pars,tr in data:
        n=len(pars)
        ranges=[]
        for w in tr:
            require(set(w)<={'0','1'} and 1<=len(w)<=n and w[0]=='1')
            a=int(w,2)*2**(n-len(w))
            ranges.append((a,a+2**(n-len(w))))
        cur=2**(n-1)
        for a,b in sorted(ranges):
            require(a==cur and b>a)
            cur=b
        require(cur==2**n)
        total+=2**(n-1)
    print('disjoint binary intervals for all boxes, total suffix patterns',total)
if __name__=='__main__':
    digits()
    challenge()
    print('PASS adverse tests')
