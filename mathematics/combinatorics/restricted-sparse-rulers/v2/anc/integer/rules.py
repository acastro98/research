"""All comparisons here are integer comparisons, including the exponential disks."""
import control as c
from balls import *
from dual import Box,E,S
def check_slope(box,k):
    check(type(k)==int and k>=0)
    # z = k sigma - 1. Its modulus is at most one by 0 <= sigma <= 2/k.
    check(box.pos((box.one.times(2)-box.star.times(k)).times(S*S)),'slack cap',k)

def real(z):
    check(abs(z.y)<=z.e)
    return B(z.x,0,z.e)
def loss(v):
    u=real(ONE-(c.T*v).cs()[0])
    check(u.x>u.e)
    return u
def curvature(w,b,r):
    # Uniform |(G'' + i G') / b| on the v-disk of radius r.
    lo=B(w.y)-r
    P=B(w.y)+r
    check(lo.x>lo.e)
    Z=w.lower()-r
    check(Z.x>Z.e)
    iz=ONE/Z
    CB=(-lo).exp()*iz.scale(2)+(ONE.scale(6)+iz.scale(4))*P.ch()*iz.sq()
    grid=[rat(u,1000) for u in (168,350,550,750,875,1002)]
    check(grid[-1].x==c.L.x and c.L.e==0 and grid[-1].e==0)
    u=grid[0]
    CU=(c.DELTA*u.sq()/loss(u)*(u*P).ch()*(ONE+w.upper()+r)).upper()
    for u,v in zip(grid,grid[1:]):
        p=ONE/u
        outer=max((p-ONE).top(),(ONE/v-ONE).top())
        val=c.DELTA*v.sq()/loss(v)*((ONE+p)*(-lo*u).exp()+B(outer)*(P*v).exp()).scale(1,2)
        CU=B(max(CU.x,val.top()))
    return (CB+CU)/b.lower()

def calc(row):
    wr,wi,br,bi,a,g,p,u,r=row
    check(min(wr,wi-r,r,p,a,g,u)>0 and u<S and a<u)
    w=rat(wr,S)+I*rat(wi,S)
    b=rat(br,S)+I*rat(bi,S)
    check(b.bot()>0)
    rho=rat(u,S);rv=rat(r,S)
    ex=rv.exp()
    t=(ONE-rho)*ex-ONE
    check(t.x>t.e,'principal log bound')
    H=curvature(w,b,rv)
    eta=(rho*rat(g,S)+H*(ex-ONE-rv)).ceil(S)
    check(0<eta and a+eta<u,'rouche',wr,u,a,eta)
    # Centre h in |U^2+h| <= h+p0^2, or use the trivial disk, h=0.
    J=H/(ONE-rho)
    shrink=rat(g,S)+J*rho
    check(shrink.x+shrink.e<Q,'contraction')
    eta2=rho*rat(g,S)+J*rho.sq().scale(1,2)
    check(eta2.ceil(S)<=eta,'inverse-coordinate motion')
    strip=p+eta
    if 3*strip*strip<u*u:
        h=rat(u*u+strip*strip,2*S*S)
        R2=h+rat(strip,S).sq()
    else:h,R2=B(),rho.sq()
    tail=(rat(965,1000)*rho.sq()*rho)/(ONE-rho)
    return w,b,eta,h,(R2+tail).ceil(S)

def root(row,den,box):
    w,b,eta,h,curv=calc(row)
    a,g,p=row[4:7]
    co,si=w.cs()
    val=c.R-ONE.scale(2)+si.scale(2)/w
    base=ONE-(co-si/w).scale(2)/w/b
    A=[];G=[]
    for (v,t),d in zip(c.lag(w,1),den,strict=True):
        A.append(c.approx((c.DELTA*v/d-val)/b))
        G.append(c.approx(base+(c.DELTA*t/d)/b))
    A.append(c.approx(-val/b));G.append(c.approx(base))
    check(len(A)==box.n)
    beta=tuple(box.vector(j) for j in zip(*A))
    gamma=tuple(box.vector(j) for j in zip(*G))
    check(box.disk(beta,a),'beta',row[0],a)
    check(box.disk(gamma,g),'gamma',row[0],g)
    for sign in (-1,1):
        check(box.pos((box.one.times(p-E)+beta[0].times(sign)).times(S*S)),'strip',row[0],p)
    mark=[]
    for f,yf,y2f in curve(-I*w,-c.SHIFT,ONE,c.NX,c.DX,2):
        second=(yf-y2f).scale(1,2)
        F=f-h*second
        x,y=c.approx(F)
        z,t=c.approx(-I*yf)
        D=yf.upper().ceil(S)+E
        fee=yf.upper().ceil(S)*eta+second.upper().ceil(S)*curv
        mark.append((x,y,z,t,D,fee))
    check(len(mark)==c.COUNT)
    return beta,a,mark

def pair(row):
    x,y=row
    check(type(x)==int and type(y)==int)
    return x,y,norm(x,y)

def branch(word,proof,roots,theta,box,k):
    cs,tangent,adjust,margin=proof
    n=len(word)
    check(1<=n<=len(roots) and word[0]=='1' and set(word)<={'0','1'} and len(cs)==n+1)
    check(type(tangent)==int and tangent>0 and type(margin)==int and margin>0)
    coeffs=list(map(pair,cs))
    # The reader accepts only id 0 for k sigma - 1 and positive j for m_j.
    inc=[[] for _ in range(n)]
    for index,co in adjust:
        check(type(index)==int and abs(index)<=n and 1<=len(co)<=n)
        for j,z in enumerate(co):
            inc[j].append((index,*pair(z)))
    U,V,W=coeffs[-1]
    direct=W*c.COST.ceil(S*S)
    Y=rat(tangent,S)
    left=W*(c.COST*Y.scale(1,2)).ceil(S*S)
    extra=W*(c.COST/Y.scale(2)).ceil(S*S)
    n_affine=0
    for i,(tx,ty) in enumerate(theta):
        simple=base=(U*tx-V*ty-W*E)*S-margin*S*S
        slack=-extra
        nr=[0]*n;ni=[0]*n
        for j in range(n):
            _,a,data=roots[j]
            X,H,C=coeffs[j]
            x,y,z,t,D,fee=data[i if word[j]=='1' else c.COUNT-1-i]
            cost=(X*x-H*y-C*E)*S-C*(fee+E*a)
            simple+=cost-C*D*a
            base+=cost-C*D*E
            nr[j]+=X*z-H*t;ni[j]-=X*t+H*z
            # Nominal integral has bound E[fee+a|q|].
            for index,r,s,m in inc[j]:
                re=r*x-s*y;im=r*y+s*x
                if index==0:
                    debit=m*(E*S+fee+D*a)
                    simple-=abs(re)*S+debit
                    base-=re*S+debit
                    slack+=k*re*S
                else:
                    l=abs(index)-1
                    cap=roots[l][1]
                    nominal=up(m*cap*(fee+D*a),S)
                    size=norm(x,y)
                    simple-=nominal+m*(E+size)*cap
                    base-=nominal+m*(E*cap+size*E)
                    if index<0:ni[l]+=re
                    else:nr[l]+=re;ni[l]-=im
        if simple>direct:continue
        n_affine+=1
        total=box.one.times(base-left)+box.star.times(slack)
        for j in range(n):
            rx,ry=roots[j][0]
            total=total+rx.times(nr[j])+ry.times(ni[j])
        check(box.pos(total),'separation',word,i)
    return n_affine

def verify(data,common):
    target,lo,hi,params,k,tree=data
    check(target==243625000 and c.R.x*800==1949*Q and c.R.e==0)
    check(all(type(z)==int for z in lo+hi+[a for row in params for a in row]))
    den,h,theta=common
    box=Box(h,lo,hi);check_slope(box,k)
    roots=[root(p,den,box) for p in params]
    pending=['1'];visited=set();b=0
    while pending:
        word=pending.pop()
        if word in tree:
            b+=branch(word,tree[word],roots,theta,box,k)
            visited.add(word)
        else:
            check(len(word)<len(roots),'uncovered prefix',word)
            pending.extend([word+'0',word+'1'])
    check(visited==set(tree),'redundant prefix')
    count=sum(2**(len(roots)-len(w)) for w in tree)
    check(count==2**(len(roots)-1))
    akey=next(w for w in tree if w=='1'*len(w))
    return len(roots),len(visited),b,box.queries,box.steps
