"""Restricted sparse rulers. ER01 certificate replay, part 1.
All decisive computations use Python integer arithmetic. Run with -B.
"""
from balls import *
import json, sys

from dual import Box, S, E

R=rat(24361,10000)
L=rat(1002,1000)
SHIFT=rat(895,1000)
T=rat(4478,1000)
OM=(rat(25),rat(57))
DELTA=R-ONE.scale(2)+T.cs()[1].scale(2)/T
# The exact sine at real theta is real. Project its enclosing disk.
DELTA=B(DELTA.x,0,DELTA.e)
# At N>=500, sinc(theta/(2N)) >= 1 - (theta/1000)^2 / 6.
COST=(DELTA/R).root_up()/(ONE-T.sq().scale(1,6000000))
DX=14; NX=168
DT=16; NT=144
COUNT=NX*(DX+1)

def approx(z):
    x=z.x*S//Q
    y=z.y*S//Q
    check((z-B(x*(Q//S),y*(Q//S))).top()*S<=E*Q,'round',z)
    return x,y

def lag(z, deriv):
    a=curve(I*z,B(),L,NT,DT,deriv)
    b=curve(-I*z,B(),L,NT,DT,deriv)
    for k,(p,m) in enumerate(zip(a,b)):
        # the two exact null controls at the origin are discarded
        if k>=2:
            yield ONE-(p[0]+m[0]).scale(1,2),(-I*(p[1]-m[1])).scale(1,2) if deriv else None

def common():
    den=[B(c.x,0,c.e) for c,_ in lag(T,0)]
    check(all(t.y==0 and t.x>t.e for t in den),'positive denominator')
    h=[]
    for om in OM:
        ratio=(T/om).sq()
        h.append([approx(ratio*u/d)[0] for (u,_),d in zip(lag(om,0),den,strict=True)]+[0])
    theta=[approx(z[0]) for z in curve(I*T,B(),ONE,NX,DX,0)]
    check(len(theta)==COUNT and all(len(v)==NT*(DT+1)-1 for v in h))
    return den,h,theta

def root(t,den,band):
    wr,wi,br,bi,a,g,r=t
    check(wr>0 and wi>r and min(a,g,r)>0 and r<S)
    w=rat(wr,S)+I*rat(wi,S)
    co,si=w.cs()
    val=R-ONE.scale(2)+si.scale(2)/w
    b=rat(br,S)+I*rat(bi,S)
    correction=ONE-(co-si/w).scale(2)/w/b
    p=[]; q=[]
    for (u,v),d in zip(lag(w,1),den,strict=True):
        p.append(approx((DELTA*u/d-val)/b))
        q.append(approx(correction+(DELTA*v/d)/b))
    p.append(approx(-val/b))
    q.append(approx(correction))
    check(len(p)==band.n)
    beta=tuple(band.vector(j) for j in zip(*p))
    gamma=tuple(band.vector(j) for j in zip(*q))
    check(band.disk(beta,a),'beta',wr,a)
    check(band.disk(gamma,g),'gamma',wr,g)
    rad=rat(r,S)
    Z=w.lower()-rad
    check(Z.x>Z.e)
    inv=ONE/Z
    H=(rat(wi,S)+rad)
    K=(H.ch()*inv.scale(2)*(ONE+inv.scale(2)+inv.sq().scale(2))+
        (H*L).ch()*DELTA*L.sq()/(ONE-(T*L).cs()[0]).lower())/b.lower()
    eta=(rad*rat(g,S)+K*rad.sq().scale(1,2)).ceil(S)
    check(a+eta<r,'root',wr,a,eta,r)
    check((rat(g,S)+K*rad).ceil(S)<S,'contract',wr)
    # x controls, with original and reflected values using common nodes.
    second=(rad.sq().scale(1,2)*(rad*SHIFT).exp()).ceil(S)
    out=[]
    for v,h,j in curve(-I*w,-SHIFT,ONE,NX,DX,2):
        x,y=approx(v)
        u,t=approx(-I*h)
        A=h.upper().ceil(S)+E
        C=j.upper().ceil(S)
        out.append((x,y,u,t,A,A*eta+C*second))
    check(len(out)==COUNT)
    return beta,a,out


def branch(word,proof,roots,theta,band):
    cs,tangent=proof
    n=len(word)
    check(1<=n<=len(roots) and word[0]=='1' and set(word)<={'0','1'} and len(cs)==n+1)
    check(all(type(c)==int for pair in cs for c in pair) and type(tangent)==int and tangent>0)
    # A coefficient is (real part, imaginary part).
    coeffs=[(x,y,norm(x,y)) for x,y in cs]
    U,V,W=coeffs[-1]
    direct=W*COST.ceil(S*S)
    Y=rat(tangent,S)
    left=W*(COST*Y.scale(1,2)).ceil(S*S)
    extra=W*(COST/Y.scale(2)).ceil(S*S)
    dirs=[c=='1' for c in word]
    b=0
    for i,(tx,ty) in enumerate(theta):
        simple=base=(U*tx-V*ty-W*E)*S
        need=[]
        for j in range(n):
            ((rx,ry),a,data)=roots[j]
            X,H,C=coeffs[j]
            x,y,u,v,A,F=data[i if dirs[j] else COUNT-1-i]
            cost=(X*x-H*y-C*E)*S-C*(F+E*a)
            simple+=cost-C*A*a
            base+=cost-C*A*E
            need.append((rx,ry,X*u-H*v,-(X*v+H*u)))
        if simple>direct:
            continue
        b+=1
        total=band.one.times(base-left)-band.star.times(extra)
        for rx,ry,c,d in need:
            total=total+rx.times(c)+ry.times(d)
        check(band.pos(total),'separation',word,i,COUNT)
    return b

def block(data,den,h,theta):
    l,u,params,tree=data
    check(all(type(x)==int for x in l+u+[x for p in params for x in p]))
    band=Box(h,l,u)
    roots=[root(p,den,band) for p in params]
    pending=['1']; visited=set();b=0
    while pending:
        word=pending.pop()
        if word in tree:
            b+=branch(word,tree[word],roots,theta,band)
            visited.add(word)
        else:
            check(len(word)<len(roots),'uncovered prefix',word)
            pending.extend([word+'0',word+'1'])
    check(visited==set(tree),'redundant prefix')
    return len(roots),len(visited),b


def cover(data,h):
    low=[min(v)-E for v in h]
    high=[max(v)+E for v in h]
    boxes=[(l,u) for l,u,_,_ in data]
    edges=sorted({low[0],high[0]}|{v[0] for pair in boxes for v in pair if low[0]<v[0]<high[0]})
    for a,b in zip(edges,edges[1:]):
        sub=sorted((l[1],u[1]) for l,u in boxes if l[0]<=a and u[0]>=b)
        end=low[1]
        for c,d in sub:
            if c<=end:end=max(end,d)
        check(end>=high[1],'gap',a,b,end)

def main(path):
    check(DELTA.x>DELTA.e and SHIFT.x*2>=ONE.x and SHIFT.x<ONE.x)
    den,h,theta=common()
    data=json.load(open(path,encoding='utf-8'))
    cover(data,h)
    count=[0,0,0]
    for i,rec in enumerate(data):
        a=block(rec,den,h,theta)
        count=[x+y for x,y in zip(count,a,strict=True)]
        print('box',i+1,rec[0],rec[1],'roots, leaves, coupled rows',*a,flush=True)
    print('PASS R=2.4361, boxes, roots, leaves, coupled rows',len(data),*count)

if __name__=='__main__':main(sys.argv[1])

