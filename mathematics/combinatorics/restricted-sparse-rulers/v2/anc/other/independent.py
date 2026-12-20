"""Independent Arb/Hermite test, different grids, slope proposals and arithmetic.
The data and parser are shared with the integer calculation.
"""
import json,sys
from pathlib import Path
from flint import ctx
ctx.prec=168
import charts as a
import support as s
import numpy as np
from math import isqrt
from charts import need,A,C,Q,N,up,T

def ceil_norm(p,q):
    return isqrt(p*p+q*q)+1
def cheap(th,fx,cs,margin):
    # Uniformly charge the entire cost if the direct test suffices.
    u,w=cs[-1]
    scale=ceil_norm(u,w)
    score=u*th[:,0].astype(object)-w*th[:,1].astype(object)-scale-margin*Q
    for X,(p,q) in zip(fx,cs[:-1],strict=True):
        rr,ii,t,r,e,g=[col.astype(object) for col in X.T]
        score+=p*rr-q*ii-ceil_norm(p,q)*(1+g)
    return int(score.min())>up(scale*a.Cost*Q)

from charts import L,S
import math
ctx=a.ctx
ctx.prec=168
def price(w,b,u,r,g,p):
    rho=A(u)/N; rad=A(r)/N
    need(w.imag>rad>0 and rho>0 and rho<1 and -(1-rho).log()<rad)
    Z=abs(w)-rad;P=w.imag+rad;low=w.imag-rad
    C0=2*(-low).exp()/Z+P.cosh()*(6*Z+4)/Z**3
    # Match the analytic partition, evaluating the maxima by upper endpoints.
    grid=[A(t)/1000 for t in (168,350,550,750,875,1002)]
    def inv(t):return a.Delta*t*t/(2*(t*T/2).sin()**2)
    first=grid[0]
    terms=[inv(first)*(P*first).cosh()*(abs(w)+rad+1)]
    for x,y in zip(grid,grid[1:]):
        z=max(abs(1-1/x).upper(),abs(1-1/y).upper())
        terms.append(inv(y)*((1+1/x)*(-low*x).exp()+z*(P*y).exp())/2)
    bound=(C0+max(q.upper() for q in terms))/abs(b)
    e=up(N*(bound*(rad.exp()-1-rad)+rho*g/N))
    need(bound*rho/(1-rho)+A(g)/N<1,'contraction')
    need(bound*rho**2/(2-2*rho)+rho*g/N<=A(e)/N,'motion')
    h=0
    if 3*(p+e)**2<u*u:
        h=A(u*u+(p+e)**2)/(2*N*N)
        second=A(u*u+3*(p+e)**2)/(2*N*N)
    else:second=rho**2
    tail=(2+S)/3*rho**3/(1-rho)
    return e,h,second+tail

def mode(row,den):
    wr,wi,br,bi,cap,g,p,u,r=row
    w=C(wr,wi)/N;b=C(br,bi)/N
    need(abs(b)>0 and 0<cap<u<N and 0<g<N and 0<p<N)
    e,h,b2=price(w,b,u,r,g,p)
    need(cap+e<u and e>0)
    B=a.R-2+2*w.sin()/w
    D=2*(w*w.cos()-w.sin())/w**2
    beta=[];slope=[]
    for d,(v,k) in zip(den,a.lag(w,1),strict=True):
        beta.append(a.pt((v*(a.Delta/d)-B)/b))
        slope.append(a.pt((b-D+k*(a.Delta/d))/b))
    beta.append(a.pt(-B/b));slope.append(a.pt((b-D)/b))
    data=[]
    for f,y,y2 in a.hermite(-a.I*w,-S,A(1),a.NX,a.MX,2):
        second=(y-y2)/2
        fee=abs(y)*e/N+abs(second)*b2
        data.append((*a.pt(f-h*second),*a.pt(-a.I*y),up(Q*fee),up(Q*(fee+abs(y)*cap/N))))
    return (np.asarray(beta,dtype=np.int64),np.asarray(slope,dtype=np.int64),np.asarray(data,dtype=np.int64),e)

def certify(box,theta,fx,params,betas,cs,tangent,adjust,margin,K,tag):
    u,w=cs[-1];scale=ceil_norm(u,w); n=len(params)
    den=max(N,sum(abs(p)+abs(q) for p,q in cs)//18)
    base=u*theta[:,0].astype(object)-w*theta[:,1].astype(object)-scale-margin*Q
    star=np.zeros(len(base),dtype=object)
    corr=[]; cap=[z[4] for z in params]
    for j,(X,(p,q)) in enumerate(zip(fx,cs[:-1],strict=True)):
        m=ceil_norm(p,q)
        rr,ii,t,r,e,g=[col.astype(object) for col in X.T]
        base+=p*rr-q*ii-m*(1+e)-(m*cap[j]+N-1)//N
        corr.extend([p*t-q*r,-p*r-q*t])
    for key,coeff in adjust:
        need(type(key)==int and abs(key)<=n and 0<len(coeff)<=n)
        for j,(p,q) in enumerate(coeff):
            rr,ii,_,_,_,g=[col.astype(object) for col in fx[j].T]
            m=ceil_norm(p,q);z=p*rr-q*ii
            if key==0:
                base-=m*(1+g)+z
                star+=z*K
            else:
                i=abs(key)-1
                base-=(m*cap[i]*(1+g)+N-1)//N
                if key<0:
                    corr[2*i+1]+=z
                else:
                    corr[2*i]+=z
                    corr[2*i+1]-=p*ii+q*rr
    M=s.checked(np.column_stack(corr)//den)
    err=(2*sum(cap)*Q+N-1)//N
    base=(Q*base)//den-err-np.abs(M.astype(object)).sum(axis=1)
    left=up(a.Cost*scale*Q**2*tangent/(2*N*den))
    star=s.checked((Q*star)//den-up(a.Cost*scale*Q**2*N/(2*tangent*den)))
    base=s.checked(base-left)
    Z=np.column_stack(betas).T.copy()
    for i in range(0,len(M),300):
        H=s.mult(M[i:i+300],Z)
        v=base[i:i+300,None]
        need(s.big(v)+s.big(H)+s.big(star)<s.LIMIT,'row size')
        H+=v;H[:,-1]+=star[i:i+300]
        box.certify(H,tag)

def audit(data,common):
    R,lo,hi,params,K,leaves=data
    need(R==243625000 and R*800==1949*100000000)
    need(all(type(k)==int for k in [R,K]+lo+hi+[v for p in params for v in p]))
    a.R=A(R)/100000000;a.Delta=a.R-2+2*T.sin()/T
    a.Cost=(a.Delta/a.R).sqrt()/(1-T**2/6000000)
    need(a.Delta>0 and 0<=K<100)
    den,h,theta=common
    box=s.Strip(h,lo,hi)
    check=np.full((1,box.m),2*Q**2,dtype=np.int64)
    check[0,-1]-=K*Q**2
    box.certify(check,'slack')
    X=[];beta=[];etas=[]
    for i,rec in enumerate(params):
        B,G,F,e=mode(rec,den)
        s.normtest(box,B,rec[4],('a',i));s.normtest(box,G,rec[5],('g',i))
        need(s.big(B)<64*Q)
        Y=np.stack([B[:,0],-B[:,0]])+(rec[6]*Q//N-1)
        need(s.big(Y)*Q<s.LIMIT)
        box.certify(Y*Q,('strip',i))
        X.append(F);beta.append(B);etas.append(e)

    total=0;mixed=0;minima=[]
    for word,(cs,tangent,adj,margin) in leaves.items():
        n=len(word)
        need(n<=len(params) and len(cs)==n+1 and word.startswith('1') and set(word)<={'1','0'})
        need(type(margin)==int and margin>0 and type(tangent)==int and tangent>0)
        need(all(type(v)==int for row in cs+[p for key,co in adj for p in co] for v in row))
        need(all(word[:j] not in leaves for j in range(1,n)))
        fx=[X[j] if sym=='1' else X[j][::-1] for j,sym in enumerate(word)]
        total+=2**(len(params)-n);minima.append(margin)
        if not adj and cheap(theta,fx,cs,margin):continue
        certify(box,theta,fx,params[:n],beta[:n],cs,tangent,adj,margin,K,word)
        mixed+=1
    need(total==2**(len(params)-1),'incomplete')
    return len(params),len(leaves),mixed,box.n,box.need
