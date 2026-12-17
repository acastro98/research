"""Reproduce the upper comparison in the family described by SeanSagait.
This script generates a new witness, never a proof. It reads no input.
The only accepted result is a separate rational interval verification.
Use Python 3.11 on a new path. Decimal arithmetic is for discovery.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction
from math import cos, pi
from pathlib import Path
import json, sys

DEG = 14
CUT = D('0.1601971605')
ZERO, ONE = D(0), D(1)

def gauss(n):
    # Gauss-Legendre on [0,1], just for the nonlinear system.
    def evalp(z):
        a,b = ONE,z
        for k in range(2,n+1):
            a,b = b,((2*k-1)*z*b-(k-1)*a)/k
        return b,n*(a-z*b)/(1-z*z)
    for k in range(n):
        z = D(str(cos(pi*(k+0.75)/(n+0.5))))
        for _ in range(9):
            p,dp = evalp(z)
            z -= p/dp
        p,dp=evalp(z)
        yield ((ONE+z)/2, ONE/((1-z*z)*dp*dp))

def prod(it):
    v=ONE
    for f in it:
        v *= f
    return v

def solve(rows):
    # Linear solve by elimination with partial pivoting.
    n=len(rows)
    for k in range(n):
        j=max(range(k,n), key=lambda i: abs(rows[i][k]))
        rows[j],rows[k]=rows[k],rows[j]
        pivot=rows[k][k]
        top=[x/pivot for x in rows[k][k+1:]]
        rows[k][k+1:]=top
        for i in range(k+1,n):
            c=rows[i][k]
            if c:
                rows[i][k+1:]=[a-c*b for a,b in zip(rows[i][k+1:],top)]
    result=[ZERO]*n
    for k in range(n-1,-1,-1):
        result[k]=rows[k][-1]-sum(rows[k][j]*result[j] for j in range(k+1,n))
    return result

def powers(nodes,values):
    # Newton interpolation, then expand in powers of the local displacement.
    a=values[:]
    for k in range(1,len(a)):
        for j in range(len(a)-1,k-1,-1):
            a[j]=(a[j]-a[j-1])/(nodes[j]-nodes[j-k])
    c=[a[-1]]
    for j in range(len(a)-2,-1,-1):
        c=[x-nodes[j]*y for x,y in zip([a[j]]+c,c+[ZERO])]
    return c

def witness():
    d=DEG
    t=CUT
    knots=sorted([k*t for k in range(1,6)]+[ONE-k*t for k in range(1,6)])
    # Last interval [1-t,1] is constant. Prescribe h(t)=0.
    z=[ZERO]+[D(str((1-cos(pi*k/d))/2)) for k in range(1,d)]+[ONE]
    w=[ONE/prod(x-v for j,v in enumerate(z) if j!=i) for i,x in enumerate(z)]
    cells=list(zip(knots,knots[1:]+[ONE]))
    n=d*(len(cells)-1)
    X=[a+(b-a)*x for a,b in cells[:-1] for x in z[:-1]]+[knots[-1]]
    def weights(j,x):
        if j*d==n: return [ONE]
        a,b=cells[j]
        u=(x-a)/(b-a)
        if u in z: return [D(int(u==v)) for v in z]
        r=[k/(u-v) for k,v in zip(w,z)]
        den=sum(r)
        return [v/den for v in r]
    quad=list(gauss(d+1))
    # Integral of h(u) h(u+x) on intersections of polynomial pieces.
    charts=[]
    for x in X[:-1]:
        pts=[]
        for i,(a,b) in enumerate(cells):
            for j,(c,e) in enumerate(cells):
                l=max(a,c-x)
                r=min(b,e-x)
                if l>=r: continue
                for u,v in quad:
                    s=l+(r-l)*u
                    pts.append(((r-l)*v,i*d,weights(i,s),j*d,weights(j,s+x)))
        charts.append(pts)
    y=[D('2.5')*(x-t)/(ONE-2*t) for x in X]
    for _ in range(16):
        rows=[]
        for k,pts in enumerate(charts):
            dr=[ZERO]*(n+1)
            dr[k]=ONE
            dr[n]=-ONE
            val=y[k]-y[n]
            for weight,i,p,j,q in pts:
                left=sum(s*v for s,v in zip(p,y[i:i+len(p)]))
                right=sum(s*v for s,v in zip(q,y[j:j+len(q)]))
                val+=weight*left*right
                a,b=weight*right,weight*left
                for h,v in enumerate(p): dr[i+h]+=a*v
                for h,v in enumerate(q): dr[j+h]+=b*v
            rows.append(dr[1:]+[-val])
        err=max(abs(row[-1]) for row in rows)
        print('collocation residual',float(err),file=sys.stderr,flush=True)
        if err<D('1e-42'): break
        delta=solve(rows)
        y=[ZERO]+[a+b for a,b in zip(y[1:],delta)]
    else:
        raise ArithmeticError('no convergence')
    pieces=[]
    for j,(a,b) in enumerate(cells):
        if j*d==n:
            c=[y[-1]]
        else:
            c=powers([(b-a)*u for u in z],y[j*d:(j+1)*d+1])
        pieces.append([str(Fraction(a)),str(Fraction(b)),
                       [str(Fraction(v.quantize(D('1e-30')))) for v in c]])
    return {'pieces':pieces,'floor':str(Fraction(y[-1].quantize(D('1e-30'))-D('1e-17')))}

if __name__=='__main__':
    with localcontext() as ctx:
        ctx.prec=60
        proposal=witness()
    with Path(sys.argv[1]).open('x') as out:
        json.dump(proposal,out,indent=2)
        out.write('\n')
