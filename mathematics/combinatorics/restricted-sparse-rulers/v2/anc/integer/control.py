"""Restricted sparse rulers. ER01 certificate replay, part 1.
All decisive computations use Python integer arithmetic. Run with -B.
"""
from balls import *


from dual import Box, S, E

R=rat(1949,800)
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

check(DELTA.x>DELTA.e and SHIFT.x*2>=ONE.x and SHIFT.x<ONE.x)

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
