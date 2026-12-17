"""Independent Hermite controls in Arb enclosures, not the primary Taylor logic."""
from flint import arb as A, acb as C, ctx
from math import comb, factorial
import numpy as np
ctx.prec=128
ctx.threads=1
I=C(0,1)
Q=1<<27
N=10**9
R=A(24361)/10000
T=A(2239)/500
L=A(501)/500
S=A(179)/200
Delta=R-2+2*T.sin()/T
Cost=(Delta/R).sqrt()/(1-T**2/6000000)
NX,MX=336,5
NT,MT=288,6

def need(ok,*text):
    if not ok:raise ValueError(text)
def up(x):
    return int(x.upper().ceil().unique_fmpz())
def down(x):
    return int(x.lower().floor().unique_fmpz())
def coord(x):
    # The floating number only proposes the integer, then Arb verifies it.
    v=x*Q
    k=round(float(v))
    need(abs(v-k)<A(7)/10,'rounding',x,k)
    return k
def pt(z):
    return coord(z.real),coord(z.imag)

def half(z,h,m,p):
    d=2*m-1
    # Control i from the m derivatives at one endpoint.
    prev=[(h*z)**k/factorial(k) for k in range(m)]
    return [[sum((prev[k-j]*comb(i,k)/comb(d,k) for k in range(j,i+1)),C(0))*h**j
             for i in range(m)] for j in range(p+1)]
def hermite(z,start,length,n,m,p):
    """Joint coordinates y^k exp(zy) for 0 <= k <= p <= 2."""
    h=length/n
    F=half(z,h,m,p);G=half(z,-h,m,p)
    U=abs(z)
    Y=max(abs(start).upper(),abs(start+length).upper())
    Z=max((z*start).real.upper(),(z*(start+length)).real.upper()).exp()
    d=2*m
    E=Z*h**d/(4*comb(d-1,m)*factorial(d))
    errors=[]
    for j in range(p+1):
        der=sum(comb(d,l)*factorial(j)//factorial(j-l)*Y**(j-l)*U**(d-l) for l in range(j+1))
        rad=A(0,(der*E).upper())
        errors.append(C(rad,rad))
    for k in range(n):
        for P,pos,idx in ((F,k,range(m)),(G,k+1,range(m-1,-1,-1))):
            a=start+pos*h
            e=(z*a).exp()
            ea=a*e
            ea2=a*ea
            for i in idx:
                out=[e*P[0][i]]
                if p>=1:out.append(ea*P[0][i]+e*P[1][i])
                if p==2:out.append(ea2*P[0][i]+2*ea*P[1][i]+e*P[2][i])
                if i==m-1:
                    out=[v+err for v,err in zip(out,errors,strict=True)]
                yield out
def lag(z,order):
    pos=hermite(I*z,A(0),L,NT,MT,order)
    neg=hermite(-I*z,A(0),L,NT,MT,order)
    for k,(a,b) in enumerate(zip(pos,neg,strict=True)):
        if k<2:continue
        loss=1-(a[0]+b[0])/2
        yield loss,(a[1]-b[1])/(2*I) if order else None

def common():
    den=[l.real for l,_ in lag(C(T),0)]
    need(all(d>0 for d in den),'nonpositive denominator')
    rows=[]
    for om in [25,57]:
        rows.append([coord(v.real*(T/om)**2/d)
                     for d,(v,_) in zip(den,lag(C(om),0),strict=True)]+[0])
    theta=np.array([pt(a) for a, in hermite(I*T,A(0),A(1),NX,MX,0)],dtype=np.int64)
    need(len(den)==2*MT*NT-2 and len(theta)==2*MX*NX)
    return den,np.array(rows,dtype=np.int64),theta

def mode(params,den):
    wr,wi,br,bi,a,g,r=params
    w=C(wr,wi)/N
    b=C(br,bi)/N
    rad=A(r)/N
    need(r>0 and wi>r and a>0 and g>0 and abs(b)>0)
    B=R-2+2*w.sin()/w
    D=2*(w*w.cos()-w.sin())/w**2
    beta=[];slope=[]
    for d,(v,k) in zip(den,lag(w,1),strict=True):
        beta.append(pt((v*(Delta/d)-B)/b))
        slope.append(pt((b-D+k*(Delta/d))/b))
    beta.append(pt(-B/b))
    slope.append(pt((b-D)/b))
    z=abs(w)-rad
    M=w.imag+rad
    need(z>0)
    J=((2*z**2+4*z+4)*M.cosh()/z**3+
        Delta*L**2*(M*L).cosh()/(2*(T*L/2).sin()**2))/abs(b)
    gg=A(g)/N
    eta=rad*(gg+J*rad/2)
    need(A(a)/N+eta<rad and gg+J*rad<1,'contraction',params)
    cost2=rad**2*(S*rad).exp()/2
    data=[]
    for f,h,k in hermite(-I*w,-S,A(1),NX,MX,2):
        price=abs(h)*eta+abs(k)*cost2
        data.append((*pt(f),*pt(-I*h),up(Q*price),up(Q*(price+abs(h)*A(a)/N))))
    return (np.array(beta,dtype=np.int64),np.array(slope,dtype=np.int64),
            np.array(data,dtype=np.int64))

