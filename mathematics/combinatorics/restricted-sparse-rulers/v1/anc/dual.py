"""Integer support checks for two conditional means. No solver required."""

from balls import check

S=10**9
E=20
BITS=144
BASE=1<<BITS
HALF=BASE//2

class Col:
    """Signed integer polynomial evaluated at BASE, with elementwise cap."""
    __slots__=('a','b')
    def __init__(self,a,b):
        self.a=a
        self.b=b
    def times(v,c):
        return Col(v.a*c, v.b*abs(c))
    def __add__(a,b):
        return Col(a.a+b.a,a.b+b.b)
    def __sub__(a,b):
        return Col(a.a-b.a,a.b+b.b)

def pack(v):
    u=max(map(abs,v))
    check(u<HALF)
    a=int.from_bytes(b''.join((x+u).to_bytes(BITS//8,'little') for x in v),'little')
    return Col(a-u*((1<<(len(v)*BITS))-1)//(BASE-1),u)

def repair(cuts,a,b,c):
    """Propose integer slopes satisfying cuts a*x+b*y >= c.
    This untrusted search strategy is independent of the final comparisons.
    """
    d=a*a+b*b
    if not d:return None
    lo=hi=None
    for u,v,w in cuts:
        k=a*v-b*u
        h=d*w-(a*u+b*v)*c
        if k>0:
            if lo is None or h*lo[1]>k*lo[0]:lo=h,k
        elif k<0:
            if hi is None or (-h)*hi[1]<(-k)*hi[0]:hi=-h,-k
        elif h>0:return None
    if lo and hi and lo[0]*hi[1]>hi[0]*lo[1]:return None
    r,s=(0,1)
    if lo and lo[0]>0:r,s=lo
    if hi and hi[0]<0:r,s=hi
    cuts.append((a,b,c))
    return (a*c*s-b*r)//(d*s),(b*c*s+a*r)//(d*s)

class Box:
    """Certify positive expectation on every probability with the two
    specified raw conditional means. Each query is a single integer vector.
    """
    def __init__(s,h,l,u):
        s.n=len(h[0])
        s.order=sorted(range(s.n-1),key=lambda j:(j*1597)%8192)+[s.n-1]
        s.one=Col(((1<<(s.n*BITS))-1)//(BASE-1),1)
        s.star=Col(1<<((s.n-1)*BITS),1)
        s.bias=s.one.a*(HALF-1)
        s.mask=s.one.a*HALF
        s.D=[];s.P=[]
        check(len(h)==len(l)==len(u)==2)
        for H,L,U in zip(h,l,u,strict=True):
            check(len(H)==s.n and L<U)
            d=[[L-E-H[i] for i in s.order],[U+E-H[i] for i in s.order]]
            s.D.append(d)
            s.P.append([pack(v) for v in d])
            check(max(abs(z) for v in d for z in v)<10**10)
        s.guess=(0,0)
        s.queries=0
        s.steps=0
    def vector(s,j):
        check(len(j)==s.n)
        return pack([j[i] for i in s.order])
    def pos(s,Y):
        # If both slope components are zero this is just a direct test.
        # At a negative slope we use the enlarged upper mean, at a
        # nonnegative slope the enlarged lower mean. Either correction
        # has nonpositive average. Check every digit of Y + correction.
        check(Y.b<HALF,'majorant')
        p=Y.a+s.bias
        x,y=s.guess
        cuts=[]
        s.queries+=1
        while True:
            s.steps+=1
            X=s.P[0][x<0]
            V=s.P[1][y<0]
            check(Y.b+abs(x)*X.b+abs(y)*V.b<HALF,'slope range')
            t=p+x*X.a+y*V.a
            bad=s.mask^(s.mask&t)
            if not bad:
                s.guess=x,y
                return True
            i=(bad.bit_length()-1)//BITS
            a=s.D[0][x<0][i]
            b=s.D[1][y<0][i]
            value=((p>>(i*BITS))&(BASE-1))-(HALF-1)
            w=repair(cuts,a,b,10**11-value)
            if w is None:return False
            x,y=w
    def disk(s,v,r,order=10):
        # |E z| <= r/S. Direction spacing is <=2/order radians.
        x,y=v
        for k in range(order):
            a=order**2-k*k
            b=2*k*order
            c=order**2+k*k
            for j in range(4):
                z=s.one.times(c*((2*order**2-1)*r-2*order**2*E))
                t=(x.times(a)+y.times(b)).times(2*order**2)
                if not s.pos((z-t).times(S)):return False
                a,b=-b,a
        return True

