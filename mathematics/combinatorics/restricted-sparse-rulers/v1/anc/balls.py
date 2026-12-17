"""ER01. Elementary complex disk arithmetic. Use plain Python integers only.

The disk B(x,y,e) has centre (x+i*y)/Q and radius e/Q. Every
operation returns a superset. No floating-point numbers or system
transcendental functions are used here.
"""
from math import isqrt, factorial, comb

Q = 10**38

def check(ok, *msg):
    if not ok:
        raise ArithmeticError(msg)

def up(a, b):
    check(b > 0)
    return -((-a)//b)

def norm(x,y):
    return isqrt(x*x+y*y) + 1

class B:
    __slots__ = ('x','y','e')
    def __init__(self,x=0,y=0,e=0):
        self.x, self.y, self.e = x,y,e
    def __repr__(self):
        return f'B({self.x},{self.y},{self.e})'
    def top(self):
        return norm(self.x,self.y)+self.e
    def bot(self):
        return norm(self.x,self.y)-1-self.e
    def upper(self):
        return B(self.top())
    def lower(self):
        return B(self.bot())
    def conj(self):
        return B(self.x,-self.y,self.e)
    def __neg__(self):
        return B(-self.x,-self.y,self.e)
    def __add__(a,b):
        return B(a.x+b.x,a.y+b.y,a.e+b.e)
    def __sub__(a,b):
        return B(a.x-b.x,a.y-b.y,a.e+b.e)
    def scale(a,n,d=1):
        if d == 1: return B(a.x*n,a.y*n,a.e*abs(n))
        return B(a.x*n//d,a.y*n//d,up(a.e*abs(n),d)+2)
    def __mul__(a,b):
        r = (norm(a.x,a.y)*b.e + a.e*b.top()+Q-1)//Q + 2
        return B((a.x*b.x-a.y*b.y)//Q,(a.x*b.y+a.y*b.x)//Q,r)
    def __truediv__(a,b):
        m = b.bot()
        check(m>0,'division',b)
        d = b.x*b.x+b.y*b.y
        x = (a.x*b.x+a.y*b.y)*Q//d
        y = (a.y*b.x-a.x*b.y)*Q//d
        # exact midpoint quotient differs from rounded (x,y) by < 2/Q.
        r = up(Q*a.e+(norm(x,y)+2)*b.e,m)+2
        return B(x,y,r)
    def widen(self,e):
        check(e>=0)
        return B(self.x,self.y,self.e+e)
    def sq(self):
        return self*self
    def root_up(self):
        check(self.y==0 and self.x>=self.e)
        return B(isqrt((self.x+self.e)*Q)+1)
    def ceil(self,unit):
        check(self.y==0)
        return up((self.x+self.e)*unit,Q)
    def exp(z):
        if z.top()>Q//2:
            return z.scale(1,2).exp().sq()
        p = ONE
        for k in range(40,0,-1):
            p = ONE + (p*z).scale(1,k)
        return p.widen(up(2*Q,factorial(41)))
    def cs(z):
        p = (I*z).exp()
        m = (-I*z).exp()
        return (p+m).scale(1,2),(-I*(p-m)).scale(1,2)
    def ch(z):
        return (z.exp()+(-z).exp()).scale(1,2)

ONE=B(Q)
I=B(0,Q)
def rat(a,d=1):
    if Q%d==0: return B(a*(Q//d))
    return ONE.scale(a,d)

def curve(z,start,length,n,d,mmax):
    """Simultaneous controls for y^m exp(z*y), y=start+length*x,
    x in [0,1], m=0,...,mmax. Row-major, cells then controls.

    On y=a+hu, use powers (a+hu)^m and truncate exp(zhu)
    at d-m. Transform coefficients to Bernstein degree d.
    """
    check(0<=mmax<=2 and d>=mmax+1 and n>0)
    h=length.scale(1,n)
    step=z*h
    base=(z*start).exp()
    factor=step.exp()
    # |exp(zy)| maximised at an endpoint, |y| likewise
    bound=max(base.top(),(z*(start+length)).exp().top())
    ymax=max(start.top(),(start+length).top())
    # u^k = sum_{i>=k} B_{d,i}(u) C(i,k)/C(d,k)
    p=[ONE]
    for k in range(1,d+1):
        p.append((p[-1]*step).scale(1,k))
    masks=[[] for _ in range(mmax+1)]
    tails=[]
    for m in range(mmax+1):
        k=d-m+1
        tails.append(up(bound*ymax**m*step.top()**k, Q**(m+k)*factorial(k)))
        for j in range(m+1):
            z0=ONE if j==0 else (h if j==1 else h*h)
            masks[m].append([
                z0*sum((p[l-j].scale(comb(i,l),comb(d,l))
                        for l in range(j,min(i,d-m+j)+1)),B())
                for i in range(d+1)])
    for cell in range(n):
        a=start+h.scale(cell)
        ba=base*a
        baa=ba*a if mmax>1 else None
        for i in range(d+1):
            # For m=0,1 put the entire tail in u^d. For m=2
            # spread a uniform bound among all controls.
            v=base*masks[0][0][i]
            row=[v.widen(tails[0]) if i==d else v]
            if mmax>=1:
                v=ba*masks[1][0][i]+base*masks[1][1][i]
                row.append(v.widen(tails[1]) if i==d else v)
            if mmax>=2:
                v=baa*masks[2][0][i]+ba.scale(2)*masks[2][1][i]+base*masks[2][2][i]
                row.append(v.widen(tails[2]))
            yield row
        base=base*factor

