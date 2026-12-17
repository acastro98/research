"""Independent check of a supported variant of Sagait's profile.

Optional. Supply the published JSON file as a positional argument.
No downloaded code is executed. All decisive arithmetic is exact.
"""
import json, hashlib, math, sys
from pathlib import Path
from fractions import Fraction as F
from decimal import Decimal, localcontext

def dec(x):
    with localcontext() as c:
        c.prec = 48
        return str(Decimal(x.numerator)/Decimal(x.denominator))

def require(b):
    if not b:
        raise ValueError("failed comparison")

def shift(c, a):
    """Coefficients of p(a+y)."""
    return [sum(c[i] * math.comb(i,j) * a**(i-j) for i in range(j,len(c))) for j in range(len(c))]

def bern(c, step):
    """Bernstein coefficients on [0,step]."""
    d = len(c)-1
    v = [F(x * step**i, math.comb(d,i)) for i,x in enumerate(c)]
    return [sum(v[i]*math.comb(k,i) for i in range(k+1)) for k in range(d+1)]

def check():
    data = Path(sys.argv[1]).read_bytes()
    require(hashlib.sha256(data).hexdigest() == '8aa13b614c8a4751dca0a2dde7ad556b09d9b9f225e824b0774ee22d7518340f')
    src = json.loads(data)
    # Keep only h on [0,1] and replace the thin rectangle by an atom of mass one.
    parts = [(F(a),F(b),list(map(F,c))) for a,b,c in src["pieces"] if F(a)<1]
    require(parts[0][0]>0 and parts[-1][1]==1 and all(a<b and 1<=len(c)<=21 for a,b,c in parts))
    require(all(b==x for (_,b,_),(x,_,_) in zip(parts,parts[1:])))
    Q = math.lcm(*(x.denominator for a,b,_ in parts for x in (a,b)))
    D = math.lcm(*((c/F(Q**i)).denominator for _,_,p in parts for i,c in enumerate(p)))
    # x is measured in units of 1/Q and heights in units of 1/D.
    jump = {}
    mass = F(1)
    profiles = []
    for a,b,c in parts:
        lo,hi = int(a*Q),int(b*Q)
        p = [int(x*D/Q**i) for i,x in enumerate(c)]
        require(all(p[i]*Q**i == x*D for i,x in enumerate(c)))
        require(min(bern(p,hi-lo))>=0)
        profiles.append((lo,hi,p))
        mass += sum(F(x*(hi-lo)**(i+1), (i+1)*Q*D) for i,x in enumerate(p))
        for knot,vec,sign in ((lo,p,1),(hi,shift(p,hi-lo),-1)):
            dst=jump.setdefault(knot,[0]*21)
            for i,z in enumerate(vec):
                dst[i]+=sign*z
    # h(x) is a sum of right truncated powers at its jumps. Reversing h
    # negates each jump and contributes (-1)^j. Convolve at -t using
    # integral_0^w x^i (w-x)^j dx = i!j! w^(i+j+1)/(i+j+1)!.
    fact=math.factorial
    scale=Q*D**2*fact(41)
    bylag={}
    for l,p in jump.items():
        for r,q in jump.items():
            if l>=r: continue
            dst=bylag.setdefault(r-l,[0]*42)
            for i,x in enumerate(p):
                for j,y in enumerate(q):
                    d=i+j+1
                    dst[d]-=(-1)**j*x*y*fact(i)*fact(j)*(fact(41)//fact(d))
    knots=sorted({0,Q,*jump,*bylag})
    lb=F(src['T'])-F(1,10**33)
    worst=None
    for a,b in zip(knots,knots[1:]):
        p=[0]*42
        for d,c in bylag.items():
            if d>=b:
                for i,x in enumerate(shift(c,d-a)):
                    p[i]+=(-1)**i*x
        for l,r,c in profiles:
            if l<=a<b<=r:
                for i,x in enumerate(shift(c,a-l)):
                    p[i]+=x*(scale//D)
        v=min(bern(p,b-a))/scale
        worst=v if worst is None else min(worst,v)
    print("cells",len(knots)-1, "mass",dec(mass))
    print("Bernstein minimum minus T", dec(worst-F(src["T"])))
    print("supported squared cost upper", dec(mass**2/worst))
    require(worst>=lb and mass**2/lb<F('2.436776637802093'))
    print("PASS support [0,1], positive-lag density almost everywhere, squared cost < 2.436776637802093")
if __name__ == '__main__':
    check()
