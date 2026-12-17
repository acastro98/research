"""Independent exact check for the packaged degree-14 supported example.

A rational interpolation of direct integrals, independent of upper.py.
No evaluation of the proposal generator or of third-party code or data.
The construction family is due to SeanSagait, as cited in Section 6.
"""
from pathlib import Path
from fractions import Fraction as F
from decimal import Decimal, localcontext
from math import comb, lcm, factorial
from hashlib import sha256
import json

EXPECTED='afc9ace32a7a3035a73eb5ce7de2fbae3045258ee75ee3fe8de8021228eea9a8'
GOAL=F('2.436776637802093')

def require(test,*facts):
    if not test:
        raise ArithmeticError(facts)

def decimal(x):
    with localcontext() as ctx:
        ctx.prec=45
        return str(Decimal(x.numerator)/Decimal(x.denominator))

def min_bernstein(p):
    # Power coefficients on [0,1] -> lower bound on the entire cell.
    d=len(p)-1
    return min(sum(p[j]*F(comb(i,j),comb(d,j)) for j in range(i+1))
               for i in range(d+1))

def translate(p,b):
    # Coefficients in y of p(y+b), using Horner's rule.
    v=[p[-1]]
    for x in reversed(p[:-1]):
        v=[x+b*v[0]]+[a+b*c for a,c in zip(v,v[1:])]+[v[-1]]
    return v

def interp(values):
    # Forward differences at z=1/m,...,(m-1)/m give a polynomial
    # in the normalized lag z on [0,1], m = number of samples + 1.
    m=len(values)+1
    poly=[F(0)]*len(values)
    basis=[1]
    row=values
    for k in range(len(values)):
        for i,b in enumerate(basis):
            poly[i]+=F(row[0]*b,factorial(k))
        row=[b-a for a,b in zip(row,row[1:])]
        basis=[m*a-(k+1)*b for a,b in zip([0]+basis,basis+[0])]
    return poly

def evaluate(path):
    raw=Path(path).read_bytes()
    require(sha256(raw).hexdigest()==EXPECTED,'supported example digest')
    data=json.loads(raw)
    floor=F(data['floor'])
    parts=[(F(a),F(b),list(map(F,p))) for a,b,p in data['pieces']]
    require(len(parts)==10 and parts[0][0]==F('0.1601971605') and parts[-1][1]==1)
    require(floor>0 and all(a<b and 1<=len(p)<=15 for a,b,p in parts))
    require(all(b==c for (_,b,_),(c,_,_) in zip(parts,parts[1:])))
    mass=F(1)
    for a,b,p in parts:
        require(min_bernstein([c*(b-a)**i for i,c in enumerate(p)])>=0,'profile sign',a)
        mass+=sum(c*(b-a)**(i+1)/(i+1) for i,c in enumerate(p))

    # Integer quadrature is exact integration of the product on each overlap.
    # G is the number of grid units per unit length, D the height denominator.
    degree=max(len(p)-1 for _,_,p in parts)
    n=2*degree+1
    m=n+2
    G=m*lcm(*(v.denominator for a,b,_ in parts for v in (a,b)))
    D=lcm(*((c/G**i).denominator for _,_,p in parts for i,c in enumerate(p)))
    K=lcm(*range(1,n+1))
    scale=K*G*D*D
    pieces=[]
    for a,b,p in parts:
        L,R=int(G*a),int(G*b)
        q=[int(c*D/G**i) for i,c in enumerate(p)]
        require((L,R)==(G*a,G*b) and all(q[i]*G**i==c*D for i,c in enumerate(p)))
        pieces.append((L,R,q))

    def direct(t):
        result=0
        for a,b,p in pieces:
            if a<t<b:
                # Cross term between the atom and the density for positive lag.
                result+=translate(p,t-a)[0]*(scale//D)
            for c,e,q in pieces:
                lo=max(a,c-t)
                hi=min(b,e-t)
                if hi<=lo:
                    continue
                left=translate(p,lo-a)
                right=translate(q,lo+t-c)
                # Integral of y^(i+j) on [0,hi-lo].
                weights=[(K//k)*(hi-lo)**k for k in range(1,len(left)+len(right))]
                result+=sum(u*v*weights[i+j] for i,u in enumerate(left)
                            for j,v in enumerate(right))
        return result

    # Overlap endpoints are affine throughout an open cell. The integrand
    # has total degree <= 2d in position and lag, so integration gives
    # degree <= 2d+1. The atom adds h(t), of degree <= d. On a closed cell
    # we bound its polynomial extension. Only a.e. domination is needed.
    knots={0,G}|{x for a,b,_ in pieces for x in (a,b)}
    cuts=sorted(knots|{a-b for a in knots for b in knots if a>b})
    require(cuts[0]==0 and cuts[-1]==G)
    minima=[]
    for l,r in zip(cuts,cuts[1:]):
        step,rem=divmod(r-l,m)
        require(not rem and step>0)
        samples=[direct(l+j*step) for j in range(1,m)]
        polynomial=interp(samples)
        if (l+r)%2==0:
            require(sum(polynomial[i]*F(1,2)**i for i in range(n+1))==direct((l+r)//2))
        low=min_bernstein(polynomial)/scale
        require(low>=floor,'lag',l,r)
        minima.append(low)
    require(len(minima)==16 and mass**2<GOAL*floor)
    print('degree',degree,'pieces',len(parts),'lag cells',len(minima),'interior samples per cell',m-1)
    print('mass',decimal(mass),'floor',decimal(floor))
    print('smallest Bernstein bound minus floor',decimal(min(minima)-floor))
    print('squared cost using floor',decimal(mass**2/floor))
    print('PASS supported upper comparison, squared cost < 2.436776637802093')
    return mass,min(minima)

if __name__=='__main__':
    evaluate(Path(__file__).with_name('supported.json'))
