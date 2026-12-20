"""Literal rational comparison at the mark control that defeated the first
proposal for 02800. Evaluate each raw column, using no packed formula for it.
The source disks and chosen supporting slopes come from the integer program.
"""
from pathlib import Path
from fractions import Fraction as F
import sys
V=Path(__file__).resolve().parent
sys.path[:0]=[str(V),str(V/'integer')]
import verify as v, rules as r, dual as d
from verify import need,S
e=F(d.E,S)
def num(x):return F(x,S)
def cmul(a,b):
    x,y=a;p,q=b
    return x*p-y*q,x*q+y*p
def dot(a,b):return cmul(a,b)[0]
def modulus(z):return num(r.norm(*z))
def pair(z):return tuple(num(a) for a in z)
def up(x):
    return F(-((-x*S*S)//1),S*S)
class Capture(d.Box):
    def begin(self):
        self.raw=[]
        self.accepted=[]
    def vector(self,a):
        self.raw.append(a)
        return super().vector(a)
    def pos(self,y):
        ok=super().pos(y)
        if ok:self.accepted.append((y,self.guess))
        return ok
raw=v.encode(v.decode((V/'data.json').read_bytes())[125])
t,lo,hi,params,k,tree=v.decode(raw)
n=len(params);word='1'*n
cs,y,changes,margin=tree[word]
need(t==243625000 and n==21 and k==7 and margin==40132 and len(changes[0][1])==10)
den,H,angles=r.c.common()
b=Capture(H,lo,hi);b.begin()
r.check_slope(b,k)
roots=[];beta=[]
ix=573
for p in params:
    b.begin()
    rx,a,marks=r.root(p,den,b)
    roots.append((rx,a,[marks[ix]]))
    beta.append(list(zip(b.raw[0],b.raw[1],strict=True)))
b.begin()
calls=r.branch(word,tree[word],roots,[angles[ix]],b,k)
need(calls==len(b.accepted)==1,'test must be affine')
z,(l1,l2)=b.accepted[0]
# Write the comparison as a real constant plus a linear sum of complex products.
C=pair(cs[-1]);M=modulus(cs[-1])
Y=num(y)
delta=F(r.c.COST.x+r.c.COST.e,r.Q)
const=dot(C,pair(angles[ix]))-M*e-num(margin)-M*up(delta*Y/2)
star=-M*up(delta/(2*Y))
factors=[[] for _ in params]
for j,(root,a,mark) in enumerate(roots):
    x,h,u,w,B,fee=mark[0]
    A=num(a);Q=num(B);err=F(fee,S*S)
    nominal=pair((x,h));q=pair((u,w))
    c=pair(cs[j]);bound=modulus(cs[j])
    const+=dot(c,nominal)-bound*(e+err+A*e+Q*e)
    factors[j].append(cmul(c,q))
    for label,coeff in changes:
        if j>=len(coeff):continue
        d0=pair(coeff[j]);cost=modulus(coeff[j])
        signed=cmul(d0,nominal)
        if label:
            cap=num(params[label-1][4])
            factors[label-1].append(signed)
            amount=cost*cap*(err+Q*A)
            debit=F(-((-amount*S**3)//1),S**3)
            const-=debit+cost*e*(cap+modulus((x,h)))
        else:
            const-=signed[0]+cost*(e+err+Q*A)
            star+=k*signed[0]
packed=(z.a+b.bias).to_bytes(b.n*18,'little')
low=None;plain=None;minslot=None
for pos,j in enumerate(b.order):
    a=const+(star if j==b.n-1 else 0)
    for i,grp in enumerate(factors):
        pred=pair(beta[i][j])
        a+=sum(dot(f,pred) for f in grp)
    raw_entry=int.from_bytes(packed[18*pos:18*pos+18],'little')+1-d.HALF
    need(a==F(raw_entry,S**3),'literal column mismatch',j,a,raw_entry)
    if plain is None or a<plain:plain=a
    for slope,L,U,h in zip((l1,l2),lo,hi,H,strict=True):
        endpoint=num(L)-e if slope>=0 else num(U)+e
        a+=F(slope,S**2)*(endpoint-num(h[j]))
    need(a>0,'uncovered lag',j)
    if low is None or a<low:low=a;minslot=j
print('SHA256',v.digest(raw),'aligned modes',n,'zero-based mark control',ix)
print('direct coefficient pairs',sum(map(len,factors)),'slopes / 10^18',l1,l2)
print('minimum before slopes after margin',plain)
print('minimum after slopes after margin',low,'original column',minslot)
print('PASS all',b.n,'lag columns by literal fractions including slack. Confirmed margin',margin,'/ 10^9')
