"""Literal rational tests for the weakest prefix in each coefficient class.

Read the primary integer enclosures and the primary supporting slopes.
Reassemble each inequality in physical units. Do not pack the comparisons
used for this challenge. This does not constitute a third full replay.
"""
from pathlib import Path
from math import isqrt,ceil
from fractions import Fraction as F
import sys,time
V=Path(__file__).resolve().parent
sys.path[:0]=[str(V),str(V/'integer')]
import verify as v,rules as r,dual
from verify import need
U=10**9
err=F(1,50000000)
price=F(r.c.COST.x+r.c.COST.e,10**38)
need(err==F(20,U) and r.Q==10**38)
def up(x,u):
    return F(ceil(x*u),u)
def scalar(a):
    return F(a,U)
def pair(a):
    return tuple(map(scalar,a))
def times(z,w):
    a,b=z;c,d=w
    return (a*c-b*d,a*d+b*c)
def upper(z):
    x,y=z
    return F(isqrt(x*x+y*y)+1,U)
def units(val,f):
    result=val*f
    need(result.denominator==1)
    return int(result)
class Gather(dual.Box):
    def begin(self):
        self.raw=[]
        self.receipts=[]
    def vector(self,a):
        self.raw.append(a)
        return super().vector(a)
    def pos(self,y):
        ok=super().pos(y)
        need(ok,'unable to obtain reference slope')
        if self.collect:
            self.receipts.append((y.a,self.guess))
        return True

def take(row,word,common):
    den,h,theta=common
    _,lo,hi,P,k,T=row
    b=Gather(h,lo,hi)
    b.collect=False
    r.check_slope(b,k)
    roots=[];betas=[]
    for p in P[:len(word)]:
        b.begin()
        roots.append(r.root(p,den,b))
        betas.append((b.raw[0],b.raw[1]))
    b.begin()
    b.collect=True
    count=r.branch(word,T[word],roots,theta,b,k)
    need(count==len(b.receipts))
    return b,roots,betas,count

def literal(row,word,i,roots,angle):
    target,_,_,params,k,tree=row
    cs,y,ad,mu=tree[word]
    n=len(word)
    Y=scalar(y)
    P=upper(cs[-1])
    constant=times(pair(cs[-1]),pair(angle))[0]-P*err-scalar(mu)
    plain=constant-P*up(price,U**2)
    base=constant-P*up(price*Y/2,U**2)
    isolated=-P*up(price/(2*Y),U**2)
    re=[F(0)]*n; im=[F(0)]*n
    for j in range(n):
        cell,slot=divmod(i,15)
        if word[j]=='0':
            cell=167-cell
            slot=14-slot
        x,y,q,t,D,fee=roots[j][2][cell*15+slot]
        nom=pair((x,y));m=upper((x,y))
        q0=pair((q,t));B=scalar(D)
        e=F(fee,U**2);a=scalar(params[j][4])
        c=pair(cs[j]);C=upper(cs[j])
        add=times(c,nom)[0]-C*(e+err*(1+a))
        plain+=add-C*a*B
        base+=add-C*B*err
        cx,cy=times(c,q0)
        re[j]+=cx;im[j]+=cy
        for ell,u in ad:
            if j>=len(u):continue
            u0=pair(u[j]);M=upper(u[j])
            vx,vy=times(u0,nom)
            if not ell:
                fee0=M*(err+e+a*B)
                base-=vx+fee0
                isolated+=k*vx
                plain-=abs(vx)+fee0
            else:
                cap=scalar(params[ell-1][4])
                fee1=up(M*cap*(e+a*B),U**3)
                base-=fee1+M*(err*cap+m*err)
                plain-=fee1+M*cap*(m+err)
                re[ell-1]+=vx;im[ell-1]+=vy
    if plain>0:return True,units(plain,U**3),None,None
    mult=[(units(x,U**2),-units(y,U**2)) for x,y in zip(re,im,strict=True)]
    return False,units(base,U**3),units(isolated,U**3),mult

def check(row,word,common):
    box,roots,beta,count=take(row,word,common)
    den,H,theta=common
    lo,hi=row[1:3]
    m=box.n
    order=box.order
    need(m==2447 and sorted(order)==list(range(m)) and order[-1]==m-1)
    corr=list(zip(*H,strict=True))
    rawmods=list(zip(*(list(zip(*pair,strict=True)) for pair in beta),strict=True))
    j=0;direct_min=None;affine_min=None;neg=0
    for i,angle in enumerate(theta):
        quick,base,star,mult=literal(row,word,i,roots,angle)
        if quick:
            direct_min=min(direct_min or (base,i),(base,i));continue
        ref,(a,b)=box.receipts[j]
        j+=1
        L=lo[0]-20 if a>=0 else hi[0]+20
        M=lo[1]-20 if b>=0 else hi[1]+20
        digits=(ref+box.bias).to_bytes(18*m,'little')
        for u,k in enumerate(order):
            h,t=corr[k]
            raw=base + (star if k==m-1 else 0)
            for (p,q),(x,y) in zip(mult,rawmods[k],strict=True):
                raw+=p*x+q*y
            decoded=int.from_bytes(digits[18*u:18*(u+1)],'little')+1-2**143
            need(decoded==raw,'coupled scaling',i,k,raw,decoded)
            neg+=int(raw<=0)
            gap=raw+a*(L-h)+b*(M-t)
            need(gap>0,'failed scalar column',i,k)
            affine_min=min(affine_min or (gap,i,k),(gap,i,k))
    need(j==count and len(theta)==2520)
    return len(theta)-j,j,j*m,neg,direct_min,affine_min

def main():
    raw=(V/'data.json').read_bytes()
    print('SHA256',v.digest(raw),flush=True)
    records=v.decode(raw)
    for row in records:v.shape(row)
    data=r.c.common();start=time.monotonic()
    levels=sorted({tuple(t for t,_ in z[2]) for r0 in records for z in r0[5].values()})
    need(levels==[(),(0,),(0,6,14)])
    totals=[0]*4
    for group in levels:
        floor,i,word=min((z[3],i,w) for i,r0 in enumerate(records)
             for w,z in r0[5].items() if tuple(t for t,_ in z[2])==group)
        print('BEGIN',i,word,'features',group,'floor',floor,flush=True)
        ans=check(records[i],word,data)
        totals=[x+y for x,y in zip(totals,ans[:4],strict=True)]
        print('PASS index',i,'direct, affine, scalar comparisons, nonpositive before correction, minima in 1e-27, elapsed',*ans,round(time.monotonic()-start,3),flush=True)
    need(totals[0]+totals[1]==7560)
    print('PASS all three literal rows and signed digits',*totals)
if __name__=='__main__':main()
