"""Exact illustration on the first rectangle of the ER01 certificate.

Run as python3.11 -BS coupling.py with data.json and balls.py in the
same directory.
"""
from pathlib import Path
import sys,json,hashlib
src=Path(__file__).resolve().parent
sys.path.insert(0,str(src))
from balls import *
raw=(src/'data.json').read_bytes()
check(hashlib.sha256(raw).hexdigest()=='2ced1557933a87c3a5eee4e2cc3de4a2960f088e100e6babde6e7cc10a0a79d0')
l,u,params,tree=json.loads(raw)[0]
check(len(params)==17 and l==[-2000000]*2 and u==[123500000]*2)
cs,_=tree['1'*17]
S=10**9
R=rat(24361,10000)
T=rat(2239,500)
d=R-rat(2)+T.cs()[1].scale(2)/T
x=rat(29,50)
y=x-rat(179,200)
def pair(p,s=1):return rat(p[0],s)+I*rat(p[1],s)
C=pair(cs[-1])
test=(rat(19,20),ONE)
for t in test:
    den=ONE-(T*t).cs()[0]
    # The normalized point mass corresponds to an allowed lag budget.
    left=R-rat(2)-d/den
    check(left.x>left.e)
    for k,j in enumerate((25,57)):
        h=(T/rat(j)).sq()*(ONE-(t.scale(j)).cs()[0])/den
        check((h.x-h.e)*S>l[k]*Q and (h.x+h.e)*S<u[k]*Q)
    print('admissible coordinates and residual mass',t.x*20//Q,'/20')

def score(choices):
    v=C*(I*T*x).exp()
    for rec,h,loc in zip(params,cs[:-1],choices,strict=True):
        w=pair(rec[:2],S);b=pair(rec[2:4],S)
        t=test[loc]
        d0=ONE-(T*t).cs()[0]
        beta=(d*(ONE-(w*t).cs()[0])/d0-(R-rat(2)+w.cs()[1].scale(2)/w))/b
        check(beta.top()*S<=rec[4]*Q)
        f=(-I*w*y).exp()
        v=v+pair(h)*f*(ONE-I*y*beta)
    # Form an outward interval in millionths after dividing by |C|.
    k=C.bot()
    j=C.top()
    check(k>0)
    return (min((v.x-v.e)*10**6//a for a in (k,j)),
            max(up((v.x+v.e)*10**6,a) for a in (k,j)))

for label,flags in [('same 19/20',[0]*17),('same 1',[1]*17),('alternating',[i%2 for i in range(17)])]:
    lo,hi=score(flags)
    print(label,'enclosure in millionths',lo,hi)
    check(hi < -4000 if label=='alternating' else lo > 42000)
print('PASS common pointwise left side before Taylor penalties vs separated shifts')
