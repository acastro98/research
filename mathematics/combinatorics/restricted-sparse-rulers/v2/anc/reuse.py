"""Direct substitution into the published data. A cap, not an algorithm, is tested."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent/'integer'))
from balls import *
S=10**9
# v1 anc/data.json, zero-based indices 52, 7. Only these entries are used.
# Original SHA-256 2ced1557933a87c3a5eee4e2cc3de4a2960f088e100e6babde6e7cc10a0a79d0
l,u=[374500000, 374500000],[500000000, 437250000]
wr,wi,br,bi,a,g,r=[54951286549, 2903989500, 12487795, 330841589, 43658152, 20973978, 45818820]
check([wr,wi,br,bi,a]==[54951286549,2903989500,12487795,330841589,43658152])
w=rat(wr,S)+I*rat(wi,S);b=rat(br,S)+I*rat(bi,S)
t=rat(23,1000);theta=rat(2239,500)
def pos(y):return abs(y.y)<=y.e and y.x>y.e
def loss(z):return ONE-(z*t).cs()[0]
def report(z):
    check(abs(z.y)<=z.e)
    return ((z.x-z.e)*S//Q,up((z.x+z.e)*S,Q))
d=loss(theta)
check(pos(d))
for j,n in enumerate([25,57]):
    h=(theta/rat(n)).sq()*loss(rat(n))/d.scale(2)
    check(pos(h-rat(l[j],S)) and pos(rat(u[j],S)-h))
    print('h',n,report(h),'inside',l[j],u[j])
for s in (243610000,243625000):
    R=rat(s,10**8)
    def base(z):return R-ONE.scale(2)+z.cs()[1].scale(2)/z
    mass=base(theta)/d.scale(2)
    check(pos(mass) and pos(R-ONE.scale(2)-mass))
    cap=rat(a,S)
    m=(mass*loss(w)-base(w))/b
    if s==243610000:check(m.top()*1000<23*Q)
    else:check(m.bot()*1000>51*Q)
    print('target',s,'paired mass / 1e9',report(mass),'predictor norm / 1e9',
          (m.bot()*S//Q,up(m.top()*S,Q)),'old cap',a)
    # Beyond 32 use the bound 2/32 for 2*sinc, and 2*mass for the debit.
    check(pos(R-ONE.scale(2)-mass.scale(2)-rat(1,16)-rat(1,2000)))
    # On cells of length 1/32 a uniform bound 2 on the second derivative
    # gives error 2/(8*32^2)=1/4096 from linear interpolation.
    floor=rat(1,2000)+rat(1,4096)
    check(pos(R-floor))
    for k in range(1,32**2+1):
        x=rat(k,32)
        check(pos(base(x)-mass*loss(x)-floor))
    print('PASS even spectrum > 1/2000 via 1024 cells and tails')
print('PASS stored calibration fails at 1949/800 even on the positive-spectrum law. No factor asserted.')
