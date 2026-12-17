"""An individual predictor can exceed a conditional bound on its mean."""
from pathlib import Path
import sys, json, hashlib
anc=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(anc))
from balls import *
raw=(anc/'data.json').read_bytes()
check(hashlib.sha256(raw).hexdigest()=='2ced1557933a87c3a5eee4e2cc3de4a2960f088e100e6babde6e7cc10a0a79d0')
T=rat(2239,500);R=rat(24361,10000);S=10**9
d=R-rat(2)+T.cs()[1].scale(2)/T
l,u,p,tree=json.loads(raw)[0]
wx,wy,bx,by,a,g,r=p[0]
w=rat(wx,S)+I*rat(wy,S); b=rat(bx,S)+I*rat(by,S); t=rat(1,20)
den=ONE-(T*t).cs()[0]
beta=(d*(ONE-(w*t).cs()[0])/den-(R-rat(2)+w.cs()[1].scale(2)/w))/b
check(a==11822656 and beta.bot()*S>17469433*Q and beta.top()*S<17469434*Q)
h=(T/rat(25)).sq()*(ONE-(t.scale(25)).cs()[0])/den
check((h.x-h.e)*S>u[0]*Q)
print('First box and first mode, lag 1/20. Units 10^(-9).')
print('mean cap',a,'individual modulus interval',beta.bot()*S//Q,up(beta.top()*S,Q))
print('first coordinate lower', (h.x-h.e)*S//Q, 'box upper',u[0])
print('The lag column alone is outside the mean constraint. Use a slope correction in the pointwise argument.')
