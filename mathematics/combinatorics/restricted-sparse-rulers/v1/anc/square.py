"""Supplementary range and unconditional numerical checks for PointTest.
Use the same directory as the three main programs and the frozen input.
"""
from check import *
from fractions import Fraction as F
import hashlib

def main_extra(file):
    raw=open(file,'rb').read()
    check(hashlib.sha256(raw).hexdigest()=='2ced1557933a87c3a5eee4e2cc3de4a2960f088e100e6babde6e7cc10a0a79d0')
    check(16844*Q<(DELTA.x-DELTA.e)*10**7 and (DELTA.x+DELTA.e)*10**7<16845*Q)
    gap=(ONE-(T*L).cs()[0]).lower().x
    check(gap>Q)
    print('delta in (0.0016844,0.0016845), d_theta(L)>1')
    den,h,theta=common()
    for om,u in zip((25,57),h,strict=True):
        check(min(u)-E>=-S//500 and max(u)+E<=501*S//500)
        print('omega, endpoints including errors in units 1e-9',om,min(u)-E,max(u)+E)
    data=json.loads(raw)
    cover(data,[[-S//500+E,501*S//500-E]]*2)
    print('closed square [-.002,1.002]^2 covered including edges')
    check(F(15608010763,10**10)**2<F(24361,10000))
    check(F(2436776637802093,10**15)<F(15610178212,10**10)**2)
    x=F(4478,1000)
    # Independent alternating expansion, k=12 degree 25, first omitted negative.
    val=sum((-1)**k*x**(2*k)/factorial(2*k+1) for k in range(13))
    check(F(16844,10**7)<F(4361,10000)+2*(val-x**26/factorial(27)))
    check(F(4361,10000)+2*val<F(16845,10**7))
    m=F(41037819572251545,10**17)
    check(1/m<F(2436776637802092,10**15))
    check(1/m<F(157,100)**2 and 2**120>10**36)
    check(1/m+4*F(157,100)*F(1,10**18)+4*F(1,10**36)<F(2436776637802093,10**15))
    bound=F(24361,10000)
    old=F(243471,100000)
    upper=F(2436776637802093,10**15)
    spline=F(2436776645,10**9)
    check(3*(bound-old)>2*(upper-old) and 3*(bound-old)>2*(spline-old))
    print('fraction of squared interval removed between Patel and the comparison', (bound-old)/(upper-old))
    print('PASS numeric comparisons, delta and complete square')

if __name__=='__main__':main_extra(sys.argv[1])
