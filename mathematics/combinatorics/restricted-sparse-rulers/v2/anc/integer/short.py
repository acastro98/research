from fractions import Fraction as F
import json
from pathlib import Path

from balls import check,ONE,rat
from dual import E,S
from math import factorial
R=F('2.43625')
T=F('4.478')
def check_spans():
    # By the alternating series tail, truncate sin at 25 and cos at 24.
    # Their next terms are negative, which gives upper bounds.
    sin=sum((-1)**k*T**(2*k+1)/factorial(2*k+1) for k in range(13))
    cos=sum((-1)**k*T**(2*k)/factorial(2*k) for k in range(13))
    check(sin<-F('.972') and cos<-F('.23') and 2*(1-cos)>R)
    d=R-2-F('1.944')/T
    check(F('.002')<d<F('.00225'),'small loss range')
    terms=[]
    for n in range(2,501):
        x=T/(2*n)
        check(x*x<2)
        slack=F('1.23')-n*F('.00225')-F('.972')*x/2
        check(slack>F('.1'))
        terms.append((slack,n))
    print('PASS 1..500 at R=2.43625, loss',d,'safe ceiling 9/4000, minimal spare mass and span',*min(terms))
    check(1+F(1,501)<F('1.002') and 24*501**2>6000000)
    print('PASS 501 onward smoothing constants only')
