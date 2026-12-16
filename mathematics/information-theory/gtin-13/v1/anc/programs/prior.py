"""Literal comparisons with the ordinary two VT encoders and a parity split.
All words are synthetic. Optional --csv prints paired witnesses for all states.
"""
from itertools import combinations,product
from pathlib import Path
import sys,argparse
V=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(V/'base/clean10/src'))
import gtin
if not __debug__:raise RuntimeError('omit -O')

def dvt(x,q):
    # Backward differences and final symbol. Ordinary position weights.
    t=sum(i*((u-v)%q) for i,(u,v) in enumerate(zip(x,x[1:]+[0]),1))
    assert t==sum(x)+q*sum(i for i in range(1,len(x)) if x[i-1]<x[i])
    return t%(q*len(x))

def terms():
    T,D={},{}
    for i,j in combinations(range(12),2):
        for a,b in product(range(1,10),repeat=2):
            x=[0]*13
            x[i],x[j]=a,b
            x[-1]=-sum(u*w for u,w in zip(x,[1,3]*6+[1]))%10
            s=''.join(map(str,x))
            assert gtin.valid(s)
            ascent=sum(k for k in range(1,13) if x[k-1]<=x[k])%13
            ten=13*(sum(x)%5)+ascent
            assert gtin.baseline(s)==ten
            z=dvt(x,10)
            assert z%2==sum(x)%2==0
            T.setdefault(ten,s)
            D.setdefault(z,s)
    assert set(T)==set(range(65))
    assert set(D)==set(range(0,130,2))
    return T,D

def split(s):
    # Xie, Sun and Ge, arXiv:2606.15379, Thm. VI.4 at q=10.
    x=list(map(int,s))
    return dvt([u%2 for u in x],2),sum(u//2 for u in x[::2])%5,sum(u//2 for u in x[1::2])%5

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--csv',action='store_true')
    a=parser.parse_args()
    T,D=terms()
    x='2000000000008';y='0020000000008'
    assert gtin.valid(x) and gtin.valid(y) and x[1:]==y[:2]+y[3:]
    assert split(x)==split(y)==(0,0,0)
    assert [gtin.tag(z) for z in (x,y)]==[0,3]
    if a.csv:
        print('tenengolts_index,tenengolts_input,dvt_syndrome,dvt_input')
        for k in range(65):print(k,T[k],2*k,D[2*k],sep=',')
        return
    print('Exactly two nonzero payload positions and the required check. Words tested',66*9*9)
    print('Ordinary Tenengolts with known parity',len(T),'states, 0 to 64')
    print('Unscaled decimal differential VT',len(D),'states, all even modulo 130')
    print('Parity and two quotient sums',x,y,'trace',x[1:],'both',split(x),'G01 tags',gtin.tag(x),gtin.tag(y))
    print('PASS attained ranges and scope example. No claim about minimum recoding of another syndrome.')
if __name__=='__main__':main()
