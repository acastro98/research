"""Adversarial checks on copies in memory, never used to prove an inequality."""
import sys,json,time,random
from pathlib import Path
from copy import deepcopy
V=Path(__file__).resolve().parent
sys.path[:0]=[str(V),str(V/'integer')]
import verify as v,rules as m,dual,control as c
from verify import need,S
checks=[]
def fails(name,test,expected):
    try:test()
    except (ValueError,ArithmeticError) as err:
        need(expected in str(err),'unexpected rejection',name,str(err))
        print('REJECT',name,str(err)[:110])
        checks.append(name);return
    raise ArithmeticError('missed mutation',name)

def shape_checks(z):
    v.shape(z)
    fails('duplicate',lambda:v.decode(b'{"1":0,"1":1}'),'duplicate')
    fails('float',lambda:v.decode(b'[243625000.0]'),'only exact')
    a=deepcopy(z);a[0]=243610000
    fails('old threshold',lambda:v.shape(a),'mass')
    a=deepcopy(z);a[4]=True
    fails('Boolean for k',lambda:v.shape(a),'slack')
    a=deepcopy(z);a[3][0][-1]=0
    fails('zero motion radius',lambda:v.shape(a),'window limits')
    a=deepcopy(z);a[3][0][2:4]=[0,0]
    fails('zero pivot',lambda:v.shape(a),'window limits')
    n=len(z[3]);w='1'*n
    a=deepcopy(z);del a[5][w]
    fails('one word lost',lambda:v.shape(a),'trailing')
    a=deepcopy(z);a[5]['0'+w[1:]]=a[5].pop(w)
    fails('wrong orientation',lambda:v.shape(a),'bit string')
    a=deepcopy(z);a[5][w][1]=0
    fails('zero tangent',lambda:v.shape(a),'tangent')
    a=deepcopy(z);a[5][w][3]=0
    fails('no margin',lambda:v.shape(a),'margin')
    a=deepcopy(z);a[5][w][2]=[[n+1,[[1,1]]]]
    fails('foreign predictor',lambda:v.shape(a),'correction')
    a=deepcopy(z);a[5]['1']=[[[1,0],[1,1]],1,[],1]
    fails('overlapping prefixes',lambda:v.shape(a),'sign gap or overlap')

def geometry(rows):
    v.tile(rows)
    def primary(a):c.cover([r[1:4]+[r[5]] for r in a],[[v.A+m.E,v.B-m.E]]*2)
    primary(rows)
    j=min(range(len(rows)),key=lambda i:(rows[i][2][0]-rows[i][1][0])*(rows[i][2][1]-rows[i][1][1]))
    a=deepcopy(rows)
    a[j][2][0]-=1
    fails('one billionth crack by area',lambda:v.tile(a),'hole')
    fails('one billionth crack by slabs',lambda:primary(a),'gap')
    a=deepcopy(rows);a[j][2][0]-=1
    a.append([v.T,a[j][1].copy(),[a[j][1][0]+1,a[j][2][1]],[],1,{}])
    fails('compensating overlap by area',lambda:v.tile(a),'overlap')
    fails('compensating overlap by slabs',lambda:primary(a),'gap')
    a=deepcopy(rows);a.pop(j)
    fails('omitted case',lambda:primary(a),'gap')

def packing():
    rng=random.Random(1949800)
    n=2447
    H=[[rng.randrange(-5*10**5,10**9) for i in range(n-1)]+[0] for _ in range(2)]
    box=m.Box(H,[0,0],[1,1])
    need(sorted(box.order)==list(range(n)) and box.order[-1]==n-1)
    for it in range(16):
        co=[rng.randrange(-(1<<67),1<<67) for _ in range(4)]
        cols=[[rng.randrange(-(1<<67),1<<67) for _ in range(n)] for _ in co]
        cols[0][0]=dual.HALF//(2**77)
        Y=sum((box.vector(x).times(t) for x,t in zip(cols,co)),box.one.times(0))
        w=Y.a+box.bias
        need(Y.b<dual.HALF)
        # Compare every decoded integer, including its sign, with a direct scalar expression.
        blob=w.to_bytes(n*18,'little')
        for k,j in enumerate(box.order):
            x=sum(a*z[j] for a,z in zip(co,cols,strict=True))
            d=int.from_bytes(blob[18*k:18*k+18],'little')
            need(d==x+dual.HALF-1 and (d>=dual.HALF)==(x>0))
    zero=m.Box([[0]*n,[0]*n],[-1,-1],[1,1])
    for j in (0,1,n//2,n-2,n-1):
        col=[1]*n;col[j]=0
        need(not zero.pos(zero.vector(col)),'zero accepted',j)
    need(zero.pos(zero.one.times(dual.HALF-1)))
    fails('packed overflow',lambda:zero.pos(zero.one.times(dual.HALF)),'majorant')
    print('PASS 16 signed dot products times',n,'decoded slots, including slack at last position')

def adverse(z):
    target,lo,hi,p,k,tree=z
    d,h,theta=c.common()
    def box():return m.Box(h,lo,hi)
    m.check_slope(box(),k)
    fails('invalid slack cap',lambda:m.check_slope(box(),99),'slack cap')
    a=p[0].copy();a[-1]=1
    fails('principal log leaves disk',lambda:m.calc(a),'principal log')
    a=p[0].copy();a[4]=a[7]-1
    fails('no room for motion',lambda:m.calc(a),'rouche')
    a=p[0].copy();a[6]=1
    fails('understated real strip',lambda:m.root(a,d,box()),'strip')
    a=p[0].copy();a[4]=1
    fails('understated predictor cap',lambda:m.root(a,d,box()),'beta')
    a=p[0].copy();a[5]=1
    fails('understated derivative cap',lambda:m.root(a,d,box()),'gamma')
    b=box()
    roots=[m.root(p[0],d,b)]
    r=[[[0,0],[0,0]],S,[],1]
    fails('zero separator',lambda:m.branch('1',r,roots,theta,b,k),'separation')
    # In the independent implementation the all-zero coefficient still pays a positive price.
    print('PASS all deliberately damaged local inputs rejected',len(checks))
if __name__=='__main__':
    z=v.decode(v.encode(v.decode((V/'data.json').read_bytes())[29]))
    shape_checks(z)
    packing()
    adverse(z)
    if '--full' in sys.argv:
        rows=v.decode((V/'data.json').read_bytes())
        geometry(rows)
        print('PASS including closed-square mutations',len(checks))
