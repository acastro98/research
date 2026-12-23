"""Audit the executable Lean task selection against the inventory and checker."""
from hashlib import sha256
from pathlib import Path
import sys,json,math

def need(ok,name):
    if not ok: raise ValueError(name)
def verify(lean,cpp,group):
    L=lean.splitlines()
    C=cpp.splitlines()
    S=group.splitlines()
    need(len(L)==680 and len(C)==562,'record count')
    need(L[-1]=='TOTAL 128 551 46101 25401651','totals')
    for i in range(551):
        a,b=L[i].split(' ',1)
        x,*row=C[i].split()
        need(a==x=='TYPE' and len(row)==11 and json.loads(b)==list(map(int,row)),('type',i))
    cohorts={}
    for i,row in enumerate(C[551:],1):
        a,w,*m=row.split()
        masks=list(map(int,m))
        need(a=='MASKS' and int(w)==i and len(masks)==math.comb(11,i) and
             masks==[m for m in range(2048) if m.bit_count()==i],('mask list',i))
        cohorts[i]=masks
    written=[]
    for row in S:
        if not row.startswith(('3_','4_')):continue
        name,_,n=row.split()
        key=tuple(map(int,name.split('_')))
        need(len(key)==6 and int(n)==551*len(cohorts[key[-1]]),row)
        written.append(key)
    need(len(written)==len(set(written))==128,'invocation count')
    actual=[]
    for row in L[551:-1]:
        a,*fields,masks=row.split(' ',7)
        key=tuple(map(int,fields))
        need(a=='COMMAND' and len(key)==6 and json.loads(masks)==cohorts[key[-1]],('actual',key))
        actual.append(key)
    need(actual==written,'commands')
    return ' '.join([str(len(actual)),str(sum(len(cohorts[k[-1]]) for k in actual)),sha256(lean.encode()).hexdigest()])

def main(paths):
    data=[Path(p).read_text() for p in paths]
    print('MATCH',verify(*data))
    L,C,S=[s.splitlines() for s in data]
    i=next(i for i,s in enumerate(S) if s.startswith('3_'))
    t=L[551].split('[',1)[0]
    def corruption(j,k,value):
        inputs=[L.copy(),C.copy(),S.copy()]
        inputs[j][k]=value
        try:verify(*['\n'.join(x)+'\n' for x in inputs])
        except ValueError:return 1
        raise AssertionError((j,k))
    cases=[(0,0,L[3]),(0,551,L[552]),(0,551,t+'[1]'),(0,551,t+'[1, 1]'),
        (0,-1,'TOTAL 128 551 46101 25401650'),(1,111,C[110]),
        (1,551,'MASKS 1 1 2 4'),(1,-1,'MASKS 11 2046'),(2,i,S[i+1]),
        (2,i,'3_0_0_0_0_1 early 6062'),(2,i,'')]
    print('INVALID inventories rejected',sum(corruption(*c) for c in cases))
if __name__=='__main__':main(sys.argv[1:])
