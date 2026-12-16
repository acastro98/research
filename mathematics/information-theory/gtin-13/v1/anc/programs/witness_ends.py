"""Generate terminal certificates for G01 from the 484 archived 11-row prefixes.
Only the verifier in verify_ends.py is needed to check the resulting witnesses.
A search can omit forbidden differences and still be sound if enough remain.
"""
from pathlib import Path
from itertools import product
from hashlib import sha256
from gzip import GzipFile
import json
import argparse
if not __debug__:raise RuntimeError('omit -O')
V=Path(__file__).resolve().parents[1]
table_file=V/'base/clean10/results/difference_tables.txt'

def initial():
    for line in table_file.read_text().splitlines():
        p=line.split()
        if p[0]=='kernel':m=int(p[1])
        if p[0]=='prefix':
            assert m in (17,18,19,20)
            data=list(map(int,p[2:]))
            assert len(data)==44
            yield m,int(p[1]),tuple(tuple([0]+data[i:i+4]) for i in range(0,44,4))

def to_int(z,m):
    if m==20:return z
    return z%5+5*((z//5-z%5)*pow(5,-1,m)%m)

def mixed(z,m):
    return z if m==20 else z%5+5*(z%m)

def digits(z):
    return ''.join('06284'[j] for j in z)

def inspect(m,rows):
    N=5*m
    k=len(rows)+1
    R=[[to_int(t,m) for t in r] for r in rows]
    # At a slot ending in 0,d store one actual path for each value
    # of the preceding table sum difference. Slot 1 stays free.
    states=[{} for _ in range(5)]
    for j in range(3,k+1):
        f=R[j-2]
        new=[{} for _ in range(5)]
        for d in range(5):
            out=new[d]
            for a in range(5):
                v=(f[-a%5]-f[(d-a)%5])%N
                x=(0,)*(j-3)+(a,)
                out[v]=(x+(0,),x+(d,))
                change=f[-a%5]-f[d]
                for prev,(x,y) in states[-a%5].items():
                    value=(prev+change)%N
                    if value not in out:
                        out[value]=(tuple((i+a)%5 for i in x)+(0,),tuple((i+a)%5 for i in y)+(d,))
            assert all(len(x)==j-1 and x[-1]==0 and y[-1]==d for x,y in out.values())
        states=new
    forbidden=[set() for _ in range(5)]
    P=[0]+[(j+(j+1)//2)%5 for j in range(1,14)]
    pairs=[]
    for d in range(1,5):
        for v,(x,y) in sorted(states[d].items()):
            if (v+P[k]*d)%5:continue
            forbidden[d].add(-v%N)
            if k==12:x=x+(d,);y=y+(d,)
            a=(-3*sum((1 if j%2==0 else 2)*z for j,z in enumerate(x,2)))%5
            x=(a,)+x;y=(a,)+y
            pairs.append([digits(x),digits(y)])
    # Enumerate candidate increments around a 5-cycle, shortest domain first.
    avail=[{0}]+[set(range(P[k]*d%5,N,5))-forbidden[d] for d in range(1,5)]
    allowed=[{z for z in avail[d] if (-z)%N in avail[-d%5]} for d in range(5)]
    step=min((1,2),key=lambda d:len(allowed[d]))
    step2=2*step%5
    def rings():
        for t in product(sorted(allowed[step]),repeat=4):
            u=t+(-sum(t)%N,)
            if u[-1] not in allowed[step]:continue
            if any((u[j-1]+u[j])%N not in allowed[step2] for j in range(5)):continue
            r=[0]*5
            for j in range(1,5):r[j*step%5]=mixed(sum(t[:j])%N,m)
            yield tuple(r)
    return pairs,sorted(rings())

def generate(dest):
    if dest.exists():raise FileExistsError('Refusing to overwrite '+str(dest))
    dest.parent.mkdir(exist_ok=True,parents=True)
    records=pairs=0
    data=[]
    for m,wt,F in initial():
        W,ext=inspect(m,F)
        data.append([m,wt,F,W])
        records+=1;pairs+=len(W)
        for t in ext:
            W2,z=inspect(m,F+(t,))
            data.append([m,wt,F+(t,),W2])
            records+=1;pairs+=len(W2)
    assert records==556
    with dest.open('wb') as out:
        with GzipFile(filename='',fileobj=out,mode='wb',mtime=0) as g:
            for d in data:g.write((json.dumps(d,separators=(',',':'))+'\n').encode())
    print('Witness records',records,'pairs',pairs,'sha256(gzip)',sha256(dest.read_bytes()).hexdigest())

if __name__=='__main__':
    arg=argparse.ArgumentParser()
    arg.add_argument('--out',type=Path,required=True)
    generate(arg.parse_args().out)

