#!/usr/bin/env python3
"""Independent no-size-cutoff enumeration. One CPU worker. Resume by source hash."""
from argparse import ArgumentParser
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
import tempfile, subprocess, sys, os, shlex, time
from math import gcd,prod
from itertools import product

V=Path(__file__).resolve().parents[1]
SRC=V/'scripts/nocap.cpp'
BASE=V/'base/clean10'
NAMES=('13','14','15a','15b','16a','16b','16c','16d','16e','17','18a','18b','19','20a','20b','20c','20d')
# Partitions of first-row orbits, not a division of the label space.
STRIDES=(1,1,1,1,2,1,1,1,1,2,6,2,6,24,10,8,4)
def require(cond,text):
    if not cond: raise AssertionError(text)
def hashbytes(b):return sha256(b).hexdigest()
def info(*a):print(datetime.now(timezone.utc).isoformat(timespec='seconds'),*a,flush=True)
def part_path(root,i,k):
    return root/f'g{i:02}_{k:03}.txt'

def read_parts(root,i):
    stride=STRIDES[i-1]
    counters=[[0,0] for _ in range(14)]
    rec={11:[],12:[],13:[]}
    mark=None
    for k in range(stride):
        out=part_path(root,i,k).read_text().splitlines()
        hdr=out[0].split()
        require(hdr[:2]==['type',str(i)] and hdr[-4:]==['stride',str(stride),'start',str(k)],'wrong header')
        z=hdr.index('first-orbits')
        dims=tuple(map(int,hdr[3:z]))
        expected=int(hdr[z+1])
        if mark is None: mark=(dims,expected)
        require(mark==(dims,expected),'inconsistent shards')
        seen=set()
        for row in out[1:]:
            a,*nums=row.split()
            if a=='distinct':
                require(nums[:2]==['normalized-at-zero','solutions'] and len(nums)==3 and nums[-1].isdecimal(),'invalid trailer')
                continue
            nums=list(map(int,nums))
            if a in ('prefix','penultimate','accepted'):
                pos={'prefix':11,'penultimate':12,'accepted':13}[a]
                require(len(nums)==1+4*pos,'wrong record length')
                rec[pos].append((nums[0],tuple(nums[1:])))
            elif a.isdecimal():
                j=int(a)
                require(1<=j<=13 and j not in seen and len(nums)==2,'corrupt count')
                seen.add(j)
                counters[j][0]+=nums[0];counters[j][1]+=nums[1]
            else:raise AssertionError('unexpected line')
        require(len(seen)==13,'incomplete counter')
    require(counters[1]==[expected,(prod(dims)//5)**4],'incomplete first level')
    for j in rec:
        require(counters[j]==[len(rec[j]),sum(z[0] for z in rec[j])],'incomplete terminal data')
    return dims,counters,rec

def legacy():
    groups=[]
    for row in (BASE/'results/difference_tables.txt').read_text().splitlines():
        p=row.split()
        if not p: continue
        if p[0]=='kernel':
            dims=tuple(map(int,p[3:p.index('symmetries')]))
            groups.append((dims,{},[],[]))
        elif p[0].isdecimal():
            groups[-1][1][int(p[0])]=list(map(int,p[1:]))
        elif p[0]=='prefix':
            groups[-1][2].append((int(p[1]),tuple(map(int,p[2:]))))
        elif p[0]=='accepted':groups[-1][3].append((None,tuple(map(int,p[1:]))))
    require(len(groups)==17,'legacy enumeration')
    return groups

def expand(records,dims):
    if not records:return set()
    # All groups which survive to 11 in the historical search are cyclic,
    # possibly in CRT coordinates C5 x Cm, 5 coprime to m.
    size=prod(dims)
    require(len(dims)==1 or (len(dims)==2 and dims[0]==5 and gcd(5,dims[1])==1),
            'new noncyclic survivor, inspect')
    def image(x,a):
        if len(dims)==1:return x*a%size
        return (a*x)%5+5*((a*(x//5))%dims[1])
    out=set()
    for weight,values in records:
        local=set()
        for a in range(1,size):
            if gcd(a,size)!=1:continue
            u=pow(a,-1,5)
            val=tuple(image(values[i+((d*u)%5)-1],a)
                      for i in range(0,len(values),4) for d in range(1,5))
            local.add(val)
        if weight is not None:require(len({v[:4] for v in local})==weight,'orbit first-table weight')
        out.update(local)
    return out

def closed_forms():
    # Normalized at zero. F_13 = -c. Construct the proposed answers
    # directly, not by reading the discovery output.
    ans=set()
    for a,l,r in product(range(1,100),range(2),range(2)):
        if gcd(a,100)!=1: continue
        word=[]
        for i in range(1,14):
            P=sum(2 if j%2 else 1 for j in range(1,i+1))
            for d in range(1,5):
                x=(pow(a,-1,5)*d)%5
                t=(P*x+5*(x>=3)*(r*(i==12)-l*(i==1)))%100
                word.append(a*t%100)
        ans.add(tuple(word))
    require(len(ans)==160,'formula multiplicity')
    return ans

def check(root,ids,report):
    history=legacy()
    chains=closed_forms()
    print('type  kernel  first orbits  uncapped raw level 3  raw levels 11,12,13  (legacy matched)',file=report)
    for i in ids:
        dims,ct,records=read_parts(root,i)
        old,ref,pref,accepted=history[i-1]
        require(dims==old,'type ordering')
        # A weaker set of search restrictions can only give more prefixes.
        for j in range(1,12):
            require(ct[j][1]>=ref[j][1],f'prefix deficit at {i},{j}')
        for j in (1,11,12,13):require(ct[j]==ref[j],f'boundary mismatch at {i},{j}')
        raw=[expand(records[j],dims) for j in (11,12,13)]
        require(len(raw[0])==ct[11][1] and raw[0]==expand(pref,dims),'literal expanded prefixes differ')
        require(len(raw[1])==ct[12][1],'repeated penultimate table')
        require(len(raw[2])==ct[13][1] and raw[2]==expand(accepted,dims),'full candidates differ')
        require(raw[2]==(chains if dims==(100,) else set()),'candidate formula failure')
        print(i,prod(dims)//5,ct[1][0],ct[3][1],*(ct[j][1] for j in (11,12,13)), 'OK',file=report)
    if len(ids)==17:
        print('PASS all 17 groups. No fibre-size cutoff at any stage.',file=report)
        print('All raw prefixes at 11 matched literally. All 160 full tables matched the explicit family.',file=report)
    else:print('Subset only',ids,file=report)

def main():
    arg=ArgumentParser()
    arg.add_argument('--run',action='store_true',help='perform any missing full counts (expensive)')
    arg.add_argument('--directory',type=Path,default=V/'registros/nocap')
    arg.add_argument('--ids',type=int,nargs='+',default=list(range(1,18)))
    a=arg.parse_args()
    require(len(a.ids)==len(set(a.ids)) and all(i in range(1,18) for i in a.ids),'bad indices')
    root=a.directory.resolve()
    src_hash=hashbytes(SRC.read_bytes())
    version=root/'source.sha256'
    if a.run and not version.exists():
        root.mkdir(exist_ok=True,parents=True)
        require(not list(root.glob('g*.txt')),'missing version in existing results')
        version.write_text(src_hash+'\n')
    require(version.read_text().strip()==src_hash,'wrong source revision')
    if a.run:
        (V/'ensayos').mkdir(exist_ok=True)
        cmd=shlex.split(os.environ.get('CXX','c++'))
        flags=['-std=c++17','-O3','-Wall','-Wextra','-pedantic']
        info('G01','pid',os.getpid(),src_hash,subprocess.check_output(cmd+['--version'],text=True).splitlines()[0],*flags)
        with tempfile.TemporaryDirectory(dir=V/'ensayos') as tmp:
            exe=Path(tmp)/'nocap'
            subprocess.run(cmd+flags+[str(SRC),'-o',str(exe)],check=True,cwd=tmp)
            for i in a.ids:
                stride=STRIDES[i-1]
                for k in range(stride):
                    path=part_path(root,i,k)
                    if path.exists():continue
                    info('START',i,'shard',k,'stride',stride)
                    t=time.monotonic()
                    p=subprocess.run([str(exe),str(i),str(stride),str(k)],stdout=subprocess.PIPE,cwd=tmp)
                    if p.returncode:
                        (root/(path.name+'.failed')).write_bytes(p.stdout)
                        raise RuntimeError(f'failure at {i} {k} exit {p.returncode}')
                    staged=path.with_suffix('.partial')
                    staged.write_bytes(p.stdout);staged.replace(path)
                    info('SAVED',path.name,hashbytes(p.stdout),'wall',round(time.monotonic()-t,2))
                check(root,[i],sys.stdout)
    check(root,a.ids,sys.stdout)
if __name__=='__main__':main()
