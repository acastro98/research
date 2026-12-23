"""Independent streaming check for EP0902. Standard Python 3.11. See STREAM.md."""
from argparse import ArgumentParser
from datetime import datetime, timezone
from pathlib import Path
from math import comb
from hashlib import sha256
from collections import Counter
import os,sys,resource,subprocess,re,time
def need(test,why):
    if not test:raise ValueError(why)
def digest(file):return sha256(Path(file).read_bytes()).hexdigest()
def stamp():return datetime.now(timezone.utc).isoformat()
def name(key):return '_'.join(map(str,key))
def schedule(source):
    text=source.read_text()
    need(digest(source)=='ccad45c85d113a73775df62e590f8179126ec5abe5c89a97324d2b1582193a18',source)
    block=text.split('def scheduled (d r c a b h : Int) : Prop :=\n',1)[1].split('\n\nset_option',1)[0]
    rows=block.splitlines()
    need(len(rows)==40,'schedule')
    done=[]
    for i,line in enumerate(rows):
        form='  (d = # ∧ r = # ∧ c = # ∧ a = # ∧ b = # ∧ # ≤ h ∧ h ≤ #)'+(' ∨' if i<39 else '')
        need(re.sub('[0-9]+','#',line)==form,line)
        d,r,c,a,b,lo,hi=map(int,re.findall('[0-9]+',line))
        need(d in (3,4) and 1<=lo<=hi<=11,line)
        done.extend((d,r,c,a,b,h) for h in range(lo,hi+1))
    need(len(done)==len(set(done))==128,'number of calls')
    need(sum(551*comb(11,x[-1]) for x in done)==25401651,'number of placements')
    return done

def part(key):
    d,r,c,a,b,g=key
    if key==(3,1,0,0,0,8):return 'singleton'
    if (r,c,a,b)==(0,0,2,0):return 'two'
    if (r,c,a,b)==(0,0,1,2):return 'mixed'
    if d==4:return 'short' if (a,b)!=(0,1) else 'triangle'
    if r==1 and not (c or a or b):return 'empty'
    j=14-6*r-3*c-2*a-b
    if g<=3 or j<8:return 'early'
    if j in (8,9) and j==g:return 'binary'
    if j<=9 and c==0:return 'low'
    return 'small'

def audit(path,key,pilot):
    d,r,c,a,b,g=key
    f=39-r-c-a-b
    j=6*f+5*b+4*a+3*(c-(d==4))-220
    prefix=[*key]
    start,stride=pilot if pilot else (0,1)
    first="CALL "+" ".join(map(str,prefix))+f" start {start} stride {stride}"
    code=path.with_suffix('.check')
    gen=path.with_suffix('.guide')
    lines=code.read_text().splitlines()
    out=gen.read_text().splitlines()
    count=len(range(start,551,stride))
    need(len(lines)==count+2 and lines[0]==first,code)
    label='PILOT' if pilot else 'CHECKED'
    need(len(out)==count+4 and out[-2]==('PARTIAL' if pilot else f'PROVED {j} {g} {c} {a} {b} {f}'),gen)
    need(lines[-1].startswith(label+' words '),lines[-1])
    prev=[0]*9
    for pos,i in enumerate(range(start,551,stride),1):
        nums=list(map(int,lines[pos].split()))
        need(len(nums)==10 and nums[0]==i,(path,pos,i))
        need(all(p<=q for p,q in zip(prev,nums[1:])),(path,pos,'cumulative'))
        prev=nums[1:]
        n,v,s,h,p,x,y,l,w=prev
        need(n==pos*comb(11,g) and v==n+2*s and h+p+x==n+s and p<=y,(path,pos,'tree'))
        need(w==3*n+4*s+246*y and (s==0)==(l==0) and l<=s,(path,pos,'language'))
        # Cross-check the untrusted generator counters, without taking them as proofs.
        row=out[pos].split()
        need(int(row[0])==i and row[1::2]=='starts visits bounds prices tight steps exact splits depth unresolved elapsed'.split(),row)
        r1,v1,h1,p1,z1,steps,x1,s1,l1,bad=map(int,row[2:-1:2])
        need((r1,v1,h1,p1,z1+p1,x1,s1,l1,bad)==(n,v,h,p,y,x,s,l,0),(path,i,'mismatch'))
    need(int(lines[-1].split()[2])==w+1 and out[-1]==f'SENT {w+1} words',path)
    need(out[-3].startswith('split counts ') and sum(map(int,out[-3].split()[2:]))==s,path)
    return (n,v,s,h,p,x,y,l,w+1)

def stats():
    child=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.monotonic(),child.ru_utime,child.ru_stime

def launch(path,key,pilot,binaries):
    d,*p=key
    base=path.with_suffix('.guide')
    record=path.with_suffix('.check')
    diagnostic=path.with_suffix('.err')
    tool=binaries/('propose' if d==3 else 'delete')
    argv=list(map(str,p+list(pilot)))
    start=stats()
    print("BEGIN",path,*key,*pilot,stamp(),flush=True)
    with base.open('xb') as log,record.open('xb') as receipt,diagnostic.open('xb') as reason:
        with subprocess.Popen([tool]+argv,stdout=subprocess.PIPE,stderr=log) as guide:
            try:
                with subprocess.Popen([binaries/'integer',str(d)]+argv,stdin=guide.stdout,stdout=receipt,stderr=reason) as verifier:
                    guide.stdout.close()
                    code=verifier.wait()
                status=guide.wait()
            finally:
                guide.stdout.close()
    need(code==status==0 and diagnostic.stat().st_size==0,(path,code,status,reason.name))
    measured=[round(y-x,6) for x,y in zip(start,stats())]
    print('EXIT',path,stamp(),'elapsed user system',*measured,flush=True)

def finish(path,key,pilot):
    need(path.with_suffix('.err').stat().st_size==0,path)
    totals=audit(path,key,pilot)
    print("PILOT" if pilot else "VALID",path,*key,*pilot,digest(path.with_suffix('.check')),
          digest(path.with_suffix('.guide')),*totals,flush=True)
    return totals

def main():
    parser=ArgumentParser()
    parser.add_argument('mode',choices=['list','run','resume','read','pilot','pilot-read'])
    parser.add_argument('folder',nargs='?',type=Path,default=Path('work/test'))
    parser.add_argument('groups',nargs='*')
    parser.add_argument('--schedule',type=Path,default=Path('Schedule.lean'))
    parser.add_argument('--bin',type=Path,default=Path('work'))
    cfg=parser.parse_args()
    todo=schedule(cfg.schedule)
    print('SCHEDULE',len(todo),sorted(Counter(map(part,todo)).items()))
    if cfg.mode=='list':
        for key in todo:print(name(key),part(key),551*comb(11,key[-1]))
        return
    need(digest('rr.txt')=='761abe7d201beccb7b70caa39c35c755ab46538f9bee0b4c9fec11873dfe3aa2','wrong catalogue')
    pilots=cfg.mode.startswith('pilot')
    if pilots:
        need(bool(cfg.groups),'no pilot')
        calls=[]
        for item in cfg.groups:
            text,point=item.split('=')
            key=tuple(map(int,text.split('_')))
            need(key in todo and 0<=int(point)<551,item)
            calls.append((key,(int(point),551)))
    else:
        groups=cfg.groups or sorted(set(map(part,todo)))
        need(set(groups)<=set(map(part,todo)) and len(set(groups))==len(groups),groups)
        calls=[(key,()) for group in groups for key in todo if part(key)==group]
    if cfg.mode not in ('read','pilot-read'):
        cfg.folder.mkdir(parents=True,exist_ok=True)
        for f in ('propose','delete','integer'):print('EXEC',f,digest(cfg.bin/f))
    print("BEGIN BATCH",cfg.mode,stamp(),len(calls),flush=True)
    result=[]
    for key,pilot in calls:
        base=cfg.folder/(name(key)+('_at_'+str(pilot[0]) if pilots else ''))
        if cfg.mode in ('run','pilot') or cfg.mode=='resume' and not base.with_suffix('.check').exists():
            launch(base,key,pilot,cfg.bin)
        result.append(finish(base,key,pilot))
    totals=[(max if i==7 else sum)(col) for i,col in enumerate(zip(*result))]
    print("TALLY",len(calls),*totals,stamp())
    if not pilots and set(k for k,_ in calls)==set(todo):
        need(totals[0]==25401651,'starts')
        print('ALL 128 INVESTIGATIONS CHECKED' if cfg.mode!='read' else 'ALL 128 RECEIPTS READ')
    else:print('SELECTED ONLY')
if __name__=='__main__':main()
