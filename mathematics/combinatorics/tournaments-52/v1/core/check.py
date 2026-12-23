#!/usr/bin/env python3
"""EP0902 private verification. See the accompanying reproduction record."""
from argparse import ArgumentParser
from datetime import datetime,timezone
from hashlib import sha256
from pathlib import Path
import json,math,os,re,shutil,subprocess,sys,time

R=Path(__file__).resolve().parent
S=R/'src'
D=R/'data'
A=R/'lean'
MAN=R/'MANIFEST.sha256'
PY=[sys.executable,'-I','-S','-B','-u']
CXX=os.environ.get('CXX','c++')
LEAN=os.environ.get('LEAN','lean')
NAMES=['propose','delete','integer']
def need(b,why):
    if not b:raise ValueError(why)
def stamp():return datetime.now(timezone.utc).isoformat()
def sha(p):return sha256(p.read_bytes()).hexdigest()
def inputs():
    need(not MAN.is_symlink(),'manifest')
    rows=MAN.read_text().splitlines()
    need(len(rows)==149,'input count')
    seen=set()
    for line in rows:
        digest,name=line.split()
        p=R/name
        need(p.resolve()==p and p.is_relative_to(R) and p.is_file() and name not in seen,name)
        need(sha(p)==digest,'input digest '+name)
        seen.add(name)
    actual={str(p.relative_to(R)) for p in R.rglob('*') if p.is_file()
          and p.relative_to(R).parts[0]!='work' and p!=MAN}
    need(actual==seen,('unexpected inputs',actual^seen))
    print("MATCHING INPUTS",len(rows),sha(MAN),flush=True)

def call(args,env,cwd=R,show=True):
    a=list(map(str,args))
    print('CALL',*a,flush=True)
    t=time.monotonic()
    p=subprocess.run(a,cwd=cwd,env=env,check=True,text=True,stdout=subprocess.PIPE)
    if show:print(p.stdout,end='',flush=True)
    print("seconds",round(time.monotonic()-t,3),flush=True)
    return p.stdout

def compiler(src,binary,env,extra=()):
    call([CXX,'-O3','-std=c++17','-Wall','-Wextra','-pedantic-errors',*extra,src,'-o',binary],env)
    need(binary.is_file() and os.access(binary,os.X_OK),binary)
    print('BUILT',binary.name,sha(binary),flush=True)

def schedule(env,show=False):
    a=call(PY+[S/'pipe.py','list','--schedule',A/'Schedule.lean'],env,show=show)
    lines=a.splitlines()
    need(len(lines)==129 and lines[0].startswith('SCHEDULE 128 '),'size')
    seen={}
    for line in lines[1:]:
        key,group,n=line.split()
        nums=tuple(map(int,key.split('_')))
        need(len(nums)==6 and nums[0] in (3,4) and nums not in seen,line)
        need(int(n)==551*math.comb(11,nums[-1]),line)
        seen[nums]=(group,int(n))
    need(sum(n for g,n in seen.values())==25401651,'wrong number of root masks')
    print('EXACT SCHEDULE',len(seen),sum(n for g,n in seen.values()),flush=True)
    return seen

def quick(folder,env):
    p=folder/'signed'
    p.mkdir()
    call(PY+[S/'pack.py',D,p],env)
    for n in ('cap.dat','special.dat'):need(sha(D/n)==sha(p/n),n)
    data=[D/'cap.json',D/'special.json']
    call(PY+[S/'scalar.py',*data],env)
    call(PY+[S/'seven.py',A/'Factors.lean',*data],env)
    call(PY+[S/'orbits.py',R/'rr.txt'],env)
    print('INDEPENDENT SIGNED AND ORBIT CHECKS PASSED',flush=True)

def compare(log,raw):
    lines=log.splitlines()
    need(len(lines)==555 and lines[0]=='BEGIN checked data. 1223 entries, 31405 maps'
       and re.fullmatch(r'PASS EP\.Audit\.Mask\.checks milliseconds \d+',lines[1])
       and lines[2]=='ELIGIBLE 551' and lines[-1]=='BOTH SIGNED CHECKS AND CATALOGUE CHECK PASSED','incomplete data')
    rr=[list(map(int,t.split()[5:])) for t in (R/'rr.txt').read_text().splitlines()]
    exposed=[list(map(int,t.split())) for t in raw.splitlines()]
    need(len(rr)==1223 and len(exposed)==551,'mask count')
    prev=-1
    for i,line in enumerate(lines[3:-1]):
        k,j,a=line.split(' ',2)
        need(k=='KEEP' and prev<int(j)<1223,line)
        prev=int(j)
        need(json.loads(a)==rr[prev]==exposed[i] and len(exposed[i])==11,(i,j))
    print('ALL 551 ORDERED RECORDS AGREE',sha256(raw.encode()).hexdigest(),flush=True)

def formal(folder,env):
    v=call([LEAN,'--version'],env)
    need('version 4.21.0' in v,'Use Lean 4.21.0')
    k=folder/'kernel'
    k.mkdir()
    le={**env,'LEAN_NUM_THREADS':'1','LEAN_PATH':str(k)}
    order=(A/'order.txt').read_text().split()
    need(len(order)==len(set(order))==126 and order[-1]=='Index52','module order')
    bad=['sorry','admit','native_decide','ofReduceBool','implemented_by','axiom ','unsafe','partial def']
    for name in order:
        src=A/(name+'.lean')
        tmp=k/src.name
        shutil.copyfile(src,tmp)
        need(not any(tok in tmp.read_text() for tok in bad),name)
        log=call([LEAN,'-j1','-DwarningAsError=true','-o',name+'.olean',tmp.name],le,k)
        need(sha(src)==sha(tmp) and (k/(name+'.olean')).is_file(),name)
        need(not any(tok in log for tok in bad),name)
    for thm in ('verifiedFour','verifiedLower','index_correct'):
        need("'EP.Audit.Mask."+thm+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in log,thm)
    print('KERNEL VERIFIED 126 MODULES. TWO PREMISES REMAIN',flush=True)
    compiler(S/'mask.cpp',folder/'mask',env)
    masks=call([folder/'mask'],env,show=False)
    compiler(S/'inventory.cpp',folder/'inventory',env)
    native=call([folder/'inventory'],env,show=False)
    batch=call(PY+[S/'pipe.py','list','--schedule',A/'Schedule.lean'],env,show=False)
    args=[D/'cap.dat',D/'cap.book',D/'special.dat',D/'special.book',R/'rr.txt',D/'order.moves']
    print('BEGIN EXTERNAL LEAN INTERPRETER CHECK',stamp(),flush=True)
    log=call([LEAN,'-j1','-DwarningAsError=true','--run',A/'CheckData.lean',*args],le,k)
    first,inventory=log.split('BEGIN VERIFIED INDEX\n')
    compare(first,masks)
    files=[]
    for tag,data in [('lean',inventory),('native',native),('schedule',batch)]:
        path=folder/(tag+'.txt')
        with path.open('x') as out:out.write(data)
        files.append(path)
    match=call(PY+[S/'inventory.py',*files],env)
    need('MATCH 128 46101 ' in match and 'INVALID inventories rejected 11' in match,'inventory audit')
    print('KERNEL INDEX AGREES WITH THE EXTERNAL INVENTORY',flush=True)
    print('CHECKS BOOLEAN PASSED. LOCAL SEARCH STILL REQUIRED',flush=True)

def identity(base):
    return [sha(MAN),sha(base/'rr.txt'),*[sha(base/'work'/n) for n in NAMES]]
def build(base,env):
    base.mkdir()
    shutil.copyfile(R/'rr.txt',base/'rr.txt')
    w=base/'work'
    w.mkdir()
    call([CXX,'--version'],env)
    call(PY+[S/'instrument.py',S/'check.cpp',w/'propose.cpp'],env)
    compiler(w/'propose.cpp',w/'propose',env)
    compiler(w/'propose.cpp',w/'delete',env,['-DDELETE_THREE'])
    compiler(S/'integer.cpp',w/'integer',env)
    with (base/'identity').open('x') as out:print(*identity(base),sep='\n',file=out)
    call(PY+[S/'orbits.py',base/'rr.txt'],env)
def local(mode,folder,groups,env):
    base=folder/'local'
    if mode=='read':
        cwd=R
        run='read'
    else:
        if mode!='resume':build(base,env)
        need(base.resolve()==base and identity(base)==(base/'identity').read_text().split(),'changed build')
        cwd=base
        run=mode
    if mode=='pilot':
        call(PY+[S/'break.py'],env,base)
        groups=['3_0_0_2_0_7=27','3_1_0_0_0_8=20','3_1_0_0_1_7=27',
                '4_0_1_0_1_7=65','4_0_1_1_0_6=27']
    folder2=folder/('pilots' if mode=='pilot' else 'proof')
    if mode in ('read','resume'):
        need(folder2.is_dir() and folder2.resolve()==folder2,'expected archived proofs')
    else:
        need(not folder2.exists(),'use a new work name')
    def one(action):
        return call(PY+[S/'pipe.py',action,folder2,*groups,'--schedule',A/'Schedule.lean',
                     '--bin',base/'work'],env,cwd)
    out=one(run)
    if mode=='read':
        print('RECEIPT CHECK ONLY. RECOMPUTE TO VERIFY THE MATHEMATICS')
    else:
        need(identity(base)==(base/'identity').read_text().split(),'changed binary')
        again=one('pilot-read' if mode=='pilot' else 'read')
        def receipts(log):
            return [x for x in log.splitlines() if x.startswith(('VALID ','PILOT '))]
        need(receipts(out) and receipts(out)==receipts(again),'readback')
    if groups:
        need('SELECTED ONLY' in out,'partial')
        print('SELECTED CASES ONLY',*groups)
    elif mode=='read':need('ALL 128 RECEIPTS READ' in out,'incomplete receipt check')
    else:
        need('ALL 128 INVESTIGATIONS CHECKED' in out and 'ALL 128 RECEIPTS READ' in again,'incomplete sweep')
        print('FULL LOCAL INVENTORY ACCEPTED',flush=True)
def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('mode',choices=['inputs','list','quick','formal','run','resume','read','pilot','all'])
    parser.add_argument('name',nargs='?',default='test')
    parser.add_argument('groups',nargs='*')
    a=parser.parse_args()
    t=time.monotonic()
    print('BEGIN',stamp(),a.mode,sys.version,flush=True)
    need(sys.version_info>=(3,11),'Python 3.11 or newer')
    need(a.name.isascii() and a.name.replace('_','').isalnum(),'work name')
    need(not a.groups or a.mode in ('run','read','resume'),'unexpected group names')
    inputs()
    if a.mode=='inputs':return
    w=R/'work'/a.name
    need(w.resolve()==w,'work alias')
    if a.mode in ('read','resume'):need(w.is_dir(),'unknown work name')
    else:w.mkdir(parents=True,exist_ok=False)
    env={**os.environ,'TMPDIR':str(w),'CLANG_MODULE_CACHE_PATH':str(w/'modules'),
         'XDG_CACHE_HOME':str(w/'cache'),'PYTHONDONTWRITEBYTECODE':'1'}
    cases=schedule(env,a.mode=='list')
    need(set(a.groups)<={g for g,n in cases.values()} and len(set(a.groups))==len(a.groups),'groups')
    if a.mode in ('quick','all'):quick(w,env)
    if a.mode in ('formal','all'):formal(w,env)
    if a.mode in ('pilot','run','resume','read','all'):
        local(a.mode if a.mode!='all' else 'run',w,a.groups,env)
    inputs()
    print('FINISHED',a.mode,stamp(),round(time.monotonic()-t,3),flush=True)
if __name__=='__main__':main()
