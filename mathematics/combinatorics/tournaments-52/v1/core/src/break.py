"""Negative control on two live roots. All damage confined to in-memory copies."""
from array import array
from subprocess import run,PIPE
from pathlib import Path
from hashlib import sha256
import sys
import time
def need(test,s):
    if not test:raise ValueError(s)
def pilot(d,key,verify='work/integer'):
    program='work/propose' if d==3 else 'work/delete'
    args=list(map(str,(*key,0,551)))
    produce=run([program]+args,stdout=PIPE,stderr=PIPE,check=True)
    words=array('i',produce.stdout)
    need(words.itemsize==4 and words[-1]==-902,'format')
    def send(data,ok,label):
        result=run([verify,str(d)]+args,input=data,stdout=PIPE,stderr=PIPE)
        if ok:
            need(result.returncode==0 and b'PILOT words ' in result.stdout, result.stderr)
            print(label,sha256(data).hexdigest(),result.stdout.decode().strip().splitlines()[-2:])
        else:
            need(result.returncode==2 and b'Rejected at word' in result.stderr,(label,result.returncode,result.stderr[:200]))
            print('REJECT',label,result.stderr.decode().strip())
    print('parameters',d,*key)
    send(produce.stdout,True,'valid')
    j=0
    ops={0:[],1:[],2:[],3:[]}
    def tree():
        nonlocal j
        while True:
            op=words[j];ops[op].append(j);j+=1
            if op in (0,3):return
            if op==1:j+=245
            if op==2:j+=2;tree();tree();return
    roots=0
    while words[j]!=-902:
        roots+=1;j+=2;tree()
    need(j==len(words)-1 and len(ops[2]) and len(ops[1]) and len(ops[0])==len(ops[2])+roots,'format')
    print(roots,'roots','close/price/split/fixed',*[len(v) for v in ops.values()])
    p=ops[1][0];k=ops[2][0]
    for i,val,label in [(0,1,'class'),(1,0,'support'),(p,0,'pretended-conflict'),(p,3,'pretended-terminal'),
                        (p+1,2**23+1,'large-weight'),(p+232,2**29+1,'large-price-L'),
                        (p+245,-2**29-1,'large-price-R'),(k,-1,'bad-token'),(k+1,0,'null-index'),
                        (k+1,4096,'overflow-index'),(k+2,65,'empty-half'),(k+2,-1,'negative-split'),
                        (ops[0][-1],2,'forged-split'),(-1,-903,'wrong-end')]:
        copy=words[:];copy[i]=val;send(copy.tobytes(),False,label)
    send(produce.stdout+b'\0',False,'trailing-byte')
    send(produce.stdout[:-4],False,'no-end')
    send(produce.stdout[:4*(k+3)],False,'no-children')
    send(produce.stdout[:4*(p+7)],False,'short-price')
    copy=words[:]
    for t in ops[1]:
        for i in range(1,246):copy[t+i]=0
    send(copy.tobytes(),False,'dummy-inequalities')
    send(produce.stdout,True,'restored')
if __name__=='__main__':
    t=time.monotonic()
    exe=sys.argv[1] if len(sys.argv)>1 else 'work/integer'
    pilot(3,(0,0,2,0,7),exe)
    pilot(4,(0,1,0,1,7),exe)
    print("BOTH POSITIVE PAIRS AND 38 REJECTIONS PASSED",round(time.monotonic()-t,3))
