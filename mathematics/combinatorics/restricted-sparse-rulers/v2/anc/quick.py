"""Short checks on the complete data, with no numerical proof of the separators."""
import sys, hashlib, subprocess, json
from pathlib import Path
from collections import Counter
from fractions import Fraction
from math import factorial
D=Path(__file__).resolve().parent

def require(p,*args):
    if not p: raise ArithmeticError(args)

def main():
    files=json.loads((D/'manifest.json').read_text(encoding='ascii'))
    require(isinstance(files,dict) and len(files)==20)
    present={f.relative_to(D).as_posix() for f in D.rglob('*') if f.is_file() and f.suffix in ('.py','.json')}
    require(set(files)|{'manifest.json'}==present,'inventory')
    for name in sorted(present-{'manifest.json'}):
        require(hashlib.sha256((D/name).read_bytes()).hexdigest()==files[name],'digest',name)
    require(files['data.json']=='6b306a958003e399eb33fd11f933c1a1d476145b262b5e15ff76d4dd41f87257')
    sys.path.insert(0,str(D))
    import verify as v
    raw=(D/'data.json').read_bytes()
    rows=v.decode(raw)
    require(len(raw)==1828892 and v.encode(rows)==raw and len(rows)==182)
    print('PASS ancillary SHA-256 manifest, 182 canonical records',flush=True)
    v.evaluate('integer',rows,True)
    require(v.tile(rows)==1008016000000000000)
    import rules
    classes=Counter()
    windows=Counter()
    shifted=words=0
    floors=[]
    for i,(_,lo,hi,modes,k,tree) in enumerate(rows):
        n=len(modes)
        windows[n]+=1
        words+=1<<(n-1)
        for params in modes:
            _,_,_,h,_=rules.calc(params)
            require(h.e==0 and h.y==0 and h.x>=0,'quadratic centre')
            shifted+=int(h.x>0)
        pending=['1']
        leaves=set()
        while pending:
            p=pending.pop()
            if p in tree:leaves.add(p)
            else:
                require(len(p)<n,'sign gap',i,p)
                pending.extend([p+'0',p+'1'])
        require(leaves==tree.keys() and sum(1<<(n-len(p)) for p in leaves)==1<<(n-1))
        for p,(cs,y,features,m) in tree.items():
            classes[tuple(idx for idx,coeff in features)]+=1
            floors.append((m,i,p))
    require((min(windows),max(windows),sum(windows.values()),sum(n*f for n,f in windows.items()))==(9,27,182,3737))
    require(shifted==3241 and words==3285660672 and min(floors)==(1531,53,'1'*14+'0'))
    require(classes=={():4536,(0,):68,(0,6,14):80} and sum(classes.values())*2520==11803680)
    record=rows[125]
    require(record[1:3]==[[562750000,123500000],[578437500,139187500]] and len(record[3])==21)
    leaf=record[5]['1'*21]
    require(leaf[3]==40132 and [(i,len(co)) for i,co in leaf[2]]==[(0,10),(6,10),(14,10)])
    print('PASS area, sign trees, scalar motion arithmetic and counts',classes,words,shifted,min(floors),flush=True)
    R=Fraction(1949,800)
    t=Fraction(4478,1000)
    s=sum((-1)**k*t**(2*k+1)/factorial(2*k+1) for k in range(13))
    delta=R-2+2*s/t
    require(Fraction('.0018344')<delta-2*t**26/factorial(27)<delta<Fraction('.0018345'))
    require(Fraction('1.56084912787879')**2<R<Fraction('1.56084912787880')**2)
    require(Fraction('2.436776637802093')-R==Fraction('.000526637802093'))
    print('PASS rational estimates on delta, square root and interval width',flush=True)
    for name,options in [('challenge',['--full']),('reuse',[]),('supported',[])]:
        subprocess.run([sys.executable,'-IBS',str(D/(name+'.py')),*options],check=True)
    print('PASS short checks only. Run python3.11 -IBS anc/verify.py for the full lower certificate.')
if __name__=='__main__':main()
