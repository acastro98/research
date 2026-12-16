"""Connect the two sets of representatives to the independent terminal certificate.
Rebuild the orbit of each cyclic prefix by all units. Record content hashes of
expanded sets, sorted as tuples of element numbers, one byte per element.
"""
from pathlib import Path
from hashlib import sha256
import gzip,json,argparse
from collections import defaultdict
from math import gcd
import audit_nocap as audit
if not __debug__:raise RuntimeError('omit -O')
V=Path(__file__).resolve().parents[1]
def digest(S):
    h=sha256()
    for x in sorted(S):h.update(bytes(x))
    return h.hexdigest()
def decode(m,x):
    if m==20:return x
    # CRT transport derived by solving the two residue equations literally.
    return next(z for z in range(m*5) if z%5==x%5 and z%m==x//5)
def expand(m,records):
    N=m*5
    elt=[decode(m,v) for v in range(N)]
    inv={z:t for t,z in enumerate(elt)}
    scores=set()
    for w,rows in records:
        reps=set()
        for u in range(1,N):
            if gcd(N,u)>1:continue
            R=[]
            for row in rows:
                t=[0]*5
                for d in range(1,5):t[(u*d)%5]=inv[(u*elt[row[d]])%N]
                R.extend(t[1:])
            reps.add(tuple(R[:4]))
            scores.add(tuple(R))
        assert len(reps)==w
    assert len(scores)==sum(w for w,_ in records)
    return scores
def main():
    arg=argparse.ArgumentParser()
    arg.add_argument('--directory',type=Path,default=V/'registros/nocap')
    arg.add_argument('--input',type=Path,default=V/'registros/ends.jsonl.gz')
    arg.add_argument('--m',nargs='+',type=int,default=[17,18,19,20])
    a=arg.parse_args()
    base=defaultdict(list)
    for line in gzip.open(a.input,'rt'):
        m,w,rows,pairs=json.loads(line)
        base[m,len(rows)].append((w,rows))
    assert sum(map(len,base.values()))==556
    mapping={17:10,18:11,19:13,20:14}
    for m in a.m:
        dims,ct,rec=audit.read_parts(a.directory,mapping[m])
        for k in (11,12):
            S=expand(m,base[m,k])
            candidate=audit.expand(rec[k],dims)
            assert S==candidate and len(S)==ct[k][1]
            print('kernel',m,'level',k,'raw',len(S),'expanded set SHA256',digest(S))
    if a.m==[17,18,19,20]:
        print('PASS 16176 prefixes at 11 and 2368 at 12 agree between uncapped run and literal certificate')
    else:print('Subset only',a.m)
if __name__=='__main__':main()

