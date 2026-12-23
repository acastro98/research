"""Serialize the V67 integer witnesses in the order expected by ReadWitness."""
import json,sys
from pathlib import Path
from hashlib import sha256
def poly(p):
    yield len(p)
    for w,index in p:
        yield w
        yield len(index)
        yield from index
def atoms(a,out):
    yield len(a)
    for w,j,f in a:
        yield w
        yield j
        yield from out(f)
def encode(t):
    yield t['param']
    for p in (t['p1'],t['p2'],*t['p3']):yield from poly(p)
    for a in (t['a1'],t['a2'],*t['a3']):yield from atoms(a,iter)
    for a in t['a4']:yield from atoms(a,poly)
def main(folder,out):
    for name in ('cap','special'):
        cur=folder/(name+'.json')
        t=json.loads(cur.read_bytes())
        values=list(encode(t))
        if not all(type(v) is int for v in values):raise ValueError(name)
        dst=out/(name+'.dat')
        with dst.open('x') as f:f.write('\n'.join(map(str,values))+'\n')
        print(name,len(values),sha256(cur.read_bytes()).hexdigest(),sha256(dst.read_bytes()).hexdigest())
if __name__=='__main__':main(*map(Path,sys.argv[1:]))
