"""Turn the original per-prefix records into two fixed lists with no prefix assignments.
Write literal pairs of full original decimal strings to standard output.
"""
from pathlib import Path
import gzip,json
V=Path(__file__).resolve().parents[1]
def move(x,k,t):
    v=[int(a)%5 for a in x]
    if k==12:
        v[-1]=(v[-1]+t)%5
        v[0]=(v[0]-t)%5
    else:
        v=[(u+t)%5 for u in v]
    return ''.join('06284'[a] for a in v)
def pool():
    data=set()
    n=0
    for line in gzip.open(V/'registros/ends.jsonl.gz','rt'):
        _,_,F,pairs=json.loads(line)
        n+=len(pairs)
        for x,y in pairs:data.add((len(F)+1,*sorted((x,y))))
    assert n==43000 and len(data)==480
    assert sum(k==12 for k,x,y in data)==283
    result=set()
    for k,x,y in data:
        for t in range(5):result.add((k,*sorted((move(x,k,t),move(y,k,t)))))
    print('row,first,second')
    for item in sorted(result):print(*item,sep=',')
if __name__=='__main__':pool()

