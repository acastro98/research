"""Independent recount using only ordinary Python sets and arbitrary-precision integers."""
from collections import Counter,defaultdict
from functools import cache
from itertools import product,combinations
from math import comb,factorial,prod
from pathlib import Path
from hashlib import sha256
import sys,time

def need(v,what):
    if not v:raise ValueError(what)
def graph(line):
    row=tuple(map(int,line.split()))
    need(len(row)==16 and all(0<=x<2048 for x in row[5:]),'bad width')
    S=[frozenset(j for j in range(11) if m&(1<<j)) for m in row[5:]]
    need(all(i not in r and len(r)==5 for i,r in enumerate(S)),row)
    need(all((i in S[j])!=(j in S[i]) for i,j in combinations(range(11),2)),row)
    return S
def retain(S):
    return all(any(i in row and j in row for row in S) for i,j in combinations(range(11),2))

def canonical(S):
    best=None
    auto=leaves=0
    def visit(cells):
        nonlocal best,auto,leaves
        # Always split in place. The number of wins into each cell is invariant.
        while True:
            out=[]
            for C in cells:
                bins=defaultdict(set)
                for i in C:
                    bins[tuple(len(S[i]&D) for D in cells)].add(i)
                out.extend(bins[k] for k in sorted(bins))
            if len(out)==len(cells):break
            cells=out
        for t,C in enumerate(cells):
            if len(C)>1:
                for i in C:
                    visit(cells[:t]+[{i},C-{i}]+cells[t+1:])
                return
        order=[next(iter(C)) for C in cells]
        code=tuple(sum(1<<p for p,j in enumerate(order) if j in S[i]) for i in order)
        leaves+=1
        if best is None or code<best:best=code;auto=0
        if code==best:auto+=1
    visit([set(range(11))])
    return best,auto,leaves

# Input histogram h[r] counts players still needing r losses. Choose one
# distinguished player of maximum loss and then how many beat it per bucket.
@cache
def count(h):
    if not h:return 1
    n=sum(h)
    if sum(i*v for i,v in enumerate(h))*2!=n*(n-1) or len(h)>n:return 0
    r=len(h)-1
    b=list(h);b[r]-=1
    ans=0
    for win in product(*(range(v+1) for v in b)):
        if sum(win)!=r or win[0]!=b[0]:continue
        left=[w+(b[i+1]-win[i+1] if i<r else 0) for i,w in enumerate(win)]
        while left and not left[-1]:left.pop()
        ans+=prod(comb(v,x) for v,x in zip(b,win))*count(tuple(left))
    return ans
def main(source):
    start=time.monotonic()
    target=count((0,0,0,0,0,11))
    print("LABELLED",target,"states",count.cache_info())
    forms=set()
    allgroups=Counter()
    keptgroups=Counter()
    total=leaves=survive=0
    raw=Path(source).read_bytes()
    print("SOURCE",sha256(raw).hexdigest())
    for line in raw.decode().splitlines():
        S=graph(line)
        key,a,n=canonical(S)
        need(a>0 and factorial(11)%a==0 and key not in forms,(key,a))
        forms.add(key)
        allgroups[a]+=1
        leaves+=n
        total+=factorial(11)//a
        if retain(S):
            keptgroups[a]+=1
            survive+=factorial(11)//a
    print("CLASSES",len(forms),len(forms) and total,"individualized orderings",leaves,sorted(allgroups.items()))
    print("RETAIN",sum(keptgroups.values()),survive,sorted(keptgroups.items()))
    need(len(forms)==1223 and target==total==48251508480 and
         sum(keptgroups.values())==551 and survive==21664177920,'census failed')
    print("ORBIT CHECK PASSED",round(time.monotonic()-start,3))
if __name__=='__main__':main(sys.argv[1])
