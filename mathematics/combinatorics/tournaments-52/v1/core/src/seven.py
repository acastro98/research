"""Direct model of EP.Flag.SevenCheck, marked roots, all ordered witnesses and integer linear combinations."""
from hashlib import sha256
from pathlib import Path
from itertools import permutations, combinations
from functools import cache,lru_cache
from math import factorial,prod,comb
import sys,time,json,re

def need(a,b):
    if not a:raise ValueError(b)

def read_weights(source):
    text=source.read_text().split('def weight : Int → Nat → Int')[1].split('def scaleRow')[0]
    table={}
    for s in text.strip().splitlines():
        if s=='  | _, _ => 0':continue
        matched=re.fullmatch(r' *\| (\d+), (\d+) => (-?\d+)',s)
        need(matched,s)
        a,b,v=map(int,matched.groups())
        need((a,b) not in table,(a,b))
        table[a,b]=v
    need(len(table)==22,'weight count')
    for r in range(1,5):
        for k in range(r,8):
            # Also check the table by ordinary integer binomial arithmetic.
            need(table[r,k]*factorial(k)*comb(7,r)*comb(7-r,k-r)==
                 factorial(7)*1260*(-1)**(7-k)*comb(52-r,k-r)*comb(51-k,7-k),(r,k))
    return table

def game(n,code):
    # Consecutive players are a directed path. All other arcs are free.
    a=[[0]*n for _ in range(n)]
    for j in range(1,n):
        a[j-1][j]=1
        for i in range(j-1):
            a[i][j]=code&1
            a[j][i]=1-a[i][j]
            code>>=1
    need(code==0,n)
    return tuple(map(tuple,a))

def path_code(a):
    # Search all directed Hamiltonian paths. Minima can be counted as automorphisms.
    n=len(a)
    best=1<<(n*(n-1)//2)
    count=0
    def extend(path,remaining,code):
        nonlocal best,count
        if code>best:return
        if not remaining:
            if code<best:best=code;count=0
            count+=1
            return
        j=len(path)
        for k,v in enumerate(remaining):
            if j and not a[path[-1]][v]:continue
            bits=sum(a[u][v]<<l for l,u in enumerate(path[:-1]))
            extend(path+(v,),remaining[:k]+remaining[k+1:],code+(bits<<((j-1)*(j-2)//2)))
    extend((),tuple(range(n)),0)
    need(count>0 and factorial(n)%count==0,a)
    return best,count

def universe():
    lib={}
    for n in range(1,8):
        seen={}
        for mask in range(1<<((n-1)*(n-2)//2)):
            g=game(n,mask)
            first,auto=path_code(g)
            need(first<=mask and (first==mask or seen[first]==auto),(n,first,mask))
            if first==mask:
                seen[first]=auto
                lib[n,mask]=g
        mass=sum(factorial(n)//v for v in seen.values())
        need(mass==1<<comb(n,2),mass)
        print('PATH CENSUS',n,len(seen),mass,flush=True)
    return lib

def data_check(c):
    need(set(c)=={'a1','a2','a3','a4','p1','p2','p3','param'},'fields')
    need(c['param'] in (4,26) and len(c['a3'])==2 and len(c['a4'])==64,'shape')
    def term(n,v):
        need(len(v)==n and all(type(j)==int for j in v),n)
    for n,grams in ((64,[c['a1']]),(16,[c['a2']]),(64,c['a3']),(0,c['a4'])):
        for gram in grams:
            for w,j,a in gram:
                need(type(w)==int and w>=0 and type(j)==int and 0<=j<5,(w,j))
                if n:term(n,a)
                else:
                    for m,k in a:
                        need(type(m)==int and len(k)<=1 and all(type(i)==int and 0<=i<15 for i in k),'quad')
    print("SQUARE INPUTS OK",flush=True)

def evaluate(c,lib,W):
    m=c['param']
    polys=[c['p1'],c['p2'],*c['p3']]
    forms=[c['a1'],c['a2'],*c['a3']]
    @cache
    def atom(key,z):
        return sum(w*prod(z[i] for i in indices) for w,indices in polys[key])
    @cache
    def sq(key,marks):
        # Integer sums, one squared form per input vector. Marks repeat.
        acc=[0]*5
        for w,i,v in forms[key]:
            acc[i]+=w*sum(v[j] for j in marks)**2
        return tuple(acc)
    @lru_cache(maxsize=4096)
    def sq4(key,z):
        t=0
        for w,i,y in c['a4'][key]:
            v=sum(b*z[inds[0]] if inds else b for b,inds in y)
            t+=w*z[10+i]*v*v
        return t
    weighted={}
    for (n,key),g in lib.items():
        L=range(n)
        def marks(k,names):
            result=[]
            for size in range(1,k+1):
                for part in combinations(names,size):
                    t=sum(all(row[i] for i in part) for row in g)
                    result.append(t-(0,25,12,5,1)[size])
            return tuple(result)
        def order(a,b,c,d):
            return g[a][b]+2*g[a][c]+4*g[a][d]+8*g[b][c]+16*g[b][d]+32*g[c][d]
        def extend(names):
            # Every outside pair contributes in its winning direction, irrespective of label order.
            bits={x:sum(g[x][v]<<i for i,v in enumerate(names)) for x in L if x not in names}
            return tuple(sorted((bits[x]<<len(names))+bits[v] for x in bits for v in bits if g[x][v]))
        scores=[0]*5
        for a in L:
            z=marks(1,(a,))
            ext=tuple(sorted(order(a,x,v,w) for x,v,w in permutations([b for b in L if b!=a],3)))
            scores[1]+=atom(0,z)+sum(sq(0,ext))
        for a,b in permutations(L,2):
            if not g[a][b]:continue
            d,e,x=z=marks(2,(a,b))
            pf=(d,e,m-d,m-e,1+x)
            scores[2]+=atom(1,z)+sum(k*t for k,t in zip(pf,sq(1,extend((a,b)))))
        for a,b,u in permutations(L,3):
            if not (g[a][b] and g[b][u]):continue
            t=2+g[a][u]
            z=marks(3,(a,b,u))
            scores[3]+=atom(t,z)+sum(sq(t,extend((a,b,u))))
        for q in permutations(L,4):
            i=order(*q)
            if c['a4'][i]:scores[4]+=sq4(i,marks(4,q))
        weighted[n,key]=factorial(n)*sum(W.get((r,n),0)*scores[r] for r in range(1,5))
    @cache
    def key_for(g):
        return path_code(g)[0]
    # Every k-subset is seen k! times by chooseOn, absorbed above.
    nums=[]
    factor=108*factorial(7)
    for (n,key),g in lib.items():
        if n!=7:continue
        s=weighted[n,key]
        for k in range(1,7):
            for U in combinations(range(7),k):
                sub=tuple(tuple(g[a][b] for b in U) for a in U)
                s+=weighted[k,key_for(sub)]
        need(s<0 and s%factor==0,(key,s))
        nums.append(s//factor)
    need(len(nums)==456,'incomplete order seven')
    digest=sha256(json.dumps(sorted(nums)).encode()).hexdigest()
    print(m,'ALL NEGATIVE',len(nums),'min',min(nums),'max',max(nums),'scale',factor,flush=True)
    print(m,'digest',digest,flush=True)
    need(digest=={4:'af28dc315ef88afa6cc8109b9f65225b13ece6bde271c5d9df405b964da83b7b',
                  26:'7fd63858a64622a978e63a38fdc40f59de82804ae25c78874ca5189e67c93915'}[m],digest)

def main(path,data):
    tic=time.monotonic()
    W=read_weights(path)
    lib=universe()
    print('ORIENTATIONS time',round(time.monotonic()-tic,3),flush=True)
    for f in data:
        raw=Path(f).read_bytes()
        print(f,sha256(raw).hexdigest(),flush=True)
        c=json.loads(raw)
        data_check(c)
        start=time.monotonic()
        evaluate(c,lib,W)
        print('SEVEN CHECK PASSED',c['param'],round(time.monotonic()-start,3),flush=True)
    print('TOTAL',round(time.monotonic()-tic,3),flush=True)
if __name__=='__main__':main(Path(sys.argv[1]),sys.argv[2:])
