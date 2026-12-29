"""Test all 16 ordered target tuples. Row i of W gives wins per vertex."""
from itertools import product, combinations
from math import comb, prod

n = [17,17,17,1,1]
I = range(5)
labels = "ABCfg"
targets = []
for m in product(range(5), range(5), range(5), range(2), range(2)):
    if 2 <= sum(m) <= 4:
        ways = prod(comb(z,y) for z,y in zip(n,m))
        targets.append((m, ways))
targets.sort(key=lambda t:sum(t[0]))

def rows(a,b,c,f,g):
    W = [[8,a,b], [17-a,8,c], [17-b,17-c,8]]
    for i in range(3):
        W[i].extend([int(i!=f), int(i!=g)])
    W.extend([[17*int(i==f) for i in range(3)]+[0,1],
              [17*int(i==g) for i in range(3)]+[0,0]])
    return W

def tight_ok(m, W, d, equality):
    t,u = [i for i in I for _ in range(m[i])]
    # Per-target indegrees from each source orbit by transposition and complement.
    def incoming(i,j):
        return n[i] - W[j][i] - (j==i)
    def interval(i):
        p,q = incoming(i,t),incoming(i,u)
        return range(max(0,p+q-n[i]), 1+min(p,q,n[i]-m[i]))
    for r in product(*(interval(i) for i in I)):
        if sum(r) != 11 or any(k and deg<25 for k,deg in zip(r,d)):
            continue
        for i in I:
            e = sum(incoming(i,j)*r[j] for j in I)
            limit = 5*r[i] + 6*(n[i]-m[i]-r[i])
            if e>limit:
                break
            if n[i]==1 and (r[i] or (equality and any(
                    r[j] and W[i][j] and d[j]==25 for j in I))):
                if e!=limit:
                    break
        else:
            return True
    return False

def run(f,g):
    deg = total = movers = noeq = 0
    passed = []
    for a,b,c in product(range(18), repeat=3):
        W = rows(a,b,c,f,g)
        d = [52-sum(row) for row in W]
        if min(d)<23:
            continue
        deg += 1
        tight = []
        for m,den in targets:
            num = sum(z*prod(comb(x,y) for x,y in zip(row,m)) for z,row in zip(n,W))
            if num < {2:11,3:5,4:1}[sum(m)] * den:
                break
            if sum(m)==2 and num<12*den:
                tight.append(m)
        else:
            total += 1
            movers += min(d[:3])>=25
            if all(tight_ok(m,W,d,False) for m in tight):
                noeq += 1
            if all(tight_ok(m,W,d,True) for m in tight):
                passed.append((a,b,c))
                assert min(d[:3])>=25
    print(*(labels[x] if x>=0 else '-' for x in (f,g)),deg,total,movers,noeq,len(passed),passed)
    return passed

print("f g d23 means means+d25moving profiles-no-eq profiles (AB,AC,BC)")
for f,g in product(range(-1,3), repeat=2):
    run(f,g)
