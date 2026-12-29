"""Direct set check of word 1.15 in the manuscript. No bit operations."""
from itertools import product, combinations
p = 13
G = set(range(p))
w = ((6, 5, 7, 7), (8, 6, 3, 9), (6, 10, 6, 4), (6, 4, 9, 6))
need = 156-sum(row[1]*row[2] for row in w)
assert need == 7
profiles = set()
for a,b,c,d in product(range(12),repeat=4):
    if a+b+c+d != 11: continue
    r = (a,b,c,d)
    if all(sum(x*y for x,y in zip(row,r))+r[i] <= 6*(13-(i in (1,2))) for i,row in enumerate(w)):
        profiles.add((b,c))
print("sizes",sorted(profiles))
skew = list(map(set,product(*[(i,p-i) for i in range(1,7)])))
tot = enough = no_loops = feasible = 0
for mask in combinations(range(p),3):
    if sum(mask)%p: continue
    x = set(mask)
    rev = G-{(-s)%p for s in x}
    for y,z in product(skew,repeat=2):
        tot += 1
        blocked = {}
        for j in range(p):
            S = {i for i in y if (i-j)%p in x}
            V = {i for i in rev if (i-j)%p in z}
            if (len(S),len(V)) in profiles:
                blocked[j] = {(v-s)%p for v in V for s in S}
        if len(blocked)<need: continue
        enough += 1
        free = [j for j in blocked if j not in blocked[j]]
        if enough==1:
            print("x y z",*[sorted(t) for t in (x,y,z)])
            print("initial",list(blocked),"remaining",free)
            for j in blocked:
                if j in free: continue
                print("loop",j,sorted(i for i in y if (i-j)%p in x),sorted(i for i in rev if (i-j)%p in z))
        if len(free)<need: continue
        no_loops += 1
        if any(all(not blocked[j].intersection(Q) for j in Q) for Q in combinations(free,need)):
            feasible+=1
print(tot,enough,no_loops,feasible)
assert (tot,enough,no_loops,feasible)==(90112,4716,744,0)
