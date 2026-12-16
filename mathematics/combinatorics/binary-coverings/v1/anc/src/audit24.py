"""Independent counts and checks for the small graph and quartet lemmas.

With no argument this runs Burnside's count and the unquotiented quartet
check. With a CSV from graphs24 --ledger it also tests each graph, using
an index by unions of four cliques rather than a scan for each graph.
The 28 pair bits are in lexicographic order, the 70 four-sets in increasing
order of their 8-bit vertex masks. All indices start at zero.
"""
from collections import Counter, defaultdict
from csv import DictReader
from itertools import combinations, permutations, product
from math import factorial
from pathlib import Path
import sys


def require(ok, desc):
    if not ok:
        raise ArithmeticError(desc)


def partitions(n, least=1):
    if n==0:
        yield ()
    for k in range(least,n+1):
        for rest in partitions(n-k,k):
            yield (k,)+rest


def graph_counts(n):
    total = [0]*11
    for cycles in partitions(n):
        size = factorial(n)
        perm = []
        for k,r in Counter(cycles).items():
            size //= k**r * factorial(r)
        for k in cycles:
            a = len(perm)
            perm.extend([*range(a+1,a+k),a])
        edges = set(combinations(range(n),2))
        poly = [1]+[0]*10
        while edges:
            e = min(edges)
            length = 0
            while e in edges:
                edges.remove(e)
                length += 1
                e = tuple(sorted(perm[v] for v in e))
            for i in range(10,length-1,-1):
                poly[i] += poly[i-length]
        for i,c in enumerate(poly):
            total[i] += size*c
    require(all(t%factorial(n)==0 for t in total), 'Burnside integrality')
    return [t//factorial(n) for t in total[6:]]


def inventory():
    a,b = graph_counts(8), graph_counts(7)
    count = {22-i:x-y for i,(x,y) in enumerate(zip(a,b))}
    require(a==[56,115,221,402,663] and b==[41,65,97,131,148], (a,b))
    print('Burnside count for complements without isolated vertices:', count)
    return count


def quartets():
    # Build line images directly by incidence, without double-orbit reduction.
    letters = tuple(range(1,8))
    lines = [frozenset(x for x in letters if bin(x&d).count('1')%2==0)
             for d in letters]
    GL, extra, inv = [], defaultdict(list), {}
    for p in permutations(letters):
        inv[p] = tuple(p.index(a)+1 for a in letters)
        images = [frozenset(p[x-1] for x in line) for line in lines]
        defect = {i:j for i,u in enumerate(images) for j,v in enumerate(lines)
                  if not u&v}
        if not defect:
            GL.append(p)
            continue
        for perm in permutations(set(range(7))-set(defect.values())):
            it = iter(perm)
            key = tuple(defect[i] if i in defect else next(it) for i in range(7))
            extra[key].append(p)
    require(len(GL)==168 and len(extra)==5040 and
            Counter(map(len,extra.values()))=={1:3696,5:1176,7:168}, 'Completion keys')

    # Two opposite pairs have the same forward and inverse XOR signatures.
    def signature(a,b):
        return tuple(x^y for x,y in zip(a,b))+tuple(x^y for x,y in zip(inv[a],inv[b]))

    def candidates(a,b,others):
        for c,d in others:
            if len({a,b,c,d})!=4:
                continue
            if all(len(set(col)) in (1,4) for col in zip(a,b,c,d)):
                yield tuple(sorted([a,b,c,d]))

    linear = defaultdict(list)
    hits = set()
    for a,b in combinations(GL,2):
        bucket = linear[signature(a,b)]
        hits.update(candidates(a,b,bucket))
        bucket.append((a,b))
    hist = Counter(sum(len(set(col))==1 for col in zip(*v)) for v in hits)
    require(hist=={3:294}, hist)
    for group in extra.values():
        seen = defaultdict(list)
        for i,a in enumerate(group):
            for b in GL+group[:i]:
                sig = signature(a,b)
                for bucket in (linear.get(sig,()),seen[sig]):
                    require(not any(candidates(a,b,bucket)), 'Nonlinear quartet')
                seen[sig].append((a,b))
    print('Unordered linear quartets: 294, each with three common positions.')
    print('All 5,040 completion keys tested directly. Nonlinear quartets: 0.')


V = range(8)
PAIRS = list(combinations(V,2))
ALL = (1<<28)-1
BIT = [[0]*8 for _ in V]
for i,(a,b) in enumerate(PAIRS):
    BIT[a][b] = BIT[b][a] = 1<<i
CLIQUE = [sum(BIT[i][j] for i,j in combinations(v,2)) for v in
          sorted(combinations(V,4), key=lambda q:sum(1<<j for j in q))]
CUTS = {ALL ^ (CLIQUE[i]|CLIQUE[69-i]) for i in range(35)}


def count(s):
    return bin(s).count('1')


def canonical(g, degrees):
    # Refine cells by neighbour degrees. This ordering differs from the C++ one.
    cells = defaultdict(list)
    for i in V:
        cells[degrees[i],tuple(sorted(degrees[j] for j in V if BIT[i][j]&g))].append(i)
    choices = [permutations(cells[k]) for k in sorted(cells)]
    def code(rows):
        p = sum(rows,())
        return tuple(bool(BIT[p[i]][p[j]]&g) for i,j in PAIRS)
    return min(map(code,product(*choices)))


def check_graphs(filename, reference):
    with Path(filename).open(encoding='ascii',newline='') as f:
        rows = [dict((k,int(v)) for k,v in row.items()) for row in DictReader(f)]
    require(Counter(row['h'] for row in rows)==reference, 'Ledger inventory')
    buckets = defaultdict(list)
    for q in combinations(range(70),4):
        a,b,c,d = (CLIQUE[j] for j in q)
        union = a|b|c|d
        if count(union)>=18:
            buckets[union].append(q)
    require(max(map(count,buckets))==22 and
            max(count(a|b|c) for a,b,c in combinations(CLIQUE,3))==17, 'Clique maxima')
    seen, short = set(), Counter()
    for row in rows:
        h,g = row['h'],row['edges']
        d = [sum(1 for j in V if BIT[i][j]&g) for i in V]
        require(0<=g<=ALL and count(g)==h and max(d)<=6, 'Graph domain')
        key = canonical(g,d)
        require(key not in seen, 'Isomorphic graphs in ledger')
        seen.add(key)
        free = [1<<i for i in range(28) if not g>>i&1]
        cut = int(any(not mask&~g for mask in CUTS))
        ind = int(any(not g&mask for mask in CLIQUE))
        mu = max(14+(h+2)//3, 14+(3+sum((2*x+2)//3 for x in d))//4, 22*cut)
        require((mu,cut,ind)==(row['mu_bound'],row['cut'],row['independent']), 'Local facts')
        covers = [q for i in range(23-h) for extras in combinations(free,i)
                  for q in buckets.get(g|sum(extras),())]
        sample = tuple(row['Q'+str(i)] for i in (4,3,2,1))
        require((sample in covers) if covers else sample==(-1,)*4, 'Sample cover')
        L = len({v for q in covers for v in q})
        common = g if covers else 0
        for q in covers:
            repeated = 0
            for i,j in combinations(q,2):
                repeated |= CLIQUE[i]&CLIQUE[j]
            common &= repeated
        require((len(covers),L,common)==(row['covers'],row['L'],row['repeated']),
                'Wrong cover count, eligibility or common repeated edges')
        if covers:
            short[h] += 1
            require(h<21 or common, 'No forced repeated edge')
            bounds = {18:[(20,16,0),(21,40,0)], 19:[(21,20,0),(21,24,1)],
                      20:[(21,8,0),(22,20,0),(22,24,1)], 21:[(22,8,0)], 22:[(22,8,0)]}
            require(any(a<=mu and L<=b and e<=ind for a,b,e in bounds[h]), 'Table fails')
    require(short=={18:442,19:140,20:27,21:4,22:1}, short)
    # The five sets must be distinct since four cover at most 22 edges.
    matching = sum(BIT[v][v+1] for v in range(0,8,2))
    hits = set()
    for union,quads in buckets.items():
        missing = ALL ^ (union|matching)
        for j,c in enumerate(CLIQUE):
            if missing & ~c:
                continue
            for q in quads:
                if j<q[0]:
                    hits.add((j,)+q)
    require(len(hits)==52, 'Five-set count')
    for q in hits:
        freq = Counter(count(CLIQUE[i]&matching) for i in q)
        require(freq[1]<=4*freq[2], 'Matched pairs')
    print('Verified 975 distinct graph classes, 614 short classes and 52 matching covers.')


if __name__=='__main__':
    expected = inventory()
    if len(sys.argv)==1:
        quartets()
    elif len(sys.argv)==2:
        check_graphs(sys.argv[1],expected)
    else:
        raise SystemExit('Usage: python3 src/audit24.py [graphs.csv]')
