"""Minimum weight for the five-group model with a diagonal subsystem.

Uses the definitions and eight-word faces of optimal40.py. All checks use
integer counts or exact finite sets. No Python packages are needed.
"""
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from itertools import combinations, combinations_with_replacement, permutations, product
from operator import or_
from pathlib import Path
import os
import subprocess
import tempfile

from optimal40 import GL, N, TRANS, Masks, check, generate_faces, permute, transform

HERE = Path(__file__).resolve().parent
M3, M4 = Masks(3), Masks(4)
P4 = list(permutations(range(4)))
G3 = list(product(permutations(range(3)), GL))
TAIL = [M3.cover(['0'*j + str(a) + '0'*(2-j)]) for j in range(3) for a in N]
PAIRS = sorted({a | b for a, b in combinations(TAIL, 2)})
TRIPLES = sorted({a | b | c for a, b, c in combinations(TAIL, 3)})


def mask(w):
    return M4.cover((w,))


def minimal(f):
    partial = [0]
    for w in f:
        partial.append(partial[-1] | mask(w))
    check(partial[-1] == M4.full, 'Incomplete four-group cover')
    right = 0
    for i in reversed(range(len(f))):
        if (partial[i] | right) == M4.full:
            return False
        right |= mask(f[i])
    return True


def drop(w, j):
    return w[:j]+w[j+1:]


def residual(f, j):
    return M3.full ^ M3.cover(drop(w, j) for w in f)


def orbits(candidates):
    # Sort the columns by full count, then act within each equal-count part.
    groups = defaultdict(set)
    for f in candidates:
        sizes = tuple(sum(w[i] == '0' for w in f) for i in range(4))
        order = tuple(sorted(range(4), key=sizes.__getitem__))
        key = tuple(sorted(sizes))
        groups[key].add(tuple(sorted(permute(f, order))))
    result = []
    for key, bag in groups.items():
        orders = [p for p in P4 if tuple(key[i] for i in p) == key]
        for f in sorted(bag):
            if f not in bag:
                continue
            result.append(f)
            for p in orders:
                arranged = permute(f, p)
                bag.difference_update(transform(arranged, g) for g in GL)
    return sorted(result)


def indices(number):
    while number:
        bit = number & -number
        yield bit.bit_length()-1
        number ^= bit


def augmentor():
    # A row may be strong (one zero) or weak (all halves).
    words = [''.join(v) for v in product('01234567', repeat=4) if v.count('0') <= 1]
    masks = [mask(w) for w in words]
    weak = [int('0' not in w) for w in words]
    universe = (1 << len(words))-1
    allowed = [sum(1 << j for j, v in enumerate(masks) if (v >> t) & 1)
               for t in range(M4.full.bit_length())]
    size = [bin(z).count('1') for z in allowed]

    def extra(need, count, weak_count):
        # The removed rows are indispensable. Each must cover an obligation.
        if not need:
            if count == 0:
                yield ()
            return
        if not count:
            return
        obligations = sorted(indices(need), key=size.__getitem__)
        if count == 1:
            possible = universe
            for t in obligations:
                possible &= allowed[t]
                if not possible:
                    return
            for i in indices(possible):
                if weak[i] == weak_count:
                    yield (words[i],)
            return
        check(count == 2, 'Too many additions')
        # Choose the first selected word at a specified uncovered target.
        available = universe
        for i in indices(allowed[obligations[0]]):
            available ^= 1 << i
            if weak[i] > weak_count or weak[i]+1 < weak_count:
                continue
            options = available
            contributed = False
            for t in obligations:
                if not (masks[i] >> t) & 1:
                    contributed = True
                    options &= allowed[t]
                    if not options:
                        break
            if contributed:
                for j in indices(options):
                    if weak[i]+weak[j] == weak_count:
                        yield words[i], words[j]
    return extra


def mixed_lists(strong):
    # A nonempty weak part can be reached by reversing the relaxation
    # of one weak word followed by removal of redundant rows.
    extra = augmentor()
    families = {}
    for q in range(8, 11):
        families[q, 0] = strong[q]
        for s in range(1, q-3):
            candidates = set()
            for p in range(8, q+1):
                for added_weak in range(q-p+1):
                    smaller = families.get((p, s-1-added_weak), ())
                    for f in smaller:
                        for w in f:
                            if '0' not in w:
                                continue
                            others = tuple(v for v in f if v != w)
                            missing = M4.full ^ M4.cover(others)
                            for a in N:
                                new = w.replace('0', str(a))
                                need = missing & ~mask(new)
                                for add in extra(need, q-p, added_weak):
                                    g = others + (new,) + add
                                    if minimal(g):
                                        candidates.add(tuple(sorted(g)))
            families[q, s] = orbits(candidates)
        numbers = [len(families[q,s]) for s in range(q-3)]
        print('Irreducible orbits by weak count, size', q, numbers, flush=True)
        check(numbers == {8:[28,22,10,3,2], 9:[1,0,0,0,0,0],
                          10:[9389,9626,3493,535,31,0,0]}[q], 'Mixed lists')
    return families


def projection_reps(faces):
    # Same first-occurrence ordering as optimal40.write_problem.
    by_mask = set()
    for f in faces:
        v = tuple(w[:3] for w in f)
        key = M3.full ^ M3.cover(v)
        if key in by_mask:
            continue
        yield v
        for p, g in G3:
            by_mask.add(M3.full ^ M3.cover(transform(permute(v, p), g)))


class Partners:
    """One integer bit per possible partner. One lookup per target."""

    def __init__(self, missing):
        count = (len(missing)+7)//8
        bad = [bytearray(count) for _ in range(1008)]
        for j, v in enumerate(missing):
            mark = 1 << (j % 8)
            pos = j // 8
            for t in indices(v):
                bad[t][pos] |= mark
        self.order = sorted(range(1008), key=lambda t: -bin(int.from_bytes(bad[t], 'little')).count('1'))
        self.allowed = [(1 << len(missing))-1 ^ int.from_bytes(bad[t], 'little')
                        for t in self.order]
        self.cache = {}

    def move(self, v):
        return sum(1 << j for j, t in enumerate(self.order) if (v >> t) & 1)

    def exists(self, v):
        possible = -1
        while v:
            bit = v & -v
            possible &= self.allowed[bit.bit_length()-1]
            if not possible:
                return False
            v ^= bit
        return True

    def cheap(self, v, choices):
        if v not in self.cache:
            moved = self.move(v)
            self.cache[v] = any(self.exists(moved & ~a) for a in choices)
        return self.cache[v]


def verify_large(ten, eight, special):
    # Forbid a price of zero or one in all cases. With two tails,
    # check how many of the four projections could have this price.
    all_masks = {residual(f, 3) for f in eight}
    check(len(all_masks) == 32802, 'Partner catalog')
    any_eight = Partners(sorted(all_masks))
    one = [any_eight.move(a) for a in TAIL]
    two = [any_eight.move(a) for a in PAIRS]
    narrowed = Partners(sorted({M3.full ^ M3.cover(transform(permute(special, p), g))
                                for p, g in G3}))
    short = [narrowed.move(a) for a in PAIRS]
    hist = Counter()
    seen = {}
    unique = tuple("0124 1034 1110 2306 2307 3210 4560 5470 6740 7650".split())
    for f in ten:
        v = [residual(f,j) for j in range(4)]
        for a in v:
            if a not in seen:
                x = any_eight.move(a)
                check(not any(any_eight.exists(x & ~z) for z in one), 'One tail suffices')
                seen[a] = any(any_eight.exists(x & ~z) for z in two)
        cheap = sum(seen[a] for a in v)
        hist[cheap] += 1
        check(not any(narrowed.cheap(a, short) for a in v if seen[a]),
              'Special partner at price two')
        if cheap >= 3:
            check(f==unique and [seen[a] for a in v]==[True,True,True,False],
                  'Incorrect exceptional face')
    counts = [hist[i] for i in range(5)]
    print('Size 10 vs size 8. Orbits with 0 through 4 prices of two:', counts, flush=True)
    check(counts == [9118,259,11,1,0], 'Large-face cost distribution')
    last = tuple(w[:3] for w in unique)
    miss = M3.full ^ M3.cover(last)
    check(all(miss & ~M3.cover(transform(permute(last,p),g)) for p,g in G3),
          'Two exceptional faces have complementary projections')
    print('No price two against class 46. No zero between exceptional last projections.')


def mask_families(rows):
    # Normalize the multiset of common projected weak rows first. Retain
    # every image of the missing-target mask at that normalized multiset.
    @lru_cache(None)
    def maps(z):
        return tuple(permute((z,), p)[0].translate(TRANS[g]) for p, g in G3)

    @lru_cache(None)
    def masks(z):
        return tuple(M3.cover((w,)) for w in maps(z))

    @lru_cache(None)
    def normalize(weak):
        images = [tuple(sorted(maps(w)[i] for w in weak)) for i in range(len(G3))]
        key = min(images)
        return key, [i for i, t in enumerate(images) if t == key]

    full, sample = defaultdict(set), defaultdict(set)
    for f in rows:
        for j in range(4):
            weak = tuple(sorted(drop(w,j) for w in f if '0' not in w))
            key, loc = normalize(weak)
            columns = [masks(drop(w,j)) for w in f]
            for i in loc:
                v = M3.full ^ reduce(or_, (a[i] for a in columns))
                full[key].add(v)
            sample[key].add(v)
    return {k:(sorted(v), sorted(sample[k])) for k,v in full.items()}


@lru_cache(None)
def tail_options(num):
    # Bit j of a target is set when selection j of num tails covers it.
    contains = [0]*21
    for j, choice in enumerate(combinations(range(21), num)):
        for t in choice:
            contains[t] |= 1 << j
    return [reduce(or_, (contains[i] for i,m in enumerate(TAIL) if m>>t & 1))
            for t in range(1008)]


def reject_small(xs, ys, num):
    test = tail_options(num)
    for x in xs:
        for y in ys:
            possible = -1
            for t in indices(x & y):
                possible &= test[t]
                if not possible:
                    break
            check(not possible, 'Reduced pair has a cheap completion')


def reject_pair(xs, ys, choices):
    # Whether one partner plus the indicated tail choices can suffice.
    options = Partners(xs)
    plans = [options.move(z) for z in choices]
    for v in ys:
        check(not options.cheap(v,plans), 'Mixed pair has a cheap completion')


def mixed_bounds(families, reps):
    special = {}
    for r in (33,39,46):
        for p,g in G3:
            special[M3.full ^ M3.cover(transform(permute(reps[r],p),g))] = r
    for s in range(1,5):
        small = mask_families(families[8,s])
        big = mask_families(families[10,s])
        common = set(small) & set(big)
        print('Weak rows',s,'projection keys (8, 10, shared):',
              len(small), len(big), len(common), flush=True)
        for key,(xs,ys) in small.items():
            reject_small(xs,ys,4 if s==1 else 5)
            if s>=3:
                check(all(x in special for x in xs),'Special-mask inclusion')
        for key in common:
            reject_pair(small[key][0], big[key][1], PAIRS if s==1 else TRIPLES)
        check(s<3 or not common, 'Shared projections at high multiplicity')
        for key,(xs,ys) in big.items():
            reject_pair(xs,ys,[0] if s==1 else TAIL)


def numerical_closure():
    # Costs in pairs of blocks. Index a face by q-8 with q = length
    # after including the s extra five-group words.
    expected = (45, 48, 54, 54)
    for s in range(1,5):
        target = 37+4*s
        # If any index exceeds this range, its cost alone suffices.
        possible = [0]+list(range(2,(target-1)//4+1))
        def price(a,b):
            if a==0 and b==0:
                return 5 if s==1 else 6
            if a==0 and b==2:
                return 3 if s==1 else 4
            if a==b==2:
                return 1 if s==1 else 2
            if a==0 and b==3:
                return 2 if s>=3 else 1
            if a==0 and b==4 and s>=3:
                return 1
            return 0
        scores=[]
        for d in combinations_with_replacement(possible,5):
            if 4*sum(d)>=target:
                continue
            if s>=3 and 0 in d and 2 in d:
                continue
            scores.append(4*sum(d)+sum(price(i,j) for i,j in combinations(d,2)))
        print('Extra five-group words',s,'smallest score tested',min(scores),'required',target)
        check(min(scores)>target, 'Strict numerical closure')
        check(min(scores)==expected[s-1], 'Unexpected minimum score')
    # Equality after reversing one cost-preserving removal. Four faces
    # depend on the extra word. The fifth uses only the seven diagonals.
    choices = [0]+list(range(2,10))
    scores=[]
    def active(x,y):
        if not x:
            return {0:5,2:3,3:1}.get(y,0)
        return int(x==y==2)
    for d in combinations_with_replacement(choices,4):
        for fifth in choices:
            extra=4*(sum(d)+fifth)
            if extra>37:
                continue
            cross=0 if fifth else 3*d.count(0)
            scores.append(extra+cross+sum(active(x,y) for x,y in combinations(d,2)))
    check((len(scores),min(scores))==(75,38),'Cost-preserving removal')
    print('Four active faces: 75 cases, minimum score 38, target 37.')
    # No extra five-group words, at least two longer faces. Give
    # each pair of ordinary faces only the universal lower bound three.
    exact=[]
    for d in combinations_with_replacement([0]+list(range(2,10)),5):
        if 4*sum(d)>37 or d[3]==0:
            continue
        def fee(x,y):
            if x:
                return 0
            return 3 if not y else max(0,4-y)
        score=4*sum(d)+sum(fee(x,y) for x,y in combinations(d,2))
        check(score>=37,'Two or more longer faces')
        if score==37:
            exact.append(d)
    check(exact==[(0,0,0,2,2)],'Equality with more than one longer face')


def replacement(nine):
    # A size-nine representative is replaced by eight words and
    # at most three tails. The test only needs to cover new misses.
    w = tuple('0123 1032 2304 2306 3210 4560 5470 6740 7650'.split())
    v = tuple('0123 1032 2301 3210 4560 5470 6740 7650'.split())
    check(nine==[w] and M4.cover(v)==M4.full, 'Nine-word representative')
    prices=[]
    for j in range(4):
        lost = residual(v,j) & ~residual(w,j)
        check(any((lost & ~x)==0 for x in TAIL), 'Replacement projection')
        prices.append(int(bool(lost)))
    print('Price of size-nine replacement on the four projections:', prices)
    check(sum(prices)<=3, 'Replacement loss')


def verify(eight, output, sections):
    check(len(eight)==53760,'Eight-word list')
    strong = {8:orbits(eight), 9:[], 10:[]}
    for line in output.splitlines():
        f=tuple(line.split())
        check(len(f) in (9,10) and minimal(f),'Face transfer')
        strong[len(f)].append(f)
    replacement(strong[9])
    reps = list(projection_reps(eight))
    check(len(reps)==47 and reps[46]==tuple('012 021 103 230 456 547 674 765'.split()),
          'Index of special projection')
    data = ''.join(' '.join(t)+'\n' for t in reps)
    subprocess.run([str(sections)], input=data, text=True, check=True)
    families = mixed_lists(strong)
    mixed_bounds(families,reps)
    numerical_closure()
    verify_large(strong[10],eight,reps[46])
    print('Weighted face checks passed.',flush=True)


def run(eight):
    with tempfile.TemporaryDirectory() as work:
        for name in ('faces','sections40'):
            compiler = os.environ.get('CXX','c++')
            subprocess.run([compiler,'-O3','-std=c++17',str(HERE/(name+'.cpp')),
                            '-o',str(Path(work)/name)], check=True)
        family = subprocess.check_output([str(Path(work)/'faces')], text=True)
        verify(eight,family,Path(work)/'sections40')


if __name__=='__main__':
    run(generate_faces())
