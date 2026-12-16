"""Second check of the fifteen-letter lemma, using only standard Python.

Assign images incrementally. Enforce constraints on each newly completed
line and each newly completed inverse line. This short search starts with
the constraint 8 -> 8 instead of 4 -> 8 and does not read the C++ results.
"""
from itertools import combinations
from functools import reduce
from operator import xor

N = range(1,16)
ORDER = (1,2,3,8,9,10,11,4,5,6,7,12,13,14,15)
INPUT = (1,2,3)
OUTPUT = (3,5,6)
SEEDS = ('124865379ABCEDF', '124865379ABFEDC', '124865379ACFEDB',
         '124865379DBFEAC', '12486537EDBF9AC', '12489AB3567CDEF',
         '12489AB3657FEDC')


def require(test):
    if not test:
        raise RuntimeError('Fifteen-letter cross-check failed')


def new_arrows(p, i):
    # Every completed line containing i, once. Zero marks an unused entry.
    for j in N:
        k = i ^ j
        if j >= k or not p[j] or not p[k]:
            continue
        a, b, c = p[i], p[j], p[k]
        if a ^ b ^ c:
            yield tuple(sorted((i,j,k))), tuple(sorted((a^b,b^c,a^c)))


def arrows(p):
    q = tuple(p.index(i) for i in range(16))
    pairs = {edge for i in N for edge in new_arrows(p,i)}
    pairs |= {(a,b) for i in N for b,a in new_arrows(q,i)}
    require(len(pairs) == len(dict(pairs)) == len({b for a,b in pairs}))
    return pairs


def enumerate_maps(reference=None):
    known = arrows(reference) if reference else set()
    allowed = [(1,), (2,), (4,), (8,)] + 11*[N] if not reference else [N]*15
    p, q = [0]*16, [0]*16
    f = dict(known)
    g = {b:a for a,b in known}

    def fill(depth):
        if depth == 15:
            yield tuple(p)
            return
        i = ORDER[depth]
        for j in allowed[depth]:
            if q[j] or (reference and reference[i] == j):
                continue
            p[i], q[j] = j, i
            new = []
            edges = list(new_arrows(p,i))
            if depth==2 and edges != [(INPUT,OUTPUT)]:
                p[i] = q[j] = 0
                continue
            edges.extend((a,b) for b,a in new_arrows(q,j))
            for a,b in edges:
                if f.get(a,b)!=b or g.get(b,a)!=a:
                    break
                if a not in f:
                    f[a], g[b] = b, a
                    new.append((a,b))
            else:
                yield from fill(depth+1)
            p[i] = q[j] = 0
            for a,b in new:
                del f[a], g[b]
    return set(fill(0))


def bases(part=(0,)):
    if len(part)==16:
        yield part
    else:
        for x in N:
            if x not in part:
                yield from bases(part+tuple(x^y for y in part))


def normalized_images(p, changes):
    # For any linear input relabelling t, the four prescribed outputs
    # force the output change uniquely, or else it does not exist.
    out = set()
    for t in changes.values():
        key = (p[t[1]], p[t[2]], p[t[3]], p[t[8]])
        if key in changes:
            q = changes[key]
            out.add(tuple(q[p[x]] for x in t))
    return out


def count_families(p):
    # Directly enumerate cliques of the compatibility graph, including
    # the representative in every clique.
    rows = [p]+sorted(enumerate_maps(p))
    edges = [arrows(q) for q in rows]
    later = [set() for q in rows]
    for i,j in combinations(range(len(rows)), 2):
        pairs = edges[i] | edges[j]
        if (all(rows[i][x]!=rows[j][x] for x in N) and
                len(dict(pairs))==len(pairs)==len({b for a,b in pairs})):
            later[i].add(j)
    require(len(later[0])+1==len(rows))

    def visit(selected, possible):
        value = reduce(xor, (rows[i][x] for i in selected for x in INPUT))
        require(value!=0)
        return 1+sum(visit(selected+[i],possible&later[i]) for i in possible)
    return len(rows)-1, visit([0],later[0])


def main():
    remaining = enumerate_maps()
    require(len(remaining) == 1936)
    changes = {tuple(t[x] for x in (1,2,4,8)):
               tuple(t.index(x) for x in range(16)) for t in bases()}
    require(len(changes) == 20160)
    seeds = [tuple(int(c,16) for c in '0'+s) for s in SEEDS]
    exceptional = [tuple(x if x < size else x^1 for x in range(16)) for size in (4,2)]
    sizes = []
    for p in seeds + exceptional:
        orbit = normalized_images(p,changes)
        require(orbit.issubset(remaining))
        sizes.append(len(orbit))
        remaining -= orbit
    require(not remaining and sizes == [496,528,112,576,136,24,24,32,8])
    counts = [count_families(p) for p in seeds]
    require(counts == [(0,1),(0,1),(7,8),(2,3),(8,9),(33,50),(0,1)])
    print('Independent normalized permutation orbits:', sizes, flush=True)
    print('Direct partner and family counts:', counts, 'No zero sums.', flush=True)


if __name__ == '__main__':
    main()

