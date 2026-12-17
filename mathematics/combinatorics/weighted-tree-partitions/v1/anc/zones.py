"""Two-cap tree partition, using skyline sweeps. No dependence on weight indexing.
A vertex other than the root names the candidate edge above it.
"""
from collections import defaultdict, Counter

def children_of(parent):
    assert parent and parent[0] == -1
    children = [[] for _ in parent]
    for v in range(1, len(parent)):
        assert 0 <= parent[v] < v
        children[parent[v]].append(v)
    return children

def masses(parent, weights):
    s = list(weights)
    for v in reversed(range(1, len(parent))):
        s[parent[v]] += s[v]
    return s

def keep_sweep(left, right):
    """Lists sorted by strictly increasing y, strictly decreasing x.
    Row order is y,x,witness. For each y take the least x on either side.
    """
    i = j = 0
    while i < len(left) or j < len(right):
        if j == len(right) or (i < len(left) and left[i][0] < right[j][0]):
            i += 1
        elif i == len(left) or left[i][0] > right[j][0]:
            j += 1
        else:
            i += 1
            j += 1
        if i and j:
            y,x,w = left[i-1]
            t,z,h = right[j-1]
            yield max(y,t), x+z, w|h

def decide(parent, weights, k, A, B, audit=None, scalar=False, accept=None):
    """Inclusive bounds. Returns witness mask including bit v for a cut above v,
    or None for infeasible. scalar=True deliberately breaks the solver for a test.
    """
    n = len(parent)
    children = children_of(parent)
    assert n == len(weights) and min(weights) >= 0
    if accept is None:
        def accept(x,s):return x <= A and s <= B
    if not 0 <= k < n or not accept(max(weights),max(weights)):
        return None
    tabs = {}
    for u in reversed(range(n)):
        tab = {0:[(0,weights[u],0)]}
        for v in children[u]:
            sub = tabs.pop(v)
            pool = defaultdict(list)
            for a,left in tab.items():
                for b,right in sub.items():
                    r = a+b
                    if r > k:
                        continue
                    pool[r].extend(keep_sweep(left,right))
                    if r < k:
                        _,z,h = right[-1]   # minimum feasible child root at this budget
                        pool[r+1].extend((max(y,z), x, w|h|(1<<v)) for y,x,w in left)
            tab = {}
            for r,rows in pool.items():
                sky = []
                for y,x,w in sorted(rows):
                    if accept(x,x+y) and (not sky or sky[-1][1] > x):
                        sky.append((y,x,w))
                if sky:
                    tab[r] = sky[-1:] if scalar else sky
                    if audit is not None:
                        for y,x,w in sky:
                            assert w.bit_count() == r and (y == 0 or y in audit['closed'])
                        audit['width'] = max(audit['width'],len(sky))
                        audit['labels'] += len(sky)
            if not tab:
                return None
        tabs[u] = tab
        if audit is not None:
            audit['closed'].update(sky[-1][1] for sky in tab.values())
    return tabs[0][k][0][2] if k in tabs[0] else None

def frontier(parent, weights, k):
    """Integer input. Return (A,B,design) sorted by increasing A."""
    assert 0 <= k < len(parent) and all(type(x) is int and x >= 0 for x in weights)
    total = sum(weights)
    def minimum(lo, hi, test):
        while lo < hi:
            mid = (hi+lo)//2
            if test(mid) is not None:
                hi = mid
            else:
                lo = mid+1
        return lo
    ans = []
    limit = total
    while decide(parent,weights,k,total,limit) is not None:
        a = minimum(max(weights),limit,lambda a:decide(parent,weights,k,a,limit))
        b = minimum(a,limit,lambda b:decide(parent,weights,k,a,b))
        w = decide(parent,weights,k,a,b)
        assert w is not None
        ans.append((a,b,w))
        limit = b-1
    return ans

def pareto(pairs):
    out = []
    for a,b in sorted(set(pairs)):
        if not out or out[-1][1] > b:
            out.append((a,b))
    return out

def cutset(mask):
    while mask:
        m = mask & -mask
        yield m.bit_length()-1
        mask ^= m

def literal(parent, weights, mask, *, observe=None):
    """Raw observation oracle, optional per-loss vertex classes for testing.

    The callback receives None for the intact design, else the child naming
    the missing edge, and a dictionary from vertex bit sets to total weights.
    No component labels or adjacent sums are used to form signatures.
    """
    keys = [0]
    for v in range(1,len(parent)):
        keys.append(keys[parent[v]] | ((1<<v)&mask))
    def score(lost):
        live = mask if lost is None else mask ^ (1 << lost)
        groups = Counter()
        members = {}
        for i,(key,w) in enumerate(zip(keys,weights)):
            sig = key & live
            groups[sig] += w
            if observe is not None:
                members[sig] = members.get(sig,0) | (1 << i)
        if observe is not None:
            observe(lost,{members[sig]:mass for sig,mass in groups.items()})
        return max(groups.values())
    nom = score(None)
    return nom, max([nom]+[score(v) for v in cutset(mask)])

def hub_bound(branches, total, k):
    """Branch counting envelope, including the no-singleton case."""
    b = sorted(branches,reverse=True) + [0]*(k+1)
    return [(total-sum(b[:k-d]), total-sum(b[:k-d])+(b[d] if 2*d < k else 0))
            for d in range(k//2+1)]

def nominal_minimum(parent,weights,cap):
    """Tree (0,cap) minimum partition by retaining the lightest residuals."""
    if max(weights)>cap:
        return None
    children=children_of(parent)
    residual=list(weights)
    cut=0
    for v in reversed(range(len(parent))):
        for u in sorted(children[v],key=residual.__getitem__):
            if residual[v]+residual[u]<=cap:
                residual[v]+=residual[u]
            else:
                cut|=1<<u
    return cut

def exact_frontier(p,w,k):
    """Strongly polynomial per output, also for rational weights. Compare to the
    unknown optimum by inquiring whether a strictly smaller feasible value exists.
    No rounding, no interval division. The translation to code uses Python masks.
    """
    assert 0<=k<len(p)
    ans=[]
    def solve(accept):
        return decide(p,w,k,None,None,accept=accept)
    def optimize(axis,other):
        memo={}
        def allows(x,y):
            if not other(x,y):return False
            t=(x,y)[axis]
            if t not in memo:
                memo[t]=solve(lambda a,b: other(a,b) and (a,b)[axis]<t) is None
            return memo[t]
        m=solve(allows)
        assert m is not None
        return literal(p,w,m)[axis],m
    while True:
        def limit(x,y):return not ans or y<ans[-1][1]
        if solve(limit) is None:break
        a,_=optimize(0,limit)
        b,m=optimize(1,lambda x,y:x<=a)
        assert literal(p,w,m)==(a,b)
        assert not ans or (a>ans[-1][0] and b<ans[-1][1])
        ans.append((a,b,m))
    return ans
