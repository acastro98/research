"""E01 v02. Exact flow, cycle cancellation and forest rounding.

Python 3.9+. All rates/energies are rational; a job lists available slots.
Internally the flow and cancellations operate on a common integer grid.
This code is an offline mathematical construction, with no control interface.
"""
from collections import deque
from dataclasses import dataclass
from fractions import Fraction as Q
from math import lcm


def ceildiv(x, y):
    return -(-x // y)


@dataclass(frozen=True)
class Job:
    A: tuple
    E: int  # rational_plan also accepts Fraction values before scaling
    a: int
    U: int

    def __post_init__(self):
        if len(set(self.A)) != len(self.A) or any(t < 0 or type(t) != int for t in self.A):
            raise ValueError("Invalid slots")
        # Canonical chronological order for all traversals and tie breaks.
        object.__setattr__(self, "A", tuple(sorted(self.A)))
        if not (0 < self.a <= self.U and self.E >= 0):
            raise ValueError("Invalid rates or energy")
        if self.k > min(len(self.A), self.f):
            raise ValueError("Individually infeasible job")

    @property
    def k(self):
        return ceildiv(self.E, self.U)

    @property
    def f(self):
        return self.E // self.a

    @property
    def B(self):
        return Q(self.E, self.f) if self.f else Q(0)

    def scale(self, d):
        values = [self.E*d, self.a*d, self.U*d]
        assert all(int(x) == x for x in values)
        return Job(self.A, *map(int, values))

    def F(self, j):
        return min(j*self.U, self.E - max(0, self.k-j)*self.a)

    def shape(self):
        return tuple(self.F(j+1)-self.F(j) for j in range(len(self.A)))

    def layers(self, kind="hull"):
        if not self.E:
            return []
        if kind == "box":
            return [(self.E, self.U)]
        if kind == "drops":
            w = self.shape() + (0,)
            return [(j*(u-v), u-v) for j, (u, v) in enumerate(zip(w, w[1:]), 1) if u > v]
        if kind != "hull":
            raise ValueError(kind)
        base = self.k*self.a
        return [(base, self.a)] + ([(self.E-base, self.U-self.a)] if self.E > base else [])


def loads(rows, T):
    z = [0]*T
    for r in rows:
        for t, x in r.items():
            z[t] += x
    return z


def valid_hull(j, x):
    return (set(x) <= set(j.A) and sum(x.values()) == j.E
            and all(0 <= v <= j.U for v in x.values())
            and sum(min(v, j.a) for v in x.values()) >= j.k*j.a)


class Network:
    """Dinic using integer capacities. A returned arc indexes its reverse at +1."""
    def __init__(self, n):
        self.adj = [[] for _ in range(n)]
        self.dest = []
        self.free = []

    def arc(self, v, w, cap):
        assert type(cap) is int and cap >= 0
        e = len(self.dest)
        self.adj[v].append(e)
        self.adj[w].append(e+1)
        self.dest.extend((w, v))
        self.free.extend((cap, 0))
        return e

    def solve(self, s, t):
        adj, end, cap = self.adj, self.dest, self.free
        total = 0
        while True:
            level = [-1]*len(adj)
            level[s] = 0
            todo = deque([s])
            while todo:
                u = todo.popleft()
                for e in adj[u]:
                    v = end[e]
                    if cap[e] and level[v] == -1:
                        level[v] = level[u]+1
                        todo.append(v)
            if level[t] < 0:
                return total, {v for v, d in enumerate(level) if d >= 0}
            pos = [0]*len(adj)
            # Iterative blocking flow. No Python recursion limit on long horizons.
            while True:
                u, path = s, []
                while u != t:
                    while pos[u] < len(adj[u]):
                        e = adj[u][pos[u]]
                        v = end[e]
                        if cap[e] and level[v] == level[u]+1:
                            path.append(e)
                            u = v
                            break
                        pos[u] += 1
                    else:
                        level[u] = -1
                        if not path:
                            break
                        u = end[path.pop() ^ 1]
                        pos[u] += 1
                if u != t:
                    break
                delta = min(cap[e] for e in path)
                for e in path:
                    cap[e] -= delta
                    cap[e ^ 1] += delta
                total += delta


def transport(items, limits, nrows):
    """items are (row, slots, required mass, per-slot maximum)."""
    T = len(limits)
    s = T+len(items)
    net = Network(s+2)
    refs = []
    demand = 0
    for t, cap in enumerate(limits):
        net.arc(t, s+1, cap)
    for v, (i, slots, mass, per) in enumerate(items, T):
        demand += mass
        net.arc(s, v, mass)
        for t in slots:
            if not 0 <= t < T:
                raise ValueError("Availability outside horizon")
            refs.append((i, t, net.arc(v, t, per)))
    got, reachable = net.solve(s, s+1)
    if got < demand:
        return None, sorted(t for t in reachable if t < T)
    rows = [{} for _ in range(nrows)]
    for i, t, e in refs:
        a = net.free[e+1]
        if a:
            rows[i][t] = rows[i].get(t, 0)+a
    return rows, []


def forced(jobs, S, kind="hull"):
    S = set(S)
    ans = 0
    for j in jobs:
        free = sum(t not in S for t in j.A)
        ans += max(0, j.E-free*j.U) if kind == "box" else j.E-j.F(free)
    return ans


def solve_scaled(jobs, limits, d=1, kind="hull"):
    items = [(i, j.A, d*r, d*c) for i, j in enumerate(jobs) for r, c in j.layers(kind)]
    return transport(items, limits, len(jobs))


def peak(jobs, T, kind="hull", background=None):
    """Exact minimum rational peak. Jobs and background on an integer grid.

    Returns peak, tight slot set, rows multiplied by peak.denominator and
    number of calls. An overloaded minimum cut strictly improves the ratio.
    """
    base = [0]*T if background is None else list(background)
    assert T >= 1 and len(base) == T and min(base) >= 0
    S = [base.index(max(base))]
    v = Q(max(base))
    calls = 0
    while True:
        d = v.denominator
        rows, Qset = solve_scaled(jobs, [v.numerator-z*d for z in base], d, kind)
        calls += 1
        if rows is not None:
            return v, S, rows, calls
        assert Qset
        w = Q(forced(jobs, Qset, kind)+sum(base[t] for t in Qset), len(Qset))
        assert w > v
        v, S = w, Qset


def support_schedule(jobs, supports, caps):
    """Exact check and recovery for a fixed active set. Integer input."""
    left = list(caps)
    parts = []
    for i, (j, S) in enumerate(zip(jobs, supports)):
        if len(set(S)) != len(S) or not set(S) <= set(j.A):
            return None
        if not j.a*len(S) <= j.E <= j.U*len(S):
            return None
        for t in S:
            left[t] -= j.a
        if j.E > j.a*len(S):
            parts.append((i, S, j.E-j.a*len(S), j.U-j.a))
    if min(left) < 0 or len(supports) != len(jobs):
        return None
    rows, _ = transport(parts, left, len(jobs))
    if rows is not None:
        for j, S, y in zip(jobs, supports, rows):
            for t in S:
                y[t] = j.a+y.get(t, 0)
    return rows


def tail(j, row):
    """Last positive part after the last tight prefix shorter than k."""
    if all(v >= j.a for v in row.values()):
        return ()
    order = sorted(row, key=lambda t: (-row[t], t))
    h, mass = 0, 0
    assert len(order) > j.k
    for b in range(1, j.k):
        mass += row[order[b-1]]
        if mass == j.F(b):
            h = b
    assert all(row[t] >= j.a for t in order[:h])
    return tuple(order[h:])


def incidence(tails, T):
    adj = [[] for _ in range(T+len(tails))]
    for i, S in enumerate(tails, T):
        for t in sorted(S):
            adj[t].append(i)
            adj[i].append(t)
    return adj


def scan(adj, T):
    """Return a simple alternating cycle, or a time-rooted spanning forest."""
    seen, order = {}, []
    for root in range(T):
        if not adj[root] or root in seen:
            continue
        seen[root] = None
        queue = deque([root])
        while queue:
            u = queue.popleft()
            order.append(u)
            for v in adj[u]:
                if seen[u] == v:
                    continue
                if v not in seen:
                    seen[v] = u
                    queue.append(v)
                    continue
                # Paths from two ends of a non-tree edge up to their common ancestor.
                a, b = [u], [v]
                while seen[a[-1]] is not None:
                    a.append(seen[a[-1]])
                while seen[b[-1]] is not None:
                    b.append(seen[b[-1]])
                while a[-1] == b[-1]:
                    lca = a.pop()
                    b.pop()
                    if not a or not b:
                        break
                cycle = a+[lca]+b[::-1]
                assert len(cycle) >= 4 and len(cycle) % 2 == 0
                return cycle, None, None
    return [], seen, order


def slack(j, x, S, donor, receiver):
    h = len(x)-len(S)
    rest = sorted((x[t] for t in S if t not in (donor, receiver)), reverse=True)
    before = j.F(h)
    used = x[receiver]
    bound = j.F(h+1)-before-used
    for b, value in enumerate(rest, 2):
        used += value
        bound = min(bound, j.F(h+b)-before-used)
    assert 0 < bound <= x[donor]
    return bound


def forest(jobs, T, rows, audit=False):
    """Only edges of the mixed tails, no projection of flow vertices."""
    x = [{t: v for t, v in r.items() if v} for r in rows]
    if len(jobs) != len(x) or not all(valid_hull(j, r) for j, r in zip(jobs, x)):
        raise ValueError("Invalid average")
    if any(t >= T for j in jobs for t in j.A):
        raise ValueError("Invalid horizon")
    tails = [tail(j, r) for j, r in zip(jobs, x)]
    count, log = 0, []
    while True:
        adj = incidence(tails, T)
        cycle, parents, order = scan(adj, T)
        if not cycle:
            return x, tails, adj, parents, order, count, log
        changes = [(u-T, cycle[h-1], cycle[(h+1) % len(cycle)])
                   for h, u in enumerate(cycle) if u >= T]
        delta = min(slack(jobs[i], x[i], tails[i], t, v) for i, t, v in changes)
        old = sum(len(tails[i]) for i, _, _ in changes)
        for i, t, v in changes:
            x[i][t] -= delta
            if not x[i][t]:
                del x[i][t]
            x[i][v] += delta
            assert valid_hull(jobs[i], x[i])
            tails[i] = tail(jobs[i], x[i])
        new = sum(len(tails[i]) for i, _, _ in changes)
        assert new < old
        count += 1
        if audit:
            log.append((changes, delta, old-new, [dict(sorted(r.items())) for r in x]))


def select(j, cap):
    """Find a legal row under local caps, or certify failure by the largest f."""
    usable = [t for t, c in cap.items() if c >= j.a]
    chosen = sorted(usable, key=lambda t: (-cap[t], t))[:j.f]
    if sum(cap[t] for t in chosen) < j.E:
        return None
    y = {t: j.a for t in chosen}
    left = j.E-j.a*len(chosen)
    for t in chosen:
        inc = min(left, cap[t]-j.a)
        y[t] += inc
        left -= inc
    assert left == 0
    return y


def heights(jobs, T):
    p = [Q(0)]*T
    for j in jobs:
        for t in j.A:
            p[t] = max(p[t], j.B)
    return p


def certify(jobs, T, state, weights=None):
    """Allocate rational deficit shares to each tree. Default is uniform per tree."""
    x, tails, adj, parent, order, count, log = state
    if weights is not None and (len(weights) != T or min(weights) < 0 or max(weights) > 1
                                or any(type(q) not in (int, Q) for q in weights)):
        raise ValueError("Invalid deficit shares")
    below = {u: ((Q(weights[u]) if weights is not None else 1) if u < T else 0)
             for u in order}
    for u in reversed(order):
        if parent[u] is not None:
            below[parent[u]] += below[u]
    root_mass = {}
    ans = list(x)
    for u in order:
        p = parent[u]
        root_mass[u] = root_mass[p] if p is not None else below[u]
        if weights is not None and root_mass[u] > 1:
            raise ValueError("Total deficit exceeds one unit in a tree")
        if u < T:
            continue
        i = u-T
        j = jobs[i]
        factor = j.B / (root_mass[u] if weights is None else 1)
        caps = dict(x[i])
        for t in tails[i]:
            additional = (factor*below[u] if t == p else j.B-factor*below[t])
            caps[t] = min(j.U, x[i][t]+additional)
        y = select(j, caps)
        assert y is not None
        ans[i] = y
    used = [Q(0)]*T if weights is None else list(map(Q, weights))
    for t in range(T):
        if t in parent:
            used[t] = Q(weights[t]) if weights is not None else Q(1, root_mass[t])
    return ans, used


def rational_plan(jobs, caps, weights=None, audit=False):
    """Input integers or Fractions. Output legal rows or a strict flow cut."""
    T = len(caps)
    values = list(caps) + [v for j in jobs for v in (j.E, j.a, j.U)]
    if not T or min(caps) < 0 or any(not isinstance(v, (int, Q)) for v in values):
        raise ValueError("Use explicit slots, nonnegative capacities and exact values")
    d = lcm(*(Q(v).denominator for v in values))
    scaled = [j.scale(d) for j in jobs]
    rows, S = solve_scaled(scaled, [int(d*v) for v in caps])
    if rows is None:
        return {"cut": S, "mass": Q(forced(scaled, S), d)}
    state = forest(scaled, T, rows, audit)
    plan, q = certify(scaled, T, state, weights)
    def back(x):
        return [{t: Q(v, d) for t, v in row.items()} for row in x]
    return {"x": back(rows), "y": back(plan), "q": q, "cycles": state[5]}
