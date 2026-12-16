"""Control via bounded increments and column prefixes. No forest code is used.

A row is the tuple (A, E, a, U) and x is a dictionary of positive entries.
A probability mixture is a list of (probability, complete schedule) pairs.
Only integer and Fraction inputs. Standard library only.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import lcm
import random
import json
import independent as v


def split(j, x):
    A, E, a, U = j
    V = min(U, 2*a)
    H = sorted(t for t, z in x.items() if z >= a)
    L = sorted(t for t, z in x.items() if 0 < z < a)
    b = {t: x[t] for t in H}
    s = sum(x[t] for t in L)
    k = s//a
    if not L:
        return b, 0, {}, "legal"
    if s <= k*V:
        p = Q(s, k)
        step = "low"
    else:
        delta = s-k*V
        J = sorted((t for t in H if x[t] < V), key=lambda t: x[t])
        if sum(V-x[t] for t in J) >= delta:
            # Descending slacks give a minimal covering prefix.
            for t in J:
                L.append(t)
                del b[t]
                k += 1
                s += x[t]
                if s <= k*V:
                    break
            p = Q(s, k)
            step = "cover"
        else:
            assert V == 2*a and s < a and k == 0
            k, p = len(H), a
            L.extend(H)
            b = {t: max(a, x[t]-a) for t in H}
            rem = E-k*a-sum(b.values())
            assert rem >= 0
            for t in H:
                add = min(rem, min(x[t], U-a)-b[t])
                b[t] += add
                rem -= add
            assert not rem
            step = "base"
    z = {t: Q(x[t]-b.get(t, 0), p) for t in L}
    assert a <= p <= V and sum(z.values()) == k
    assert min(z.values()) >= 0 and max(z.values()) <= 1
    assert sum(b.values())+p*k == E
    assert all(t in A and a <= power <= U for t, power in b.items())
    assert all(t in A and a <= b.get(t, 0)+p <= U for t in z)
    assert all(b.get(t, 0)+p*z.get(t, 0) == x.get(t, 0) for t in A)
    return b, p, z, step


def peel(edges):
    """Decompose an integer-balance fractional flow. Edge bounds floor/ceil."""
    D = lcm(*(Q(w).denominator for _, _, w in edges))
    w = [int(x*D) for _, _, x in edges]
    low = [s//D for s in w]
    hi = [-(-s//D) for s in w]
    d = D
    bal = Counter()
    for (a, b, _), x in zip(edges, w):
        bal[a] += x
        bal[b] -= x
    assert all(x % D == 0 for x in bal.values())
    for _ in range(len(edges)+1):
        cand = list(w)
        # Find an undirected cycle of nonintegral arcs. Every incident
        # vertex has degree at least two by integrality of the balance.
        while True:
            adj = {}
            for e, (a, b, _) in enumerate(edges):
                if cand[e] % d:
                    adj.setdefault(a, []).append((b, e, 1))
                    adj.setdefault(b, []).append((a, e, -1))
            if not adj:
                break
            seen, walk = {}, []
            node, prev = next(iter(adj)), None
            while node not in seen:
                seen[node] = len(walk)
                node, prev, sign = next(u for u in adj[node] if u[1] != prev)
                walk.append((prev, sign))
            cycle = walk[seen[node]:]
            move = min((-sign*cand[e]) % d for e, sign in cycle)
            assert move > 0
            for e, sign in cycle:
                cand[e] += move*sign
        vertex = [x//d for x in cand]
        take = d
        for a, b, z, y in zip(low, hi, w, vertex):
            assert a <= y <= b
            if y > a:
                take = min(take, z-a*d)
            if y < b:
                take = min(take, b*d-z)
        assert take > 0
        yield Q(take, D), vertex
        w = [z-take*y for z, y in zip(w, vertex)]
        d -= take
        assert all(d*a <= z <= d*b for a, z, b in zip(low, w, hi))
        if not d:
            return
    raise AssertionError("A peeling step did not fix an edge")


def decompose(T, jobs, x):
    choices = [split(j, r) for j, r in zip(jobs, x)]
    edges, pos, P = [], [], [0]*T
    for t in range(T):
        ids = sorted((i for i, (_, _, z, _) in enumerate(choices) if t in z),
                     key=lambda i: -choices[i][1])
        if ids:
            P[t] = choices[ids[0]][1]
        prefix = 0
        for k, i in enumerate(ids):
            w = choices[i][2][t]
            node = (t, k)
            pos.append((i, t, len(edges)))
            edges.append((i, node, w))
            prefix += w
            edges.append((node, (t, k+1) if k+1 < len(ids) else -1, prefix))
    mixture = []
    for mass, vertex in peel(edges):
        out = [dict(b) for b, p, z, step in choices]
        for i, t, e in pos:
            if vertex[e]:
                out[i][t] = out[i].get(t, 0)+choices[i][1]
        mixture.append((mass, out))
    return mixture, P


def check(T, jobs, x, weights, stats):
    mixture, P = decompose(T, jobs, x)
    assert sum(prob for prob, rows in mixture) == 1
    assert all(prob > 0 for prob, rows in mixture)
    jobs = v.parse_jobs(jobs, T)
    def levels(rows, style):
        return v.check_rows(jobs, [list(r.items()) for r in rows], T, style)
    base = levels(x, "hull")
    totals = [levels(rows, "legal") for prob, rows in mixture]
    for i, (A, E, a, U) in enumerate(jobs):
        for t in A:
            assert sum(p*rows[i].get(t, 0) for p, rows in mixture) == x[i].get(t, 0)
    for t in range(T):
        assert max(y[t] for y in totals)-min(y[t] for y in totals) <= P[t]
    assert sum(weights) <= 1
    assert any(all(y[t]-base[t] <= P[t]*(1-weights[t]) for t in range(T))
               for y in totals)
    assert any(all(abs(y[t]-base[t]) <= P[t]*Q(T-1, T) for t in range(T))
               for y in totals)
    stats["instances"] += 1
    stats["schedules"] += len(mixture)
    stats["max_support"] = max(stats["max_support"], len(mixture))
    return mixture, P


def test():
    basic, combined = Counter(), Counter()
    for a in range(1, 5):
        for U in range(a, 3*a+1):
            for n in range(1, 6):
                A = set(range(n))
                for z in combinations_with_replacement(range(1, U+1), n):
                    E = sum(z)
                    j = (A, E, a, U)
                    if not any(r*a <= E <= r*U for r in range(1, n+1)):
                        continue
                    if any(sum(z[:n-r]) < v.minimum(n, E, a, U, r) for r in range(1, n)):
                        continue
                    basic[split(j, dict(enumerate(z)))[-1]] += 1
    rng = random.Random(161206)
    for case in range(600):
        T = rng.randrange(1, 11)
        jobs, x = [], []
        for i in range(rng.randrange(1, 9)):
            n = rng.randrange(1, T+1)
            A = rng.sample(range(T), n)
            a = rng.randrange(1, 10)
            U = rng.choice([a, a+1, 2*a, 4*a, 10*a])
            s = rng.randrange(1, n+1)
            row = [rng.randrange(a, U+1) for _ in range(s)]+[0]*(n-s)
            jobs.append((A, sum(row), a, U))
            mix = Counter()
            for h in (1, 3, 5):
                rng.shuffle(row)
                for t, z in zip(A, row):
                    if z:
                        mix[t] += Q(h*z, 9)
            x.append(dict(mix))
        q = [rng.randrange(12) for _ in range(T)]
        if sum(q) == 0 or case % 5 == 0:
            q = [t == case % T for t in range(T)]
        check(T, jobs, x, [Q(t, sum(q)) for t in q], combined)
    # First coordinate at its maximum. The tail has to jump by 1.9.
    jobs = [(list(range(5)), 236, 40, 160)]
    mix, P = check(5, jobs, [{0:160, 1:19, 2:19, 3:19, 4:19}], [Q(1,5)]*5, combined)
    assert P[1:] == [76]*4
    return dict(rows=basic, joint=combined, obstruction=dict(
        means=[160,19,19,19,19], B="236/5", width=P[1],
        outcomes=[[str(p), sorted(r[0].items())] for p, r in mix]))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    print(json.dumps(test(), default=str, sort_keys=True, indent=1))
