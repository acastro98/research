"""A common-scale reserve profile selected by an exact auxiliary flow."""
from fractions import Fraction as Q
from math import lcm
import random
import json
import e01 as e
import independent as v
from checks import data, pairs


def flow(jobs, L, b):
    """Integer jobs, site profile L and positive scale b. No physical overrun."""
    T = len(L)
    bad = {t for t, val in enumerate(L) if val < b}
    pool = b-sum(b-L[t] for t in bad)
    if pool < 0:
        return None, sorted(bad)
    layers = [(i, j.A, r, c) for i, j in enumerate(jobs) for r, c in j.layers()]
    s = T+1+len(layers)
    net = e.Network(s+2)
    total = sum(j.E for j in jobs)
    net.arc(T, s+1, pool)
    for t, lim in enumerate(L):
        net.arc(t, s+1, max(lim-b, 0))
        net.arc(t, T, total+1)
    records = []
    for u, (i, slots, mass, per) in enumerate(layers, T+1):
        net.arc(s, u, mass)
        for t in slots:
            records.append((i, t, net.arc(u, t, per)))
    got, R = net.solve(s, s+1)
    if got < total:
        cut = bad | {t for t in R if t < T}
        assert cut and e.forced(jobs, cut)+b*(len(cut)-1) > sum(L[t] for t in cut)
        return None, sorted(cut)
    x = [{} for j in jobs]
    for i, t, edge in records:
        amount = net.free[edge+1]
        if amount:
            x[i][t] = x[i].get(t, 0)+amount
    return x, []


def real_caps(jobs, L, b, make=True):
    """Return a certified schedule, or failure of this test alone."""
    b, L = Q(b), list(map(Q, L))
    assert b > 0 and min(L) >= 0 and all(j.B <= b for j in jobs)
    d = lcm(b.denominator, *(v.denominator for v in L),
            *(Q(z).denominator for j in jobs for z in (j.E, j.a, j.U)))
    grid = [j.scale(d) for j in jobs]
    x, cut = flow(grid, [int(d*t) for t in L], int(d*b))
    if x is None:
        return {"failed_test_cut": cut}
    T = len(L)
    means = [Q(t, d) for t in e.loads(x, T)]
    q = [max(Q(0), (m+b-z)/b) for m, z in zip(means, L)]
    res = [b*(1-t) for t in q]
    assert sum(q) <= 1 and all(0 <= r <= z-m for r, z, m in zip(res, L, means))
    def back(x):
        return [{t: Q(v, d) for t, v in r.items()} for r in x]
    certificate = {"x": back(x), "q": q, "reserve": res}
    if make:
        y, _ = e.certify(grid, T, e.forest(grid, T, x), q)
        assert all(Q(v, d) <= z for v, z in zip(e.loads(y, T), L))
        certificate["y"] = back(y)
    return certificate


def flat(jobs, T, b, bg=None):
    """Smallest flat site limit accepted by the common-scale profile test."""
    bg = [0]*T if bg is None else bg
    p = max(bg)
    tight = [bg.index(p)]
    calls = 0
    while True:
        cert = real_caps(jobs, [p-t for t in bg], b, False)
        calls += 1
        if "x" in cert:
            return Q(p), tight, cert, calls
        tight = cert["failed_test_cut"]
        new = Q(e.forced(jobs, tight)+b*(len(tight)-1)+sum(bg[t] for t in tight), len(tight))
        assert new > p
        p = new


def finite():
    rng = random.Random(779818)
    n = 0
    rejected = accepted = recovered = 0
    for _ in range(600):
        T = rng.randint(1, 7)
        jobs = []
        for i in range(rng.randint(1, 7)):
            A = tuple(sorted(rng.sample(range(T), rng.randint(1, T))))
            a = rng.randint(1, 7)
            U = rng.randint(a, 5*a)
            k = rng.randint(1, len(A))
            jobs.append(e.Job(A, rng.randint(k*a, k*U), a, U))
        packed = v.parse_jobs(data(jobs), T)
        bg = [Q(rng.randint(0, 10), 3) for t in range(T)]
        for b in sorted({max(j.B for j in jobs), 2*max(j.a for j in jobs)}):
            val, S, cert, _ = flat(jobs, T, b, bg)
            demands = []
            for m in range(1, 1 << T):
                R = {t for t in range(T) if m >> t & 1}
                req = v.demand_inside(packed, R)
                demands.append((req+(len(R)-1)*b+sum(bg[t] for t in R))/len(R))
            assert max(demands) == val
            n += len(demands)
            for margin in (-Q(1, 100), 0, Q(1, 9)):
                L = [val+margin-z for z in bg]
                if min(L) < 0:
                    continue
                witness = real_caps(jobs, L, b)
                ok = "x" in witness
                assert ok == (margin >= 0)
                if ok:
                    accepted += 1
                    x = v.check_rows(packed, pairs(witness["x"]), T, "hull")
                    y = v.check_rows(packed, pairs(witness["y"]), T, "legal")
                    v.check_increase(packed, x, y, T, witness["q"])
                    assert all(left <= cap for left, cap in zip(y, L))
                    if margin == 0:
                        P = max((v.demand_inside(packed, R)+sum(bg[t] for t in R))/len(R)
                                for R in ({t for t in range(T) if m >> t & 1}
                                          for m in range(1, 1 << T)))
                        recovered += P+Q(T-1, T)*b > val
                else:
                    rejected += 1
    return dict(instances=600, subsets=n, accepted=accepted, failed_test=rejected,
                strict_improvements=recovered)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    print(json.dumps(finite(), sort_keys=True))
