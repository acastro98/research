"""Pure decision routines with artificial inputs only. Standard library."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
import random
import e01 as e
import independent as v
from checks import data, pairs



def encode(rows):
    return [[[t, str(val) if Q(val).denominator != 1 else int(val)] for t, val in sorted(r.items())]
            for r in rows]


def respond(j, load):
    order = sorted(j.A, key=lambda t: (load[t], t))[:j.f]
    low, high = 0, max(load)+j.U
    while low+1 < high:
        p = (low+high)//2
        total = sum(min(p-load[t], j.U) for t in order if p-load[t] >= j.a)
        if total < j.E:
            low = p
        else:
            high = p
    y = {t: min(high-load[t], j.U) for t in order if high-load[t] >= j.a}
    excess = sum(y.values())-j.E
    for t in reversed(y):
        cut = min(excess, y[t]-j.a)
        y[t] -= cut
        excess -= cut
    assert excess == 0
    return y


def rules(jobs, T, retain=False, passes=3):
    """Positive integer jobs. Return peaks and optionally every schedule."""
    if type(T) is not int or T < 1:
        raise ValueError("Positive horizon required")
    if any(not j.A or max(j.A) >= T or min(j.A)<0 or j.E <= 0 or
           any(type(v) is not int for v in (j.E,j.a,j.U)) for j in jobs):
        raise ValueError("Use positive integer jobs on the given horizon")
    if passes not in (3, 5):
        raise ValueError("Three passes or the five-pass sensitivity test")
    snapshots = []
    keys = [("deadline", lambda j: max(j.A)+1), ("energy", lambda j: -j.E),
            ("density", lambda j: -Q(j.E, len(j.A))),
            ("laxity", lambda j: len(j.A)-Q(j.E, j.U))]
    records, best, changes = [], sum(j.U for j in jobs)+1, []
    for label, key in keys:
        ids = sorted(range(len(jobs)), key=lambda i: key(jobs[i]))
        z, X = [0]*T, [{} for j in jobs]
        for it in range(passes):
            for i in (ids[::-1] if it % 2 else ids):
                for t, val in X[i].items():
                    z[t] -= val
                X[i] = respond(jobs[i], z)
                for t, val in X[i].items():
                    z[t] += val
            pk = max(z)
            if pk < best:
                best = pk
                plan = list(X)
                changes.append((len(records), plan))
            records.append([label, it, pk])
            if retain:
                snapshots.append(encode(X))
    # Save the first decision witness at every record low. Later candidates
    # cannot give an earlier affirmative answer for any capacity.
    return {"runs": records, "best": best, "snapshots": snapshots, "improved": [[i, encode(y)] for i, y in changes]}


def tree_test(jobs, T, state, limits):
    """One-sided sufficient test using only the selected forest.

    Balance in non-tail positions is frozen for accounting even if decreased.
    At a row, minimise power sent up to the parent time. This is a sufficient
    test for the full instance. Failure is inconclusive.
    """
    x, tails, adj, parents, order, _, _ = state
    room = list(limits)
    for row, S in zip(x, tails):
        tree_slots = set(S)
        for t, val in row.items():
            if t not in tree_slots:
                room[t] -= val
    if min(room) < 0:
        return None
    y = list(x)
    for u in reversed(order):
        if u < T:
            continue
        i = u-T
        p = parents[u]
        j = jobs[i]
        caps = dict(x[i])
        del caps[p]
        for t in tails[i]:
            if t != p:
                caps[t] = min(j.U, room[t])
        amounts = sorted((val for val in caps.values() if val >= j.a), reverse=True)
        if sum(amounts[:j.f]) < j.E:
            need = max(j.a, j.E-sum(amounts[:j.f-1]))
            if need > min(j.U, room[p]):
                return None
            caps[p] = need
        y[i] = e.select(j, caps)
        assert y[i] is not None
        room[p] -= y[i].get(p, 0)
    assert all(v <= cap for v, cap in zip(e.loads(y, T), limits))
    return y


def replacement(job, site):
    A, amount, low, high = job
    a, U, E = map(int, (low, high, amount))
    assert (low, high, amount) == (a, U, E)
    positions = sorted(A, key=lambda t: (site[t], t))
    N = min(len(A), E//a)

    def capacity(p):
        return [min(U, p-site[t]) if site[t]+a <= p else 0 for t in positions[:N]]

    lo, hi = -1, max(site[t] for t in A)+U
    while hi-lo > 1:
        z = (lo+hi)//2
        if sum(capacity(z)) >= E:
            hi = z
        else:
            lo = z
    assert sum(capacity(hi-1)) < E <= sum(capacity(hi))
    active = [(t, z) for t, z in zip(positions, capacity(hi)) if z]
    # Allocate forward, always leaving at least the minimum for later slots.
    left = E
    row = []
    for h, (t, z) in enumerate(active, 1):
        value = min(z, left-a*(len(active)-h))
        assert a <= value <= U
        row.append([t, value])
        left -= value
    assert not left
    return sorted(row)


def alternatives(jobs, T):
    def priorities(j):
        A, E, a, U = j
        return (max(A), -E, -E/len(A), len(A)-E/U)
    keys = [priorities(j) for j in jobs]
    for k in range(4):
        order = sorted(range(len(jobs)), key=lambda i: (keys[i][k], i))
        work = [[] for _ in jobs]
        site = [0]*T
        for seq in (order, order[::-1], order):
            for i in seq:
                for t, value in work[i]:
                    site[t] -= value
                work[i] = replacement(jobs[i], site)
                for t, value in work[i]:
                    site[t] += value
            assert site == v.check_rows(jobs, work, T, "legal")
            yield max(site), list(work)


def trees():
    # Independent check of the restricted, bottom-up test. Outside each mixed
    # tail, all non-tail positions are charged at their old level for site
    # accounting, but may be lowered within the row itself.
    rng = random.Random(1016)
    ctr = Counter()
    for _ in range(450):
        T = rng.randrange(2, 6)
        jobs, x = [], []
        for i in range(rng.randint(1, 3)):
            A = tuple(sorted(rng.sample(range(T), rng.randint(1, T))))
            a = rng.randint(1, 3)
            U = rng.randint(a, 2*a+1)
            k = rng.randint(1, len(A))
            j = e.Job(A, rng.randint(k*a, k*U), a, U)
            u, w = list(j.shape()), list(j.shape())
            rng.shuffle(u)
            rng.shuffle(w)
            x.append({t: u[b]+w[b] for b, t in enumerate(A) if u[b]+w[b]})
            jobs.append(j.scale(2))
        st = e.forest(jobs, T, x)
        x, tails = st[:2]
        caps = [max(0, z+rng.choice([0, 0, -1, 1, 3, 7])) for z in e.loads(x, T)]
        y = tree_test(jobs, T, st, caps)
        rows = []
        for j, r, S in zip(jobs, x, tails):
            if not S:
                rows.append([tuple(r.get(t, 0) for t in range(T))])
                continue
            H = set(r)-set(S)
            possible = []
            for vrow in product(*[(0, *range(j.a, j.U+1)) for t in S]):
                rem = j.E-sum(vrow)
                if rem < 0:
                    continue
                totals = {0}
                for t in H:
                    totals = {z+q for z in totals for q in (0, *range(j.a, r[t]+1))}
                if rem in totals:
                    trial = dict(r)
                    trial.update(zip(S, vrow))
                    possible.append(tuple(trial.get(t, 0) for t in range(T)))
            rows.append(possible)
        def dfs(i, headroom):
            return i == len(rows) or any(
                dfs(i+1, tuple(a-b for a, b in zip(headroom, row))) for row in rows[i]
                if all(a >= b for a, b in zip(headroom, row)))
        yes = dfs(0, caps)
        assert yes == (y is not None)
        ctr["passes" if yes else "fails"] += 1
        if yes:
            z = v.check_rows(v.parse_jobs(data(jobs), T), pairs(y), T, "legal")
            assert all(u <= t for u, t in zip(z, caps))
    return dict(ctr)


def synthetic():
    # Order is (available slots, demand, minimum, maximum).
    J = [e.Job((0,1,2),8,3,8), e.Job((0,1,2),3,1,1)]
    H,cut,rows,_ = e.peak(J,3)
    d = H.denominator
    work = [j.scale(d) for j in J]
    st = e.forest(work,3,rows)
    y,q = e.certify(work,3,st)
    assert H == Q(11,3)
    assert v.check_rows(v.parse_jobs(data(work),3),pairs(y),3,"legal") == e.loads(y,3)
    outcomes = {"hull":str(H), "cut":cut, "input":[[str(Q(r.get(t,0),d)) for t in range(3)] for r in rows],
                "q":list(map(str,q)), "rounded":[[str(Q(r.get(t,0),d)) for t in range(3)] for r in y],
                "peak":str(Q(max(e.loads(y,3)),d))}
    K = [e.Job((0,1,2),7,1,3), e.Job((2,),2,1,2)]
    record = rules(K,3)
    check = list(alternatives(v.parse_jobs(data(K),3),3))
    assert [r[2] for r in record["runs"]] == [p for p, r in check]
    assert len(check) == 12
    outcomes["comparison"] = [r[:3] for r in record["runs"]]
    outcomes["first"] = check[0][1]
    outcomes["tree"] = trees()
    return outcomes


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    print(json.dumps(synthetic(), sort_keys=True, indent=1))
