"""Finite audit of E01. Independent support cuts, perturbations and witnesses."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, combinations
import json
import random
import sys
import e01 as e
import independent as v



def pairs(X):
    return [[[t, str(val)] for t, val in sorted(row.items())] for row in X]


def data(jobs):
    return [[list(j.A), str(j.E), str(j.a), str(j.U)] for j in jobs]


def audit(jobs, T, x, weights=None, trace=False):
    packed = v.parse_jobs(data(jobs), T)
    levels = v.check_rows(packed, pairs(x), T, "hull")
    state = e.forest(jobs, T, x, trace)
    y, q = e.certify(jobs, T, state, weights)
    if trace:
        for changes, step, lost, mid in state[-1]:
            assert step > 0 and lost > 0
            assert len(changes) == len(set(i for i, t, u in changes)) >= 2
            assert len(set(t for i, t, u in changes)) == len(changes)
            assert {u for i, t, u in changes} == {t for i, t, u in changes}
            assert v.check_rows(packed, pairs(mid), T, "hull") == levels
        assert sum(len(a) for a in state[1]) <= sum(len(z) for z in x)-state[5]
    assert v.check_rows(packed, pairs(state[0]), T, "hull") == levels
    actual = v.check_rows(packed, pairs(y), T, "legal")
    v.check_increase(packed, levels, actual, T, q)
    v.check_increase(packed, levels, actual, T, weights)
    return y, state


def types3():
    types = []
    for a, U in [(1, 1), (2, 2), (2, 3), (2, 4), (2, 7), (3, 4), (3, 8)]:
        for mask in range(1, 8):
            A = tuple(t for t in range(3) if mask >> t & 1)
            for E in range(a, len(A)*U+1):
                if not any(n*a <= E <= n*U for n in range(1, len(A)+1)):
                    try:
                        e.Job(A, E, a, U)
                    except ValueError:
                        continue
                    raise AssertionError("Infeasible input accepted")
                types.append(e.Job(A, E, a, U))
    return types


def three(compare=None):
    types = types3()
    masks = list(range(1, 8))
    multiplier = [6//bin(s).count("1") for s in masks]
    raw = [(j.A, j.E, j.a, j.U) for j in types]
    pat = [v.patterns(z, 3) for z in raw]
    hull = [tuple(map(min, zip(*p))) for p in pat]
    box = [tuple(max(0, j.E-j.U*sum(not (s >> t & 1) for t in j.A))
                 for s in masks) for j in types]
    report = {"types": len(types), "instances": 0, "support_pairs": 0, "backgrounds": {}}
    for bg in [(0, 0, 0), (0, 2, 5), (5, 1, 1)]:
        bgcut = [sum(bg[t] for t in range(3) if s >> t & 1) for s in masks]

        def sixth(p, q):
            return max((c+x+y)*d for c, x, y, d in zip(bgcut, p, q, multiplier))

        stats = Counter()
        biggest, ex = Q(-1), None
        for i, h in combinations_with_replacement(range(len(types)), 2):
            jobs = [types[i], types[h]]
            H = sixth(hull[i], hull[h])
            P = sixth(box[i], box[h])
            exact = min(sixth(a, b) for a in pat[i] for b in pat[h])
            stat = e.peak(jobs, 3, background=bg)
            p, cut, rows, calls = stat
            assert 6*p == H
            assert 6*e.peak(jobs, 3, "box", bg)[0] == P
            assert 6*e.peak(jobs, 3, "drops", bg)[0] == H
            denom = p.denominator
            scaled = [j.scale(denom) for j in jobs]
            y, state = audit(scaled, 3, rows)
            got = Q(max(u+denom*b for u, b in zip(e.loads(y, 3), bg)), denom)
            if compare is not None:
                compare(scaled, state, rows, y, denom, bg, got, p, Q(exact, 6))
            B = max(j.B for j in jobs)
            horizon = len(set(jobs[0].A) | set(jobs[1].A))
            assert P <= H <= exact <= 6*got and got-p <= B*Q(horizon-1, horizon)
            stats["pairs"] += 1
            stats["cut_tightenings"] += int(P < H)
            stats["strict_gaps"] += int(H < exact)
            stats["constructed_optima"] += int(exact == 6*got)
            stats["cycles"] += state[5]
            report["support_pairs"] += len(pat[i])*len(pat[h])
            ratio = Q(exact-H, 6)/B
            if ratio > biggest:
                biggest = ratio
                ex = {"jobs": data(jobs), "hull": str(p), "opt": str(Q(exact, 6))}
        report["instances"] += stats["pairs"]
        report["backgrounds"][str(bg)] = dict(stats, largest_gap_over_B=str(biggest), example=ex)
    return report


def comps(n, k):
    if n == 1:
        yield (k,)
    else:
        for j in range(k+1):
            for rest in comps(n-1, k-j):
                yield (j,)+rest


def local():
    # Sorted positive coordinates suffice by row symmetry. Every allocation of
    # a four-unit deficit across the labelled tail is enumerated.
    weights = {n: list(comps(n, 4)) for n in range(1, 6)}
    stats = Counter()
    for a in range(1, 5):
        for U in range(a, 3*a+1):
            for n in range(1, 6):
                A = tuple(range(n))
                for asc in combinations_with_replacement(range(1, U+1), n):
                    E = sum(asc)
                    possible = [r for r in range(1, n+1) if r*a <= E <= r*U]
                    if not possible:
                        stats["unachievable"] += 1
                        continue
                    j = e.Job(A, E, a, U)
                    x = dict(enumerate(asc[::-1]))
                    def min_mass(b):
                        return min(max(i*a, E-r*U) for i in range(n-b+1) for r in range(b+1)
                                   if (i+r)*a <= E <= (i+r)*U)
                    prefix = [E-min_mass(b) for b in range(n+1)]
                    assert j.shape() == tuple(r-l for l, r in zip(prefix, prefix[1:]))
                    belongs = all(sum(asc[n-b:]) <= prefix[b] for b in range(n+1))
                    assert e.valid_hull(j, x) == belongs
                    stats["rows_checked"] += 1
                    if not belongs:
                        stats["outside_hull"] += 1
                        continue
                    S = e.tail(j, x)
                    if not S:
                        stats["legal"] += 1
                        continue
                    stats["mixed_rows"] += 1
                    H = set(A)-set(S)
                    if H:
                        stats["nonempty_prefix"] += 1
                    for t, u in combinations(S, 2):
                        for donor, receiver in [(t, u), (u, t)]:
                            b = e.slack(j, x, S, donor, receiver)
                            # Check every subset directly, including ones crossing H.
                            direct = min(prefix[r]-sum(x[z] for z in R)
                                         for r in range(1, n) for R in combinations(A, r)
                                         if receiver in R and donor not in R)
                            assert b == direct > 0
                            stats["directed_slacks"] += 1
                    for cuts in weights[len(S)]:
                        # Scale all powers by 4*f so the local problem is integral.
                        scale = 4*j.f
                        caps = {t: x[t]*scale for t in A}
                        for t, q in zip(S, cuts):
                            caps[t] = min(scale*U, caps[t]+E*(4-q))
                        # Exhaustively check each support until the first success.
                        def ok(slots, need):
                            if not need:
                                return True
                            for b in range(1, len(slots)+1):
                                if b*scale*a > need:
                                    break
                                for R in combinations(slots, b):
                                    if (all(caps[t] >= scale*a for t in R)
                                            and sum(caps[t] for t in R) >= need):
                                        return True
                            return False
                        assert ok(A, E*scale)
                        y = e.select(j.scale(scale), caps)
                        assert y and sum(y.values()) == E*scale
                        assert all(scale*a <= r <= caps[t] for t, r in y.items())
                        stats["deficit_tests"] += 1
                        if H and not ok(S, sum(x[t] for t in S)*scale):
                            stats["fixed_prefix_fails"] += 1
    return dict(stats)


def random_mixtures():
    rng = random.Random(160126)
    stats = Counter()
    for ncase in range(1200):
        T = rng.randrange(2, 14)
        count = rng.randrange(1, 11)
        jobs, x = [], []
        for i in range(count):
            n = rng.randrange(1, T+1)
            A = tuple(sorted(rng.sample(range(T), n)))
            a = rng.randrange(1, 16)
            U = rng.choice([a, a+1, 2*a, 2*a+1, 7*a, 50*a+1])
            r = rng.randrange(1, n+1)
            E = rng.choice([0, r*a, r*U, rng.randint(r*a, r*U)])
            j = e.Job(A, E, a, U)
            jobs.append(j)
            parts = [list(j.shape()) for _ in range(3)]
            for p in parts:
                rng.shuffle(p)
            x.append({t: sum(w*p[z] for w, p in zip((1, 3, 7), parts))
                      for z, t in enumerate(A) if any(p[z] for p in parts)})
        scaled = [j.scale(11) for j in jobs]
        parts = [rng.randrange(10) for t in range(T)]
        if not sum(parts):
            parts[0] = 1
        weights = [Q(t, sum(parts)) for t in parts]
        y, st = audit(scaled, T, x, weights, True)
        audit(scaled, T, x, [Q(t == ncase % T) for t in range(T)])
        audit(scaled, T, x)
        stats["instances"] += 1
        stats["cycles"] += st[5]
        stats["max_cycles"] = max(stats["max_cycles"], st[5])
        stats["rows"] += len(x)
        stats["instances_with_cycles"] += bool(st[5])
        stats["positive_tail_rows"] += sum(bool(S) for S in st[1])
    return dict(stats)


def examples():
    docs = []
    def add(name, jobs, caps, x=None, q=None):
        d = dict(name=name, T=len(caps), jobs=data(jobs), caps=list(map(str, caps)))
        if x is None:
            res = e.rational_plan(jobs, caps, q)
            if "cut" in res:
                d["cut"] = res["cut"]
            else:
                d.update(x=pairs(res["x"]), y=pairs(res["y"]))
        else:
            y, state = audit(jobs, len(caps), x, q, True)
            d.update(x=pairs(x), y=pairs(y), cycles=state[5])
        if q is not None:
            d["q"] = list(map(str, q))
        v.check(d)
        docs.append(d)
    add("Projection trap", [e.Job((0, 1, 2), 5, 2, 4)]*2, [4, 4, 2],
        [{0: 2, 1: 2, 2: 1}]*2)
    add("Tight prefix must be allowed to fall", [e.Job(tuple(range(5)), 236, 40, 160)],
        [160, 19, 19, 19, 19], [{0: 160, 1: 19, 2: 19, 3: 19, 4: 19}])
    add("Ordinary flow fits, row hull rejected", [e.Job((0, 1), 6, 2, 5)]*7, [35, 7])
    add("Single-slot activation", [e.Job((0, 1, 2, 3), 1950, 1000, 3000)], [Q(975, 2)]*4)
    add("Holes, narrow band, repeated entries and zero demand",
        [e.Job((0, 2, 4, 5), 9, 3, 4), e.Job((1, 2, 5), 4, 2, 2), e.Job((), 0, 1, 1)],
        [3, 1, 3, 0, 3, 3])
    add("Rational heterogeneous rates", [e.Job((0, 2, 3), Q(17, 7), Q(4, 3), Q(10, 3)),
        e.Job((1, 3), Q(7, 5), Q(7, 5), Q(7, 5))], [Q(8, 7), 1, 1, Q(7, 5)],
        q=[Q(9, 17), Q(1, 17), Q(2, 17), Q(5, 17)])
    add("Protected time and disjoint components",
        [e.Job((0, 2), 3, 2, 5), e.Job((1, 4), 2, 2, 2)], [2, 1, 1, 0, 1],
        q=[1, 0, 0, 0, 0])
    add("No positive demand", [e.Job((), 0, 1, 1)], [0])
    # Negative controls for the checker, independent of the construction.
    import copy
    fail = 0
    for act in range(8):
        item = copy.deepcopy(docs[0])
        if act == 0:
            item["y"][0][0][1] = "1"
        elif act == 1:
            item["x"][0] = [[0, 4], [1, 1]]
        elif act == 2:
            item["y"][0].append([item["y"][0][0][0], 0])
        elif act == 3:
            item["site"] = [0]*3
        elif act == 4:
            item["caps"] = [3, 4, 2]
        elif act == 5:
            item["cut"] = [0]
        elif act == 6:
            item["q"] = [1, 1, 0]
        else:
            item["jobs"][0][0] = [1, 2]
        try:
            v.check(item)
        except ValueError:
            fail += 1
    assert fail == 8
    return docs


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    name = sys.argv[1]
    result = {"three": three, "local": local, "mixtures": random_mixtures, "examples": examples}[name]()
    print(json.dumps(result, indent=1, sort_keys=True))
