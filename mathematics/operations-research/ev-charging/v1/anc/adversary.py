"""Independent finite adversaries, including a hostile tie order for the simple rules."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
import random
import e01 as e
import independent as v
from checks import data, pairs, audit
import reserve


def families():
    out = []
    for T in (1, 2, 3, 5, 7, 17, 100, 1000):
        for k in (1, 2, 4, 8, 20):
            if k > T:
                continue
            a = 1000003
            j = e.Job(tuple(range(T)), (k+1)*a-1, a, 2*a)
            x = [{t: j.E for t in j.A}]
            scaled = j.scale(T)
            y = e.certify([scaled], T, e.forest([scaled], T, x))[0]
            assert sum(y[0].values()) == scaled.E
            assert all(scaled.a <= z <= scaled.U for z in y[0].values())
            pk = max(y[0].values())/Q(T)
            bound = j.B*Q(T-1, T)
            assert pk >= j.B and pk-Q(j.E, T) <= bound
            if k == 1:
                assert pk == j.B
            out.append(dict(horizon=T, k=k, min_gap_over_a=str((j.B-Q(j.E, T))/a),
                            upper_over_a=str(bound/a)))
    return out


def unequal():
    # Includes exact boundary cases (b=2a) and a zero allowance at one time.
    rng = random.Random(261216)
    failures, ok = 0, 0
    for T in [2, 3, 5, 8]:
        for _ in range(120):
            a = 1
            profile = [Q(rng.randint(0, 24), 10) for t in range(T)]
            if sum(max(0, 1-r/2) for r in profile) > 1:
                p = Q(2)
                for k in range(1, 100):
                    p = 2-Q(1, 2**k)
                    weights = [max(0, 1-r/p) for r in profile]
                    if sum(weights) > 1:
                        break
                assert sum(weights) > 1
                x = [w*p/sum(weights) for w in weights]
                cap = [x[t]+profile[t] for t in range(T)]
                # Zero-probability high-reserve slots MUST be excluded from A.
                # Otherwise they might accept the entire job.
                A = tuple(t for t, w in enumerate(weights) if w)
                j = e.Job(A, p, a, 2)
                assert e.valid_hull(j, {t: x[t] for t in A})
                assert all(cap[t] < p for t in A)
                assert not v.exact_possible([(A, p, a, 2)], cap, T)
                failures += 1
            else:
                J = [e.Job(tuple(range(T)), 11, 6, 12)]*max(T-1, 1)
                x = [{t: 11 for t in range(T)} for _ in J]
                q = [max(0, 1-r/2) for r in profile]
                y, _ = audit([j.scale(T) for j in J], T, x, q)
                assert all(w <= z+6*T*profile[t]
                           for t, (z, w) in enumerate(zip(e.loads(x, T), e.loads(y, T))))
                ok += 1
    return {"rational_obstructions": failures, "successful_profiles": ok}


def gap_box():
    cases = []
    for n in (1, 2, 7, 31, 250):
        J = [e.Job((0, 1), 6, 2, 5)]*n
        P, _, _, _ = e.peak(J, 2, "box", [0, 4*n])
        H, _, _, _ = e.peak(J, 2, "hull", [0, 4*n])
        assert P == 5*n and H == 6*n
        cases.append([n, int(P), int(H)])
    return cases


def decision():
    # One congested slot is known in advance. A uniform margin cannot fit
    # the deterministic work. A profile certificate protects that slot.
    jobs = [e.Job((0,), 6, 1, 6), e.Job((0, 1, 2), 3, 2, 5)]
    L = [6, 6, 6]
    prof = reserve.real_caps(jobs, L, 4)
    assert "y" in prof
    assert e.solve_scaled(jobs, [3, 3, 3])[0] is None
    again = e.rational_plan(jobs, [Q(10, 3)]*3)
    assert "cut" in again
    doc = dict(T=3, name="Profile protects the bottleneck", jobs=data(jobs),
               site=L, caps=[str(z-r) for z, r in zip(L, prof["reserve"])],
               q=list(map(str, prof["q"])), x=pairs(prof["x"]), y=pairs(prof["y"]))
    v.check(doc)
    return doc


def run():
    return dict(small=unequal(), parameter_families=families(), box=gap_box(),
                bottleneck=decision())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    print(json.dumps(run(), sort_keys=True, indent=1))
