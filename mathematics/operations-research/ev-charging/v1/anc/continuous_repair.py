"""Independent bounded audit of Lemma 4, covering continuous deficit vectors.

No import from the construction programs. Magnitudes in the pattern check are
scaled by f. LOW and HIGH delimit eligible capacities. Unusable positions
are absent. Extra deficit can reduce initially high capacities by at most
the remaining budget. See minimization_certificate in index.json for the argument.
"""
from collections import Counter
from itertools import combinations_with_replacement, product
from fractions import Fraction
import json


def shortfall_possible(f, target, low, high, budget, stats):
    """Test whether a lower bound for the sum of the top f can fall below target."""
    # For lambda>=target/f the f*lambda term is sufficient.
    assert target % f == 0
    beta = target // f
    threshold = sorted({0, beta, *(x for x in low+high if x < beta)})
    prev = None
    for z in threshold:
        # Two affine pieces between consecutive thresholds. Each includes
        # f*lambda-target. A negative maximum would invalidate the certificate.
        g = f*z - target + sum(max(0, x-z) for x in low)
        j = f*z - target + sum(max(0, x-z) for x in high) - budget
        stats["endpoints"] += 1
        if max(g, j) < 0:
            return z
        if prev is not None:
            y, a, b = prev
            if (a-b)*(g-j) < 0:
                stats["interior_crossings"] += 1
                # Linear interpolation with positive integer weights.
                if abs(g-j)*a + abs(a-b)*g < 0:
                    return Fraction(abs(g-j)*y+abs(a-b)*z, abs(g-j)+abs(a-b))
        prev = (z, g, j)
    return None


def audit(x, h, E, a, U, f, stats):
    # x, E, a, U initially unscaled. beta becomes E after multiplying by f.
    A, M, target = f*a, f*U, f*E
    fixed = [v*f for v in x[:h]]
    choices = []
    for v in x[h:]:
        v *= f
        group = []
        # Entry is absent if cap < A. Strict inequality is recorded separately.
        if v < A:
            group.append((None, None, v+E-A))
        # Cap at M, no deficit is needed.
        if v+E > M:
            group.append((M, M, 0))
        # Cap on its affine segment, including equality at the upper end.
        group.append((max(A, v), min(M, v+E), max(0, v+E-M)))
        choices.append(group)
    for terms in product(*choices):
        stats["patterns"] += 1
        budget = E - sum(b for _, _, b in terms)
        if budget < 0 or (budget == 0 and any(l is None for l, _, _ in terms)):
            stats["impossible_by_cost"] += 1
            continue
        low = fixed + [l for l, _, _ in terms if l is not None]
        high = fixed + [u for _, u, _ in terms if u is not None]
        found = shortfall_possible(f, target, low, high, budget, stats)
        if found is not None:
            raise AssertionError(("Investigate",x,h,E,a,U,f,terms,budget,found))
        stats["certified_patterns"] += 1


def direct_upper(n, r, E, a, U):
    # Maximal mass on r positions, enumerating counts inside and outside.
    return max(min(i*U, E-j*a)
               for i in range(r+1) for j in range(n-r+1)
               if (i+j)*a <= E <= (i+j)*U)


def run():
    stats = Counter()
    # Controls. Too little total capacity, then a shortfall only at an
    # interior crossing (z=2, with a choice between two equalized caps).
    assert shortfall_possible(1, 4, [1], [3], 0, Counter()) == 0
    assert shortfall_possible(1, 3, [0,0], [4,4], 4, Counter()) == 2
    assert shortfall_possible(1, 3, [0,0], [4,4], 2, Counter()) is None
    for a in range(1,5):
        for U in range(a, 3*a+1):
            for n in range(1,6):
                for asc in combinations_with_replacement(range(1, U+1), n):
                    if asc[0] >= a:
                        continue
                    E = sum(asc)
                    counts = [i for i in range(1,n+1) if i*a <= E <= i*U]
                    if not counts:
                        continue
                    x = asc[::-1]
                    k = min(counts)
                    f = E//a
                    mass = [sum(x[:r]) for r in range(n+1)]
                    upper = [direct_upper(n,r,E,a,U) for r in range(n+1)]
                    if any(m > u for m,u in zip(mass, upper)):
                        continue
                    h = max(i for i in range(k) if mass[i] == upper[i])
                    stats["mixed_rows"] += 1
                    stats["nonempty_prefix"] += int(h>0)
                    stats["untruncated_f_gt_n"] += int(f>n)
                    stats["fixed_rate"] += int(U==a)
                    audit(x,h,E,a,U,f,stats)
    assert stats["patterns"] == stats["certified_patterns"]+stats["impossible_by_cost"]
    assert stats["mixed_rows"] == 16408 and stats["certified_patterns"] == 114435
    assert stats["untruncated_f_gt_n"] == 9284 and stats["interior_crossings"] == 2079
    print(json.dumps(dict(stats), indent=2, sort_keys=True))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    run()
