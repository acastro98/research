"""Cross-check the relaxed service calculation and deliberately wrong rules.

The draw-side 99% check uses an algebraically different dual minimisation.
The last tests call the primary routines to challenge modelling choices.
"""
from fractions import Fraction as R
from itertools import product
from math import comb, fsum
from random import Random

from finite import DUAL, SERVICE, block_minimum, fmt, row


def hyper(n, k, i):
    """Probability of zero and of exactly one error among i draws."""
    d = comb(n, i)
    return R(comb(n - k, i), d), R(k * comb(n - k, i - 1), d) if i else R(0)


def relaxed():
    n, m = 16000, 4000
    u, v, w = (R(x, 10**9) for x in DUAL)
    best = R(1)
    for i in range(622):
        j = 621 - i
        z, x = hyper(n, 201, i)
        b, y = hyper(m, 51, j)
        clean = min(w * R(n - i, n) + (1 - w) * R(m - j, m), u * z + v * b)
        singleton = min(w * R(i, n), u * x) + min((1 - w) * R(j, m), v * y)
        best = min(best, clean + singleton - (u + v) / 20)
    assert best > R(1, 100)
    mass = sum(a for _, _, _, a in SERVICE)
    assert mass == 10_000_001
    hold = max(R(sum(i * f * a for i, f, g, a in SERVICE), mass * n),
               R(sum((622 - i) * g * a for i, f, g, a in SERVICE), mass * m))
    assert hold < R(1, 100)

    # Float check only, with one row and column beyond the exact rectangle.
    low = {i: [tuple(map(float, hyper(n, k, i))) for k in range(203)]
           for i, _, _, _ in SERVICE}
    high = {i: [tuple(map(float, hyper(m, h, 622 - i))) for h in range(53)]
            for i, _, _, _ in SERVICE}

    def danger(k, h):
        return k + h > 199 or k + 16 * h > 799

    def term(i, f, g, a, k, h):
        z, x = low[i][k]
        b, y = high[i][h]
        return a * (z * b + (not f) * danger(k - 1, h) * x * b
                    + (not g) * danger(k, h - 1) * y * z)

    peak = max(fsum(term(*t, k, h) for t in SERVICE) / mass
               for k, h in product(range(203), range(53)) if danger(k, h))
    assert abs(peak - 0.049999355439) < 1e-12
    print("draw-side service: dual, hold, risk", fmt(best), fmt(hold), f"{peak:.12f}")


def negative_controls():
    p, r = row(617, 16, 49)
    assert r < R(1, 20) < p and r > 0
    print("16,49 before / after", fmt(p), fmt(r))
    wrong = row(617, 0, 51, reverse=True)[1]
    assert wrong > R(275, 1000)
    print("0,51 reversed targets", fmt(wrong))
    # A proposal rounded before certification would move mass 100 back
    # to the release-on-either branch. At the pure low attack this adds
    # its probability of exactly one hit at the 328 split times its mass.
    loss = row(622, 201, 0)[1]
    altered = loss + R(100, 10_000_001) * hyper(16_000, 201, 328)[1]
    assert loss < R(1, 20) < altered
    altered_high = row(622, 0, 51)[1] + R(100, 10_000_001) * hyper(4_000, 51, 294)[1]
    assert altered_high > altered
    print("622 altered lottery on low and high attacks", fmt(altered), fmt(altered_high))


def compare_intervals():
    # Test the interval shortcut on arbitrary nonnegative path costs.
    rng = Random(260617)
    for B in (1, 2, 4, 8, 15, 24):
        Z, X, Y = ([rng.randrange(100) for _ in range(B + 1)] for _ in range(3))
        direct = min(i * min(X[i:b+1]) + (B-b) * min(Y[i:b+1])
                     + Z[a] + (a-i) * X[a] + (b-a) * Y[a]
                     for i in range(B+1) for b in range(i, B+1) for a in range(i, b+1))
        assert block_minimum(Z, X, Y) == direct


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    relaxed()
    negative_controls()
    compare_intervals()
    print("PASS service cross-check, negative controls and interval comparisons")
