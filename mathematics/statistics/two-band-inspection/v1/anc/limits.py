"""Rational bounds for the saddle, threshold inversion and mixed attack.

Proposed root neighbourhoods are data, never oracles. Every required sign
is checked by integer or Fraction arithmetic with outward bounds.
"""
from fractions import Fraction as R
from math import factorial, isqrt

# Each row has s (decimal string), b, and two (K * 1e11, d * 1e12) pairs.
# On each side of the K bracket d is enclosed within two units of the last digit.
PROPOSALS = (
    ("4.00032638", R(3, 5), (88026654898, 1318573748458), (88026654902, 1318573748593)),
    ("4.00032640", R(3, 5), (88026654941, 1318573749904), (88026654945, 1318573750039)),
    ("4.1",        R(3, 5), (88237833050, 1325746574908), (88237833054, 1325746575045)),
    ("3.92083539", R(1),    (93277561629, 1447142912665), (93277561633, 1447142912921)),
    ("3.92083541", R(1),    (93277561652, 1447142914142), (93277561656, 1447142914399)),
)


def exp_bounds(x):
    """Terms through degree 64. Ratios after term 65 are at most x/66."""
    assert isinstance(x, R) and 0 <= x <= 12
    total = term = R(1)
    for j in range(1, 65):
        term *= x / j
        total += term
    return total, total + term * x / 65 / (1 - x / 66)


def sqrt_bounds(x):
    scale = 10**14
    r = isqrt(x.numerator * scale**2 // x.denominator)
    u, v = R(r, scale), R(r + 1, scale)
    assert 0 < u and u * u <= x < v * v
    return u, v


def sign(s, b, point):
    k = R(point[0], 10**11)
    L = 1 + b - b * k
    assert 0 < k < 1 and L > k
    dlo, dhi = (R(point[1] + t, 10**12) for t in (-2, 2))
    assert 0 < dlo < dhi < R(8, 5) < s
    assert exp_bounds(2 * k * dlo)[1] < (L + k) / (L - k) < exp_bounds(2 * k * dhi)[0]
    qlo, qhi = sqrt_bounds(L**2 - k**2)

    # QD = a sum of signed monotone terms. Bound each separately.
    def bracket(q, d_positive, d_negative):
        return (s * b * q * (2 + (s - d_negative) * q)
                - (s - d_positive) * (b * L + k) - (1 + b) / k
                + d_positive * q**2 / k)

    low, high = bracket(qlo, dlo, dhi), bracket(qhi, dhi, dlo)
    assert low <= high
    return low, high, dlo, dhi, qlo, qhi, L


def enclosure(proposal):
    s, b, left, right = proposal
    s = R(s)
    assert left[0] < right[0] and 0 < b <= 1 and R(7, 2) <= s <= 5
    a, c = sign(s, b, left), sign(s, b, right)
    assert a[0] > 0 > c[1]  # root is unique by the analytic proof
    # L and Q decrease with K, whereas d_K increases.
    lo = (2 + (s - c[3]) * c[4]) / exp_bounds(s * a[6])[1]
    hi = (2 + (s - a[2]) * a[5]) / exp_bounds(s * c[6])[0]
    assert 0 < lo <= hi < 1
    return lo, hi


def constants():
    # The endpoint and single-crossing inequalities in the proof.
    assert sum(R(128, 45)**j / factorial(j) for j in range(8)) > 17
    x = R(64, 45)
    assert R(8, 9) / sum(x**j / factorial(j) for j in (1, 3, 5, 7)) < R(23, 50)
    assert (R(8, 5)**3 + R(9, 16) * R(8, 5)) / 14 < R(2, 5)
    c = R(23, 50)
    for s in (R(7, 2), R(5)):
        assert 2 * s * c + (s - R(8, 5)) * (s * c**2 - R(11, 9)) - 1 > 0
        assert 2 * s * c + (s - R(8, 5)) * (s * c**2 - 2) - 2 + R(9, 5) * c**2 < 0
    assert exp_bounds(R(7, 2))[0] > 1 + R(7, 2) + R(49, 4)
    assert R(128, 127**2) < R(1, 100) < 2 / exp_bounds(R(5))[1] - 1 / exp_bounds(R(10))[0]
    assert 2 / exp_bounds(R(7, 2))[1] - 1 / exp_bounds(R(7))[0] > R(1, 20)
    assert 6 / exp_bounds(R(5))[0] < R(1, 20)


def stress():
    s, u, v = R(41, 10), R(121, 125), R(16, 125)
    assert u + v / 4 == 1
    k = u - v
    a, c = exp_bounds(k * s)
    g = lambda x: 1 + (u * (1 - 1 / x) + v * (x - 1)) / k
    lo = g(a) / exp_bounds(s * (u + v))[1]
    hi = g(c) / exp_bounds(s * (u + v))[0]
    assert R(75, 1000) < lo <= hi < R(76, 1000)
    assert 2 / exp_bounds(s)[0] < R(34, 1000)
    low, high = enclosure(PROPOSALS[2])
    assert R("0.0456877") < low <= high < R("0.0456878")
    print("s=4.1  pure policy: pure <0.034, mixed (0.075,0.076)")
    print("rho=1/4  saddle (0.0456877,0.0456878)")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    constants()
    p, q = R("4.74386451"), R("4.74386453")
    assert (1 + p) / exp_bounds(p)[1] > R(1, 20) > (1 + q) / exp_bounds(q)[0]
    print("fixed, all ratios: (4.74386451,4.74386453)")
    for i, rho in ((0, R(1, 4)), (3, R(0))):
        x, y = PROPOSALS[i:i + 2]
        assert x[1] == y[1] == (1 - rho) / (1 + rho)
        assert R(x[0]) < R(y[0])
        assert enclosure(x)[0] > R(1, 20) > enclosure(y)[1]
        print("adaptive ratio", rho, "bracket", x[0], y[0])
    assert R("0.1567") < 1 - R(PROPOSALS[1][0]) / p
    assert 1 - R(PROPOSALS[0][0]) / q < R("0.1568")
    stress()
    print("PASS rational bounds, conditional on the analytic proof")


if __name__ == "__main__":
    main()
