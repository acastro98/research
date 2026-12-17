"""Exact finite-lot certificates. Python 3.11+, standard library.

All four upper bounds use the same path counter. A term (a, x, y) counts
one particular terminal history with a low visits, x low hits, y high hits.
Its integer coefficient includes the multiplicity and any lottery mass.
The converse checks do not restrict the plans to these constructions.
"""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product
from math import comb, prod

A, H = 16_000, 4_000
Q, M = 200, 800
BAD_LOW, BAD_HIGH = Q + 1, M // 16 + 1
PRIORS = {
    729: ((0, 51, 479), (201, 0, 521)),
    627: ((16, 50, 483), (197, 4, 68), (198, 3, 449)),
    616: ((16, 50, 476), (196, 5, 524)),
}
# Low checks, hold on a single low hit, hold on a single high hit, mass.
SERVICE = (
    (235, 1, 0, 6_786_832),
    (328, 0, 0, 1_256_220),
    (328, 1, 1, 100),
    (419, 0, 1, 470_793),
    (418, 0, 1, 1_486_056),
)
DUAL = (145_941_536, 108_498_938, 787_165_465)  # divide by 10**9


def bad(k, h):
    return k + h >= Q or k + 16 * h >= M


def fmt(x, digits=12):
    """Formatting only. All tests are made before rounding."""
    with localcontext() as ctx:
        ctx.prec = 40
        return format(Decimal(x.numerator) / x.denominator, f".{digits}f")


def plan(B, reverse=False):
    """Count release paths. Reverse is a deliberate negative control."""
    paths = Counter()
    if B in (730, 622):
        choices = SERVICE if B == 622 else ((373, 0, 0, 1),)
        for a, low_veto, high_veto, w in choices:
            assert 0 < a < B and w > 0
            assert low_veto in (0, 1) and high_veto in (0, 1)
            paths[a, 0, 0] += w
            if not low_veto:
                paths[a, 1, 0] += a * w
            if not high_veto:
                paths[a, 0, 1] += (B - a) * w
    elif B == 628:
        # i low and j high first. Choose the stated total a if clean.
        for i, j, a, w in ((262, 0, 262, 6), (261, 0, 261, 1), (0, 247, 381, 7)):
            assert i <= a <= B - j
            paths[a, 0, 0] += w
            if i:
                assert i <= 429 <= B - j
                paths[429, 1, 0] += w * i
            if j:
                assert i <= 210 <= B - j
                paths[210, 0, 1] += w * j
            if a > i:
                paths[a, 1, 0] += w * (a - i)
            if B - j > a:
                paths[a, 0, 1] += w * (B - j - a)
    elif B == 617:
        order = [1] * 216 + [0] * 197
        order += [95 * i // 204 - 95 * (i - 1) // 204 for i in range(1, 205)]
        assert len(order) == B and sum(order) == 311 and set(order) == {0, 1}
        paths[sum(order), 0, 0] += 1
        visited_low = 0
        for position, low in enumerate(order, 1):
            visited_low += low
            target = 420 if bool(low) != reverse else 216
            a = max(visited_low, min(target, visited_low + B - position))
            paths[a, low, 1 - low] += 1
    else:
        raise ValueError(B)
    mass = sum(w for (a, x, y), w in paths.items() if x + y == 0)
    assert mass > 0 and all(w > 0 for w in paths.values())
    if B != 622:
        assert sum(paths.values()) == (B + 1) * mass
    for a, x, y in paths:
        assert x <= a and y <= B - a and x + y <= 1
        assert (BAD_LOW + 1) * a >= A + 1
        assert (BAD_HIGH + 1) * (B - a) >= H + 1
    assert bad(BAD_LOW - 1, 0) and bad(0, BAD_HIGH - 1)
    return paths, mass


def column(n, last):
    values = [1]
    for j in range(1, last + 1):
        values.append(values[-1] * (n - j + 1) // j)
    return values


def upper(B):
    paths, mass = plan(B)
    splits = {a for a, x, y in paths}
    ca = {a: column(A - a, BAD_LOW) for a in splits | {0}}
    ch = {a: column(H - B + a, BAD_HIGH) for a in splits | {B}}
    worst, base, where, cells = 0, 1, None, 0
    for k, h in product(range(BAD_LOW + 1), range(BAD_HIGH + 1)):
        if not bad(k, h):
            continue
        cells += 1
        numerator = 0
        for (a, x, y), w in paths.items():
            if k >= x and h >= y and bad(k - x, h - y):
                numerator += w * ca[a][k - x] * ch[a][h - y]
        den = mass * ca[0][k] * ch[B][h]
        assert 20 * numerator <= den, (B, k, h)
        if numerator * base > worst * den:
            worst, base, where = numerator, den, (k, h)
    assert cells == 2404
    return Fraction(worst, base), where


def row(B, k, h, reverse=False):
    """Separate release probability from residual loss for a specified lot."""
    paths, mass = plan(B, reverse)
    denominator = mass * comb(A, k) * comb(H, h)
    release = loss = 0
    for (a, x, y), w in paths.items():
        if k >= x and h >= y:
            ways = w * comb(A - a, k - x) * comb(H - B + a, h - y)
            release += ways
            if bad(k - x, h - y):
                loss += ways
    assert 0 <= loss <= release <= denominator
    return Fraction(release, denominator), Fraction(loss, denominator)


def costs(B):
    """Z, X, Y under the specified prior, with one common denominator."""
    prior = PRIORS[B]
    denominators = [comb(A, k) * comb(H, h) for k, h, w in prior]
    common = prod(denominators)
    assert sum(w for k, h, w in prior) == 1000
    Z, X, Y = ([0] * (B + 1) for _ in range(3))
    for (k, h, w), den in zip(prior, denominators):
        assert w > 0 and bad(k, h)
        c = w * (common // den)
        for a in range(B + 1):
            n, m = A - a, H - B + a
            z1, z2 = comb(n, k), comb(m, h)
            Z[a] += c * z1 * z2
            if a and k and bad(k - 1, h):
                X[a] += c * comb(n, k - 1) * z2
            if B - a and h and bad(k, h - 1):
                Y[a] += c * z1 * comb(m, h - 1)
    return Z, X, Y, 1000 * common


def adaptive_minimum(Z, X, Y):
    """Backward induction, rolling the range minima by one step per level."""
    V = Z[:]
    for t in reversed(range(len(Z) - 1)):
        V = [min(X[i + 1] + V[i + 1], Y[i] + V[i]) for i in range(t + 1)]
        X = [min(X[i], X[i + 1]) for i in range(t + 1)]
        Y = [min(Y[i], Y[i + 1]) for i in range(t + 1)]
    return V[0]


def ranges(values):
    """Table indexed by [left][right-left]."""
    table = []
    for i, left in enumerate(values):
        line = [left]
        for x in values[i + 1:]:
            line.append(min(line[-1], x))
        table.append(line)
    return table


def block_minimum(Z, X, Y):
    """Enumerate all initial allocations and cover every clean completion.

    For fixed i,b, replace each of Z,X,Y on [lo,hi] by its interval
    minimum. The remaining expression is affine in a and least at an end.
    At a singleton this lower bound equals the exact value.
    """
    B = len(Z) - 1
    mz, mx, my = map(ranges, (Z, X, Y))
    best = Z[0] + B * Y[0]  # a feasible all-high list
    covered = leaves = 0
    for i in range(B + 1):
        for b in range(i, B + 1):
            first = i * mx[i][b - i] + (B - b) * my[i][b - i]
            stack = [(i, b)]
            while stack:
                lo, hi = stack.pop()
                n = hi - lo
                x, y = mx[lo][n], my[lo][n]
                value = first + mz[lo][n] + (lo - i) * x + (b - hi) * y + n * min(x, y)
                if value >= best or n == 0:
                    best = min(best, value)
                    covered += n + 1
                    leaves += 1
                else:
                    mid = (lo + hi) // 2
                    stack.extend(((lo, mid), (mid + 1, hi)))
    assert covered == comb(B + 3, 3)
    print("two blocks: covered triples", covered, "terminal intervals", leaves)
    return best


def strict_lower(B):
    Z, X, Y, den = costs(B)
    if B == 729:
        n = min(Z[a] + a * X[a] + (B - a) * Y[a] for a in range(B + 1))
    elif B == 627:
        n = block_minimum(Z, X, Y)
    else:
        assert B == 616
        n = adaptive_minimum(Z, X, Y)
    assert 20 * n > den
    return Fraction(n, den)


def service_lower():
    """Lower bound on unnecessary holding, B=621, exact integer dual."""
    scale = 10**9
    u, v, w = DUAL
    assert u > 0 and v > 0 and 0 < w < scale
    d1, d2 = comb(A, 201), comb(H, 51)
    D = A * H * 20 * d1 * d2
    best = None
    for i in range(622):
        j = 621 - i
        z1, x1 = comb(A - i, 201), i * comb(A - i, 200)
        z2, y2 = comb(H - j, 51), j * comb(H - j, 50)
        for c, f, g in product((0, 1), repeat=3):
            p1 = (A - i) * c + i * f
            p2 = (H - j) * c + j * g
            r1 = (1 - c) * z1 + (1 - f) * x1
            r2 = (1 - c) * z2 + (1 - g) * y2
            z = (D // A) * w * p1 + (D // H) * (scale - w) * p2
            z += u * ((D // d1) * r1 - D // 20) + v * ((D // d2) * r2 - D // 20)
            best = z if best is None else min(best, z)
    assert 100 * best > D * scale
    return Fraction(best, D * scale)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    assert Q * 100 == A + H and M * 100 == A + 16 * H
    for B, attack in ((730, (0, 51)), (628, (197, 4)), (617, (16, 50)), (622, (201, 0))):
        risk, where = upper(B)
        assert where == attack and row(B, *where)[1] == risk
        print("cap", B, "worst", fmt(risk), "at", where, "plus proven tails")
        if B != 622:
            print("  prior minimum at", B - 1, fmt(strict_lower(B - 1)))
        else:
            hold = max(1 - row(B, *e)[0] for e in ((0, 0), (1, 0), (0, 1)))
            assert hold <= Fraction(1, 100)
            print("  hold at 622", fmt(hold), "dual at 621", fmt(service_lower()))
    print("low high cap P(hold) expected_reviews P(release) P(release_and_bad)")
    for k, h in ((0, 0), (10, 0), (0, 10), (16, 4), (16, 50), (200, 0), (201, 0)):
        for B in (730, 628, 617):
            p, loss = row(B, k, h)
            total = B + (A + H - B) * (1 - p)
            print(k, h, B, fmt(1 - p, 10), fmt(total, 6), fmt(p, 10), fmt(loss, 10))
    p, loss = row(730, 201, 0)
    assert 0 < p == loss
    assert row(730, 200, 0)[1] < row(730, 200, 0)[0]
    assert row(617, 0, 10)[0] < row(730, 0, 10)[0]
    print("PASS exact caps and service, correction and workload cases")


if __name__ == "__main__":
    main()
