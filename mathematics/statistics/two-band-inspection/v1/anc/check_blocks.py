"""Independent two-block arithmetic. Uses conditional survival, no integer LP calls."""
from functools import lru_cache
from itertools import product


@lru_cache(None)
def survive(size, errors, visits):
    ans = 1.0
    for j in range(visits):
        ans *= (size - j - errors) / (size - j)
    return ans


def bad(s, t, a, b):
    return s + t >= 200 or s * a + t * b >= 800


def block(n, m, s, t, a, b, f, same, full):
    # First f from the first population, then the opposite population if clean.
    # Otherwise allocate 'same' *additional* in the first population.
    z = survive(n, s, f)
    first = z * f * s / (n - s - f + 1)
    g = full - f
    other = survive(m, t, g)
    later = other * g * t / (m - t - g + 1)
    ans = z * other * bad(s, t, a, b)
    if t and bad(s, t - 1, a, b):
        ans += z * later
    if s and bad(s - 1, t, a, b):
        ans += first * survive(n - f, s - 1, same) * survive(m, t, g - same)
    return ans


def upper():
    peak = (0.0, 0, 0)
    for k, l in product(range(203), range(53)):
        a = block(16000, 4000, k, l, 1, 16, 262, 167, 628)
        b = block(16000, 4000, k, l, 1, 16, 261, 168, 628)
        c = block(4000, 16000, l, k, 16, 1, 247, 171, 628)
        peak = max(peak, ((a * 6 + b + 7 * c) / 14, k, l))
    print('independent block-path upper', format(peak[0], '.13f'), peak[1:])
    assert peak[1:] == (197, 4) and abs(peak[0] - 0.04999668217538) < 1e-13


def lower():
    B = 627
    # Conditional on each prior pair the first observed positive in a band
    # may be placed first in that band. Its probability is K/N, and the
    # remainder must be clean. All three priors stay dangerous after a hit.
    none = []
    low = []
    high = []
    for a in range(B + 1):
        z = x = y = 0.0
        for k, l, w in ((16, 50, 0.483), (197, 4, 0.068), (198, 3, 0.449)):
            assert bad(k - 1, l, 1, 16) and bad(k, l - 1, 1, 16)
            h = B - a
            A = survive(16000, k, a)
            H = survive(4000, l, h)
            z += w * A * H
            if a:
                x += w * k / 16000 * survive(15999, k - 1, a - 1) * H
            if h:
                y += w * l / 4000 * survive(3999, l - 1, h - 1) * A
        none.append(z)
        low.append(x)
        high.append(y)
    # First fix the no-hit terminal split. Price each feasible initial pair
    # by its two separate one-hit continuations, cached on a triangular grid.
    hit = []
    for i in range(B + 1):
        curve = []
        lo = hi = 1.0
        for h in range(B - i, -1, -1):
            lo = min(lo, low[B - h])
            hi = min(hi, high[B - h])
            curve.append(i * lo + h * hi)
        hit.append(curve[::-1])
    val = 1.0
    for a in range(B + 1):
        b = B - a
        start = none[a] + a * low[a] + b * high[a]
        for i in range(a + 1):
            now = start - i * low[a]
            col = high[a]
            candidate = min((cost - j * col for j, cost in enumerate(hit[i][:b + 1])))
            val = min(val, now + candidate)
    print('independent two-block prior at 627', format(val, '.13f'))
    assert abs(val - 0.0502934695511) < 1e-12 and val > 0.05


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    upper()
    lower()
    print('PASS. Floating cross-check only.')
