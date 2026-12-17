"""Second implementation. No calls to the main certificate code.

Use sequential conditional survival products (floating point) to replay the
two-band upper witnesses and a posterior-state DP for the prior. Separately
enumerate all binary-action trees and labels exactly on a 3+3 test.
"""
from itertools import product, permutations
from fractions import Fraction


def bad(i, j):
    return i + j >= 200 or i + 16 * j >= 800


def misses(n, k, end):
    a = [1.0]
    while len(a) <= end:
        a.append(a[-1] * max(0.0, 1 - k / (n - len(a) + 1)))
    return a


def replay():
    # Probability of the prefix to the first discovery, then no further hits.
    # Survival ratio in the suffix uses one smaller K in the hit band.
    PA = [misses(16000, k, 730) for k in range(203)]
    PH = [misses(4000, l, 730) for l in range(53)]
    adaptive = fixed = incoming = wrong_schedule = (0.0, 0, 0)
    def single(k, l, a, b):
        x, y = (PA[k][a], PH[l][b])
        return x * y * (1 + a * k / (16001 - k - a) * bad(k - 1, l) + b * l / (4001 - l - b) * bad(k, l - 1))
    # Derive low/high path from the ordered positions of the 95 low draws.
    low = set(range(1, 217)) | {413 + (204 * i + 94) // 95 for i in range(1, 96)}
    def review(k, l, broken=False):
        a = h = 0
        residual = initial = 0.0
        for j in range(1, 618):
            survival = PA[k][a] * PH[l][h]
            if j in low:
                p = survival * k / (16000 - a)
                a += 1
                endA = min(617 - h, max(a, 420 if not broken else 216))
                conditional = 0.0 if k == 0 else PA[k - 1][endA] / PA[k - 1][a] * (PH[l][617 - endA] / PH[l][h])
                unsafe = bad(k - 1, l)
            else:
                p = survival * l / (4000 - h)
                h += 1
                endH = min(617 - a, max(h, 401 if not broken else 197))
                conditional = 0.0 if l == 0 else PH[l - 1][endH] / PH[l - 1][h] * (PA[k][617 - endH] / PA[k][a])
                unsafe = bad(k, l - 1)
            if p > 0:
                residual += p * conditional * unsafe
                initial += p * conditional
        return (residual + PA[k][a] * PH[l][h], initial + PA[k][a] * PH[l][h])
    for k, l in product(range(203), range(53)):
        if not bad(k, l):
            continue
        r, e = review(k, l)
        adaptive = max(adaptive, (r, k, l))
        incoming = max(incoming, (e, k, l))
        fixed = max(fixed, (single(k, l, 373, 357), k, l))
        if (k, l) in ((0, 51), (201, 0), (196, 5), (16, 50)):
            wrong_schedule = max(wrong_schedule, (review(k, l, True)[0], k, l))
    for name,val,target in [('fixed',fixed,.049965557108241296),
                            ('adaptive',adaptive,.049963794043722613)]:
        assert abs(val[0] - target) < 2e-13
        print(name, format(val[0], '.13f'), val[1:])
    assert wrong_schedule[0] > 0.05 and incoming[0] > adaptive[0] + 1e-05
    print('reversed targets, selected attacks', format(wrong_schedule[0], '.8f'), wrong_schedule[1:])
    print('pre-correction endpoint on extended grid', format(incoming[0], '.8f'), incoming[1:])


def bayes(n, m, B, priors, predicate, exact=False, adaptive=True, r=1):
    """Posterior recursion. State carries posterior implicitly via likelihoods."""
    unit = Fraction(1) if exact else 1.0
    def series(N, K, x):
        if x == 0:
            s = [unit]
        else:
            s = [unit * 0, unit * K / N]
        for j in range(x, B):
            s.append(s[-1] * max(0, N - j - K + x) / (N - j))
        return s
    tables = [(w,k,l,[series(n,k,i) for i in (0,1)],
                      [series(m,l,i) for i in (0,1)]) for k,l,w in priors]
    # At (a,b,i,j) the possible hits are i in low and j in high.
    # U is the conditional best expected terminal loss at that posterior.
    val = {}
    types = [(0, 0), (0, 1), (1, 0)] if r else [(0, 0)]
    initial = []
    for t in range(B, -1, -1):
        nextval = {}
        for i, j in types:
            for a in range(i, t - j + 1):
                b = t - a
                weight = hitA = hitH = loss = unit * 0
                for w, k, l, pa, ph in tables:
                    f = w * pa[i][a] * ph[j][b]
                    weight += f
                    if t < B:
                        hitA += f * (k - i) / (n - a)
                        hitH += f * (l - j) / (m - b)
                    elif predicate(k-i,l-j):
                        loss += f
                if weight == 0:
                    continue
                if t == B:
                    nextval[a, i, j] = loss / weight
                    if not adaptive:
                        if not initial:
                            initial = [unit * 0 for _ in range(B + 1)]
                        initial[a] += loss * (a if i else b if j else 1)
                else:
                    p = hitA / weight
                    q = hitH / weight
                    vx = (1 - p) * val.get((a + 1, i, j), 0) + p * val.get((a + 1, i + 1, j), 0)
                    vy = (1 - q) * val.get((a, i, j), 0) + q * val.get((a, i, j + 1), 0)
                    nextval[a, i, j] = min(vx, vy)
        if not adaptive:
            return min(initial) / sum((w for _, _, w in priors))
        val = nextval
    return val[0, 0, 0]


def small():
    # Every error vector, every depth-3 binary-action tree and all within-band orders.
    # Any tree uses 7 decision bits, including continuations after two hits.
    n = 3
    orders = list(product(permutations(range(3)), permutations(range(3, 6))))
    worlds = list(product((0, 1), repeat=6))
    def lose(k, l):
        return k + l >= 3 or k + 3 * l >= 4
    priors = [(1, 2, 2), (3, 1, 3), (2, 0, 1)]
    values = []
    for tree in range(128):
        risks = {}
        for labels in worlds:
            k = sum(labels[:3])
            l = sum(labels[3:])
            nbad = 0
            for order in orders:
                pos = [0, 0]
                idx = 0
                left = [k, l]
                for _ in range(3):
                    g = tree >> idx & 1
                    seen = labels[order[g][pos[g]]]
                    pos[g] += 1
                    left[g] -= seen
                    idx = 2 * idx + 1 + seen
                nbad += int(k + l - sum(left) <= 1 and lose(*left))
            if (k, l) in risks:
                assert risks[k, l] == nbad
            risks[k, l] = nbad
        values.append(Fraction(sum((risks[k, l] * w for k, l, w in priors)), 36 * 6))
    v = bayes(n, n, 3, priors, lose, exact=True)
    assert v == min(values) and v > 0
    print('exact tiny game', len(values) * len(worlds) * len(orders), 'runs, prior optimum', v)


def main():
    if not __debug__:
        raise RuntimeError('Run without -O')
    small()
    replay()
    for B,P,adaptive,r,want in [
        (729,[(0,51,479),(201,0,521)],False,1,.050061398962813959),
        (616,[(16,50,476),(196,5,524)],True,1,.050245206754061164)]:
        x = bayes(16000, 4000, B, P, bad, adaptive=adaptive, r=r)
        assert abs(x - want) < 2e-13
        print('independent prior', B, format(x, '.13f'))
    print('PASS. Floating cross-checks and exact tiny enumeration.')


if __name__ == '__main__':
    main()
