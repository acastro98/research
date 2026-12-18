"""Independent exact checks for the examples in the article. Python 3.9+."""
from math import gcd, lcm, prod, factorial
from fractions import Fraction


def Q(y):
    return lcm(*range(1, y + 1))


def hits(k, s, d):
    return any(n % d == 0 for n in range(k, k + s + 1))


def covers(k, s, y):
    return all(hits(k, s, d) for d in range(1, y + 1))


def parameters(y, s):
    h = 1
    while Q(h) <= s:
        h += 1
    return h, y // h


def groups(y, z):
    """Use minimal nondivisors and actual multiples instead of prime factorizations."""
    D = Q(z)
    entries = {}
    for d in range(1, y + 1):
        if D % d == 0 or any(d % r == 0 for r in entries):
            continue
        B = lcm(*range(d, y + 1, d))
        E = gcd(B, D)
        M = B // E
        assert B == d * Q(y // d)
        assert gcd(M, D // E) == 1
        assert all(gcd(M, t[2]) == 1 for t in entries.values())
        entries[d] = (B, E, M)
    assert Q(y) == D * prod(t[2] for t in entries.values())
    return entries


def count_at_positions(y, s):
    _, u = parameters(y, s)
    assert u >= max(1, 2 * s) and u * u >= y
    entries = groups(y, u)
    return [prod(1 + a // E + (s - a) // E for _, E, _ in entries.values())
            for a in range(s + 1)]


def path_matching(N, d):
    # Count vertices in each path directly. Pair consecutive vertices in the path.
    return sum(len(range(i, N, d)) // 2 for i in range(d))


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    # Section 1. Product and individual hit tests differ.
    assert prod(range(8, 11)) == factorial(6)
    assert covers(8, 2, 5) and not hits(8, 2, 6)
    print("8,9,10 hit all prime powers through 6, have product 6!, and miss 6.")

    # Section 3. A common multiple through u is not automatic at u > s.
    k = 9_801_790
    assert parameters(18, 5) == (3, 6) and covers(k, 5, 18)
    m = k + 2
    assert [n for n in range(k, k + 6) if n % 6 == 0] == [m]
    assert m % 5 and not (m - 2) % 10 and not (m + 3) % 15
    assert not hits(k, 5, Q(6))
    print("s=5, y=18, k=9801790 cover all requirements but miss lcm(1,...,6).")

    # Sections 1 and 4. Compare the formulas with one direct period.
    assert groups(16, 5)[8] == (16, 4, 4)
    assert parameters(15, 2) == (3, 5)
    assert {r: v[1] for r, v in groups(15, 5).items()} == {7: 2, 8: 4, 9: 3, 11: 1, 13: 1}
    y, s, primes = 15, 2, (2, 3, 5, 7, 11, 13)
    period = Q(y)
    assert period == 360_360
    good, prime_count, counts = [], 0, [0, 0, 0]
    for k in range(1, period + 1):
        prime = all(hits(k, s, p) for p in primes)
        prime_count += int(prime)
        if covers(k, s, y):
            assert prime
            good.append(k)
            a, = [i for i in range(s + 1) if (k + i) % Q(5) == 0]
            counts[a] += 1
    assert prime_count == 5_832 == period * prod(Fraction(min(s + 1, p), p) for p in primes)
    assert counts == [18, 9, 18] == count_at_positions(15, 2)
    assert len(good) == 45 and good[0] == 1078
    print("y=16, z=5, group 8 gives B=16, E=4, M=4.")
    print("y=15, H=3, period", period, "prime", prime_count, "all", len(good),
          "by position", counts, "first k", good[0])
    # This is an evaluation of (7), not an enumeration of a 43-digit period.
    by_a = count_at_positions(102, 2)
    assert by_a == [2_834_352, 177_147, 2_834_352] and sum(by_a) == 5_845_851
    print("y=102, H=3, counts from (7)", by_a, "total", sum(by_a))

    # Section 7. Use the actual path lengths. No assumption on optimal sparse rulers.
    k = good[0]
    N = 2 * k + s
    assert N == 2158
    for d in range(1, 16):
        j = N // (2 * d)
        assert path_matching(N, d) == max(j * d, N - (j + 1) * d) >= k
    print("N=2158, each distance 1 to 15 has at least 1078 disjoint pairs.")
    print("PASS exact examples. No asymptotic assertion is tested by this computation.")


if __name__ == "__main__":
    main()
