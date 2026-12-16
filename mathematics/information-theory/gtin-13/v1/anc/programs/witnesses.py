"""Literal tests of the short proofs, baselines and prior-work comparisons.
Python 3.9+. No data files or project encoder imported. All digits synthetic.
"""
from itertools import accumulate, combinations, product
if not __debug__:
    raise RuntimeError("Run without -O")

W = (1, 3)*6 + (1,)
H = (2, 1)*6 + (2,)
P = tuple(accumulate(H))
RULES = tuple(product(range(1, 5), (0, 1), (0, 1)))

def digits(s):
    return tuple(map(int, s))

def check(x):
    return len(x) == 13 and all(d in range(10) for d in x) and sum(
        a*b for a, b in zip(x, W)) % 10 == 0

def tag(x, alpha=1, left=0, right=0):
    assert check(x)
    v = [(alpha*t % 5, t % 2) for t in x]
    arc = [y[0]-z[0]+5*(z > y) for z, y in zip(v, v[1:])]
    # Independently evaluate both expressions, including a descending tie.
    raw = sum(p for p, z, y in zip(P, v, v[1:]) if z > y)
    b = sum(h*z[0] for h, z in zip(H, v))
    c = sum(p*g for p, g in zip(P, arc))-20*v[-1][0]
    assert b % 5 == 0 and 5*raw-b == c
    return (raw-b//5-left*(arc[0] >= 3)+right*(arc[-1] >= 3)) % 20

def even_word(nonzero, endpoint, alpha=1):
    """Use one-based indices for the transformed differences D_i."""
    D = [nonzero.get(i, 0) for i in range(1, 13)]
    r = [endpoint % 5]
    for d in reversed(D):
        r.append((r[-1]-d) % 5)
    x = tuple(next(v for v in range(0, 10, 2) if alpha*v % 5 == a)
              for a in reversed(r))
    assert check(x) and alpha*x[-1] % 5 == endpoint % 5
    assert [alpha*(v-u) % 5 for u, v in zip(x, x[1:])] == D
    return x

def attainment():
    common = {even_word({3:u}, r) for u, r in product(range(5), repeat=2)}
    inputs = {(0,)*13}
    assert len(common) == 25
    for a, l, r in RULES:
        rule = a, l, r
        labels = set()
        for u, R in product(range(4), range(5)):
            x = even_word({3:u}, R, a)
            assert x in common and tag(x, *rule) == (u-4*R) % 20
            labels.add(tag(x, *rule))
        assert labels == set(range(20))
        for t in range(1, 5):
            x = even_word({3:t}, -t)
            assert tag(x, *rule) == (5*(a*t % 5)-20) % 20
            assert (tag(x, *rule) == tag((0,)*13, *rule)) == (a*t % 5 == 4)
            inputs.add(x)
        tests = (even_word({1:3, 2:3}, 0, a), even_word({3:3}, 0, a),
                 even_word({4:1, 12:3}, 0, a), even_word({}, 2, a))
        assert [tag(z, *rule) for z in tests] == [3-l, 3, 12+r, 12]
        inputs.update(tests)
    assert len(inputs) == 21
    patterns = {tuple(tag(x, *rule) == tag(y, *rule)
                      for x, y in combinations(sorted(inputs), 2)) for rule in RULES}
    assert len(patterns) == 16
    print("All 16 rules attain 20 values. Equality on 21 inputs separates 16 partitions.")

def dvt(x, q):
    return sum(i*((u-v) % q) for i, (u, v) in
               enumerate(zip(x, x[1:]+(0,)), 1)) % (q*len(x))

def ascent(x):
    return sum(i for i in range(1, len(x)) if x[i-1] <= x[i]) % len(x)

def baselines():
    A, B = set(), set()
    for y in range(1, 10, 2):
        for j in range(1, 14):
            x = (y,)*(j-1) + ((y+5) % 10,) + (y,)*(13-j)
            assert check(x) and dvt(x, 10) == (10*j-5+13*y) % 130
            A.add((sum(x) % 5, ascent(x)))
            B.add(dvt(x, 10))
    assert A == set(product(range(5), range(13))) and B == set(range(0, 130, 2))
    print("Both unmodified baselines attain exactly 65 values on the same 65 inputs.")

def drops(x):
    return {x[:j]+x[j+1:] for j in range(len(x))}

def expansion(x):
    return tuple(4-(c % 5) for c, h in zip(x, H) for _ in range(h))

def comparisons():
    x, y = map(digits, ("2600000000000", "6000000000004"))
    assert digits("600000000000") in drops(x) & drops(y)
    assert not drops(expansion(x)) & drops(expansion(y))
    assert [expansion(t).count(2) for t in (x, y)] == [2, 0]
    for z in (x, y):
        assert (dvt(expansion(z), 5)-80) % 100 == 5*tag(z)
    x, y = map(digits, ("5500000000000", "5050000000000"))
    assert drops(x) & drops(y) and expansion(x) == expansion(y)
    assert (tag(x), tag(y)) == (3, 7)
    print("Expansion can destroy a common trace or identify two distinct valid words.")
    for q, u, v, trace, expected in (
            (10, "4200000000000", "2600000000000", "200000000000", (11, 20)),
            (5, "8400000000000", "4200000000000", "400000000000", (10, 5))):
        x, y = map(digits, (u, v))
        assert digits(trace) in drops(x) & drops(y) and tag(x) != tag(y)
        f, g = (tuple(c*w % q for w, c in zip(W, z)) for z in (x, y))
        assert sum(f) % q == sum(g) % q == 0 and not drops(f) & drops(g)
        assert (ascent(f), dvt(f, q)) == (ascent(g), dvt(g, q)) == expected
        print("Position scaling, modulus", q, "common ordinary check, ascent and moment", 0, *expected)
    x, y = map(digits, ("0084000000000", "0886000000000"))
    assert [(sum(z) % 5, ascent(z), dvt(z, 10)) for z in (x, y)] == [(2, 6, 32)]*2
    assert (tag(x), tag(y)) == (4, 9)
    print("Identical ordinary checks (2,6,32), different outputs 4 and 9. No confusability required.")
    # A direct positional-moment class can contain a deletion collision.
    x, y = map(digits, ("8080000000004", "0820000000004"))
    assert digits("080000000004") in drops(x) & drops(y)
    assert [sum(i*(c % 5) for i, c in enumerate(z, 1)) for z in (x, y)] == [64, 64]
    assert (tag(x), tag(y)) == (3, 5)
    print("Integer moment 64, class 11 modulo 53, distinct outputs 3 and 5.")

def boundary_example():
    """The first zero-sum test by itself is insufficient in the converse."""
    n = 13
    modulus = 5*n
    B = [[(w*d) % 5 for d in range(5)] for w in W]
    assert all(sorted(v) == list(range(5)) for v in B) and 4*n < modulus
    D = [2, 1, 4, 2]
    first = sum(row[d] for row, d in zip(B[2:6], D))
    other = sum(row[2]+row[4]-row[1] for row in B[2:6])
    assert first == other == 10
    x, y = map(digits, ("0602828000004", "0628248000004"))
    assert check(x) and check(y) and digits("062828000004") in drops(x) & drops(y)
    assert tag(x) != tag(y)
    assert [(b-a) % 5 for a, b in zip(x[2:6],y[2:6])] == D
    for z in (x, y):
        diffs = [(b-a) % 5 for a,b in zip(z,z[1:])]
        bad = sum(sum(t[d] for t in B[:i]) for i,d in enumerate(diffs,1))
        assert (bad-sum(W)*(z[-1] % 5)) % modulus == 60
    print("First shift test alone fails. The two boundary expressions equal 10, both trial outputs are 60.")

if __name__ == "__main__":
    attainment()
    baselines()
    comparisons()
    boundary_example()
    print("PASS direct witness checks. These tests alone do not prove the converse.")
