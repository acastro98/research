"""Two complete exact searches. Python 3.11+, integer arithmetic only.

These Python functions are also the sole source of decisions for the optional
local acceleration in accelerate.py. Hints delimit positive machine masks
(Bits, 128 bits), outer prefixes (Word, 64 bits), and small signed integers.
Run one instance at a time. Queries and the stopping proof are in replay.py.
"""
from itertools import combinations
from math import comb

Bits = Word = int
SIZE = 45 * 21 * 5                 # biggest layer index 44, r <= 20
counts = [0] * SIZE
hits = []


def bit(x: int) -> Bits:
    return Bits(1) << x


def missing(U: Bits, V: Bits, P: Bits, Q: Bits) -> Bits:
    # Formerly short and receives nothing, or formerly absent and receives < 2.
    return (U & ~(P | Q)) | (V & ~(P & Q))


def absent(V: Bits, P: Bits, Q: Bits) -> Bits:
    return V & ~(P | Q)


def scan(n: int, D: int, a: Bits, b: Bits, U: Bits, V: Bits,
         lo: int, hi: int, slots: int, price: int, mode: int):
    # Section 5. a and b are the same marks seen from either end.
    # counts[0:3] are visits, complete tests, violations of the balance guard.
    counts[0] += 1
    if slots == 0:
        counts[1] += 1
        if not U:
            hits.append(a)
        return
    if hi - lo + 1 < slots or U.bit_count() + V.bit_count() > price:
        return
    if slots == 1:
        cand: Bits = bit(hi + 1) - bit(lo)
        left: Bits = U
        while left and cand:
            g: int = left.bit_length() - 1
            left ^= bit(g)
            # Intersection with the interval removes high shifted bits.
            if V & bit(g):
                cand &= (a << g) & (a >> g)
            else:
                cand &= (a << g) | (a >> g)
        while cand:
            last: int = cand.bit_length() - 1
            cand ^= bit(last)
            counts[1] += 1
            hits.append(a | bit(last))
        return
    d: int = 1
    if U:
        d = U.bit_length() - 1
    next_price: int = price - (n - slots)
    while hi - lo + 1 >= slots and max(D - lo, hi) >= d:
        # mode 1 guards the invariant. Mode 2 bypasses this one cut for tests.
        if mode == 1 and abs(D - lo - hi) > 1:
            counts[2] += 1
            return
        if mode != 2 and 2 * d > D and V & bit(d) and min(D - lo, hi) < d:
            return
        x: int = lo
        if D - lo >= hi:
            lo += 1
        else:
            x = hi
            hi -= 1
        P: Bits = a >> x
        Q: Bits = b >> (D - x)
        scan(n, D, a | bit(x), b | bit(D - x), missing(U, V, P, Q),
             absent(V, P, Q), lo, hi, slots - 1, next_price, mode)


def walk(n: int, D: int, j: int, r: int, a: Word, b: Word, once: Bits, twice: Bits):
    # Section 3. No symmetry reduction. Bit j-x of a stands for occupied x<j.
    # b uses reflected coordinates. Each row has five counters, in CSV order.
    here: int = 5 * (21 * j + r)
    counts[here] += 1
    if r == 0:
        if twice != bit(D) - 2:
            counts[here + 3] += 1
            return
        counts[here + 4] += 1
        mask: Bits = 0
        i: int = 1
        while i <= j:
            if (a >> i) & 1:
                mask |= bit(j - i)
            if (b >> i) & 1:
                mask |= bit(D - j + i)
            i += 1
        hits.append(mask)
        return
    t: int = n - r
    budget: int = (n * (n - 1) - t * (t - 1)) // 2
    if 2 * (D - 1) - once.bit_count() - twice.bit_count() > budget:
        counts[here + 2] += 1
        return

    gap: int = D - 2 * j
    room: int = gap - 1
    top: Bits = bit(D - j)
    child: int = here + 105
    if r <= room:
        if twice & top:
            walk(n, D, j + 1, r, a << 1, b << 1, once, twice)
        else:
            counts[child + 1] += 1

    # Adding j contributes a, then b shifted by gap. Each batch adds <=1 per d.
    la: Bits = Bits(a)
    lb: Bits = Bits(b) << gap
    l1: Bits = once | la | lb
    l2: Bits = twice | (once & la) | ((once | la) & lb)
    if r - 1 <= room:
        if once & top:
            walk(n, D, j + 1, r - 1, (a | 1) << 1, b << 1, l1, l2)
            ra: Bits = Bits(b)
            rb: Bits = Bits(a) << gap
            r1: Bits = once | ra | rb
            r2: Bits = twice | (once & ra) | ((once | ra) & rb)
            walk(n, D, j + 1, r - 1, a << 1, (b | 1) << 1, r1, r2)
        else:
            counts[child - 5 + 1] += 2
    if r >= 2:
        # Add D-j as well. Include the mutual pair at gap exactly once.
        both: Bits = Bits(a | 1) << gap
        all1: Bits = l1 | b | both
        all2: Bits = l2 | (l1 & b) | ((l1 | b) & both)
        walk(n, D, j + 1, r - 2, (a | 1) << 1, (b | 1) << 1, all1, all2)


def coordinates(mask):
    return tuple(i for i in range(mask.bit_length()) if (mask >> i) & 1)


def state(D, sites, omit=False):
    """Build the scanner state in Python, even for an accelerated search."""
    U = V = bit(D) - 2 - (bit(85) if omit else 0)
    a = b = 0
    for x in sites:
        assert 0 <= x <= D and not a & bit(x)
        P, Q = a >> x, b >> (D - x)
        U, V = missing(U, V, P, Q), absent(V, P, Q)
        a |= bit(x)
        b |= bit(D - x)
    return a, b, U, V


def boundaries(n, D, omit=False, mode=1):
    """Each admissible pair of seven-bit masks. No quotient inside a tie."""
    assert 4 <= n <= min(D + 1, 22) and 14 <= D <= 100
    assert not omit or (n, D) == (22, 87)
    assert mode in (0, 1, 2)
    bands = range(11, 128, 16) if omit else range(3, 128, 4)
    pairs = [(a, b) for a in bands for b in bands if a <= b]
    if omit:
        pairs.sort(key=lambda t: -sum(x.bit_count() for x in t))
    for L, R in pairs:
        fringe = (*coordinates(L), *(D - x for x in coordinates(R)))
        t = len(fringe)
        if t > n:
            continue
        a, b, U, V = state(D, fringe, omit)
        if U >> (D - 6):
            continue
        yield (L, R), (n, D, a, b, U, V, 7, D - 7, n - t, comb(n, 2) - comb(t, 2), mode)


def initial(n, D, omit=False):
    """Initial layer. The six forced sites in the auxiliary search have one real 85."""
    assert D % 2 and 3 <= D <= 87 and 2 <= n <= min(D + 1, 22)
    if not omit:
        return n, D, 1, n - 2, 2, 2, 0, 0
    assert (n, D) == (22, 87)
    sites = (0, 1, 3, 84, 86, 87)
    a = sum(bit(4 - x) for x in sites if x < 4)
    b = sum(bit(4 + x - D) for x in sites if x > D - 4)
    once = twice = 0
    for x, y in combinations(sites, 2):
        if y - x < D:
            pair = bit(y - x)
            twice |= once & pair
            once |= pair
    assert once & bit(85) and not twice & bit(85)
    return n, D, 4, n - len(sites), a, b, once, twice | bit(85)


def direct(name, args, observer=None, split=None):
    """Execute the actual recursive Python. Optional observer sees every call.

    A split depth records disjoint walk subtrees for a checkpoint. All earlier
    counts (including immediate cuts at the split row) stay in the prefix.
    """
    from types import FunctionType
    assert name in ('walk', 'scan')
    fn = globals()[name]
    local = dict(globals(), counts=[0] * SIZE, hits=[])
    pending = []
    worker = FunctionType(fn.__code__, local)

    def visit(*xs):
        if observer:
            observer(*xs)
        if split is not None and xs[2] == split:
            pending.append(xs)
        else:
            worker(*xs)

    local[name] = visit if observer is not None or split is not None else worker
    local[name](*args)
    result = {k: v for k, v in enumerate(local['counts']) if v}
    if split is not None:
        assert name == 'walk'
        return result, local['hits'], pending
    return result, local['hits']
