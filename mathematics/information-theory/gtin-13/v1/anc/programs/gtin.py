"""Lossless auxiliary tags for synthetic strings under the GS1 check equation.

Only the string of digits is modelled. This is not a GS1 allocation validator.
The functions take strings, so leading zeroes, including a deleted zero, survive.
"""
from typing import Callable, Optional, Tuple


def _digits(s: str) -> Tuple[int, ...]:
    if not isinstance(s, str) or any(c < '0' or c > '9' for c in s):
        raise ValueError("use a string of ASCII decimal digits")
    return tuple(map(int, s))


def _weights(n: int) -> Tuple[int, ...]:
    """The rightmost digit is the check digit and has weight one."""
    return tuple(1 if (n - i) % 2 else 3 for i in range(n))


def valid(x: str) -> bool:
    data = _digits(x)
    return bool(data) and sum(a*w for a, w in zip(data, _weights(len(x)))) % 10 == 0


def complete(body: str) -> str:
    """Append the check digit to a synthetic body."""
    a = _digits(body)
    return body + str(-sum(d*w for d, w in zip(a, _weights(len(a)+1))) % 10)


def completions(y: str) -> Tuple[str, ...]:
    """Enumerate all distinct checksum-valid strings after inserting one digit."""
    data = _digits(y)
    w = _weights(len(y)+1)
    a = (-sum(v*b for v, b in zip(data, w[1:])) * pow(w[0], -1, 10)) % 10
    out = [str(a) + y]
    for i, v in enumerate(data):
        if a != v:
            a = (v + (a-v)*w[i]*pow(w[i+1], -1, 10)) % 10
            out.append(y[:i+1] + str(a) + y[i+1:])
    return tuple(out)


def _checked(x: str) -> Tuple[int, ...]:
    if not valid(x):
        raise ValueError("checksum failed")
    return _digits(x)


def _maj(order: Tuple[int, ...]) -> int:
    return sum(i for i in range(1,len(order)) if order[i-1] > order[i])


def baseline(x: str) -> int:
    """Conventional Tenengolts tag using the weak ascent signature, 5*n values."""
    digits = _checked(x)
    n = len(x)
    ascent = (n*(n-1)//2 - _maj(digits)) % n
    return (sum(digits) % 5)*n + ascent


def tag(x: str) -> int:
    """Positive lifted weights. Uses n+ceil(n/2) values. For GTIN-13 use 0..19."""
    digits = _checked(x)
    prefix = 0
    score = 0
    prev = -1
    for d,w in zip(digits, _weights(len(x))):
        r = 2*(d % 5) + d%2
        if prev > r:
            score += 5*prefix
        h = (2*w) % 5
        score -= h*(d % 5)
        prefix += h
        prev = r
    return (score % (5*prefix)) // 5


def difference_tag(x: str, multiplier: int = 1, left: bool = False,
                   right: bool = False) -> int:
    """GTIN-13 family with four scales and two optional endpoint adjustments.

    With the defaults this is tag(x). To decode a different variant call
    decode with encode=lambda w: difference_tag(w, multiplier, left, right).
    """
    y = _checked(x)
    if len(y) != 13:
        raise ValueError("the endpoint variants here use length 13")
    if type(multiplier) is not int or not 1 <= multiplier <= 4:
        raise ValueError("the multiplier must lie in 1..4")
    if type(left) is not bool or type(right) is not bool:
        raise ValueError("endpoint switches must be booleans")
    r = [a * multiplier % 5 for a in y]
    g = [(r[i+1] - r[i]) % 5 or 5 * int(y[i] % 2 > y[i+1] % 2)
         for i in range(12)]
    total = sum((i + (i+1)//2) * q for i, q in enumerate(g, 1)) - 20 * r[-1]
    return (total // 5 - (left and g[0] >= 3) + (right and g[-1] >= 3)) % 20


def decode(received: str, stored: int, n: int = 13,
           encode: Callable[[str], int] = tag) -> Optional[str]:
    """Return one consistent word, or None for zero/multiple matches.

    The promise is exactly one digit missing or exactly one digit added.
    Out-of-model corruption can still yield a unique, incorrect result.
    """
    _digits(received)
    if type(n) is not int or n < 1:
        raise ValueError("expected length must be a positive integer")
    if type(stored) is not int:
        raise ValueError("stored tag must be an integer")
    if len(received) == n-1:
        candidates = completions(received)
    elif len(received) == n+1:
        candidates = {received[:i]+received[i+1:] for i in range(n+1)}
    else:
        raise ValueError("received length must differ from the original by one")
    matching = [x for x in candidates if valid(x) and encode(x) == stored]
    return matching[0] if len(matching) == 1 else None


def recover(received: str, stored: int, n: int = 13) -> Optional[str]:
    """Linear-time decoder of the positive lift, including a spurious digit.

    The first gap supplies a word. Sliding the gap changes at most two
    positions. Only comparisons touching those positions need updating.
    The input is promised to have exactly one insertion or deletion.
    """
    import itertools
    y = _digits(received)
    if type(n) is not int or n < 1:
        raise ValueError("expected length must be a positive integer")
    if type(stored) is not int:
        raise ValueError("stored tag must be an integer")
    if len(y) not in (n-1,n+1):
        raise ValueError("received length must differ from the original by one")
    w = _weights(n)
    h = tuple(2*u % 5 for u in w)
    p = tuple(itertools.accumulate(h, initial=0))
    if not 0 <= stored < p[-1]:
        return None
    missing = len(y)==n-1
    if missing:
        start = -sum(u*v for u,v in zip(w[1:],y))*pow(w[0],-1,10) % 10
        x = [start,*y]
    else:
        x = list(y[1:])

    def comparisons(lo,hi):
        return 5*sum(p[i] for i in range(max(1,lo),min(n,hi+1))
                     if (x[i-1]%5,x[i-1]%2) > (x[i]%5,x[i]%2))

    raw = comparisons(1,n-1) - sum(u*(v%5) for u,v in zip(h,x))
    check = sum(u*v for u,v in zip(w,x))
    answer = None
    for gap in range(len(y)+1 if missing else len(y)):
        if gap:
            i=gap-1
            if x[i]==y[i]:
                continue  # identical candidate
            width=2 if missing else 1
            raw-=comparisons(i,i+width)
            if missing:
                b=(y[i]+(x[i]-y[i])*w[i]*pow(w[i+1],-1,10)) % 10
                new=(y[i],b)
            else:
                new=(y[i],)
            for j,a in enumerate(new,i):
                check+=w[j]*(a-x[j])
                raw+=h[j]*(x[j]%5-a%5)
                x[j]=a
            raw+=comparisons(i,i+width)
        if check%10==0 and raw%(5*p[-1])==5*stored:
            if answer is not None:
                return None
            answer=''.join(map(str,x))
    return answer


