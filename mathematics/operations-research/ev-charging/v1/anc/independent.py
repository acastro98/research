"""Independent exact witness checker for E01. Standard library only.

Run with a JSON document (one case or a list). Each case has T, jobs,
caps, x, y. A row is a list of [slot, power] pairs. A job is [A,E,a,U].
For a rejection supply cut instead of x,y. All numbers are integers or
rational strings. This module imports no construction, flow or MIP code.
"""
from functools import lru_cache
from fractions import Fraction
from itertools import product
from pathlib import Path
import json
import sys


def require(test, msg):
    if not test:
        raise ValueError(msg)


def number(value):
    require(type(value) in (str, int, Fraction), "Only exact numbers")
    return Fraction(value)


def integer(value, upper):
    require(type(value) == int and 0 <= value < upper, "Slot outside the horizon")
    return value


def slotset(A, T):
    S = {integer(t, T) for t in A}
    require(len(S) == len(A), "Repeated slot")
    return S


def parse_jobs(data, T):
    jobs = []
    for A, E, a, U in data:
        S = slotset(A, T)
        E, a, U = map(number, [E, a, U])
        require(0 < a <= U and E >= 0, "Invalid job")
        require(any(r*a <= E <= r*U for r in range(len(S)+1)), "Unachievable demand")
        jobs.append((S, E, a, U))
    return jobs


@lru_cache(maxsize=300000)
def minimum(n, E, a, U, outside):
    """Minimum required in a set. Examine *every* feasible support size.

    At fixed size, put as many active slots outside as possible. Both
    lower bounds on the inside amount decrease when that count increases.
    """
    ans = E
    low, high = -(-E // U), min(n, E // a)
    for count in range(low, high+1):
        out = min(count, outside)
        ans = min(ans, max((count-out)*a, E-out*U))
    return ans


def demand_inside(jobs, cut, box=False):
    value = 0
    for A, E, a, U in jobs:
        out = len(A-cut)
        value += max(0, E-out*U) if box else minimum(len(A), E, a, U, out)
    return value


def check_rows(jobs, rows, T, kind):
    require(len(jobs) == len(rows), "Number of rows")
    require(kind in ("box", "hull", "legal"), "Schedule kind")
    total = [0]*T
    for (A, E, a, U), row in zip(jobs, rows):
        taken, values = set(), []
        for t, val in row:
            t = integer(t, T)
            v = number(val)
            require(t in A and t not in taken, "Outside availability or duplicate slot")
            require(0 <= v <= U, "Power outside box")
            require(kind != "legal" or v == 0 or v >= a, "Power in the dead band")
            total[t] += v
            taken.add(t)
            values.append(v)
        require(sum(values) == E, "Wrong energy")
        if kind == "hull":
            # Maximising a b-subset sum amounts to sorting its entries.
            mass = 0
            for b, v in enumerate(sorted(values, reverse=True), 1):
                mass += v
                require(E-mass >= minimum(len(A), E, a, U, b), "Outside row hull")
    return total


def check_lower(jobs, T, item, kind, base=None):
    value = number(item["value"])
    profile = [0]*T if base is None else list(map(number, base))
    Q = slotset(item["cut"], T)
    require(Q and value*len(Q) == demand_inside(jobs, Q, kind == "box") +
            sum(profile[t] for t in Q), "Cut is not tight")
    levels = check_rows(jobs, item["rows"], T, kind)
    require(max(x+b for x, b in zip(levels, profile)) == value, "Flow or lower bound wrong")
    return levels


def check_increase(jobs, x, y, T, q=None, demand_bound=True):
    heights = [0]*T
    for A, E, a, U in jobs:
        if not E:
            continue
        b = E/(E//a) if demand_bound else min(U, 2*a)
        for t in A:
            heights[t] = max(heights[t], b)
    if q is None:
        q = [Fraction(1, max(1, sum(b > 0 for b in heights)))]*T
    require(len(q) == T, "Weight count")
    for t, r in enumerate(q):
        r = number(r)
        require(0 <= r <= 1, "Invalid weight")
        require(y[t] <= x[t]+heights[t]*(1-r), "Reserve exceeded at slot "+str(t))


def check(case):
    T = case["T"]
    require(type(T) == int and T > 0, "Empty horizon")
    jobs = parse_jobs(case["jobs"], T)
    caps = list(map(number, case["caps"]))
    require(len(caps) == T and min(caps) >= 0, "Invalid capacity")
    if "cut" in case:
        S = slotset(case["cut"], T)
        require(demand_inside(jobs, S) > sum(caps[t] for t in S), "No strict obstruction")
        return "strict obstruction"
    x = check_rows(jobs, case["x"], T, "hull")
    require(all(v <= c for v, c in zip(x, caps)), "Average exceeds capacity")
    y = check_rows(jobs, case["y"], T, "legal")
    if "q" in case:
        q = list(map(number, case["q"]))
        require(sum(q) <= 1, "Global deficit budget exceeded")
        check_increase(jobs, x, y, T, q)
    else:
        check_increase(jobs, x, y, T)
    if "site" in case:
        limits = list(map(number, case["site"]))
        require(len(limits) == T and all(v <= c for v, c in zip(y, limits)), "Site limit exceeded")
    return "legal schedule"


def patterns(job, T):
    """All active supports and their exact residual transportation cuts."""
    A, E, a, U = job
    A = sum(1 << t for t in A)
    ret = []
    for mask in range(1 << T):
        if mask & ~A or not a*bin(mask).count("1") <= E <= U*bin(mask).count("1"):
            continue
        ret.append(tuple(max(a*bin(mask & s).count("1"), E-U*bin(mask & ~s).count("1"))
                         for s in range(1, 1 << T)))
    if not ret:
        raise ValueError("No active support")
    return ret


def exact_possible(jobs, caps, T):
    pat = [patterns(j, T) for j in jobs]
    limits = [sum(caps[t] for t in range(T) if s >> t & 1) for s in range(1, 1 << T)]
    for support in product(*pat):
        if all(sum(req) <= cap for req, cap in zip(zip(*support), limits)):
            return True
    return False


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 -E -B independent.py cases.json")
    data = json.loads(Path(sys.argv[1]).read_text())
    cases = data if type(data) == list else [data]
    require(cases, "Empty file")
    print("Exact independent checks:", len(cases), "cases")
    for i, case in enumerate(cases, 1):
        print(i, case.get("name", ""), check(case))
