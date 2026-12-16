"""Independent exact obstruction test on the three-slot type list in the paper.

No call to the construction, flow computations, scripts or stored results.
Either obtain a separating weighted cut for every branch, or explicitly
report an unresolved branch. All weights and comparisons use integers.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import lcm
import json

BITS = (1, 2, 4)
CUTS = range(1,7)
SIZE = [bin(s).count("1") for s in range(8)]
UNIT = {s: tuple(int(bool(s & t)) for t in BITS) for s in CUTS}


def row_profiles(A,E,a,U):
    # For each possible active support, direct lower bounds inside each set.
    answers = set()
    for r in range(1,8):
        if r & ~A or not (SIZE[r]*a <= E <= SIZE[r]*U):
            continue
        answers.add(tuple(max(a*SIZE[r & s], E-U*SIZE[r & ~s]) for s in range(8)))
    return sorted(answers)


def row_types():
    for a,U in [(1,1),(2,2),(2,3),(2,4),(2,7),(3,4),(3,8)]:
        for A in range(1,8):
            for E in range(1,1+SIZE[A]*U):
                pats = row_profiles(A,E,a,U)
                if pats:
                    yield (A,E,a,U), pats


def lower(w, base, scale, b):
    # w is a linear combination of incidence vectors. Nested lower bounds
    # suffice for the average part. The q part uses only q>=0 and sum(q)<=1.
    small, mid, large = sorted(range(3),key=w.__getitem__)
    i = BITS[large]
    j = i | BITS[mid]
    raw = w[small]*base[7]+(w[mid]-w[small])*base[j]+(w[large]-w[mid])*base[i]
    terms = [v*t for v,t in zip(w,b)]
    return scale*raw+sum(terms)-max(terms)


def weighted_conflict(bounds, added, base, scale, b, stats):
    others = [s for s in bounds if s!=added]
    for size in range(1,min(2,len(others))+1):
        for other in combinations(others,size):
            labels = (added,) + other
            rhs = sum(bounds[s] for s in labels)
            w = tuple(sum(UNIT[s][i] for s in labels) for i in range(3))
            if lower(w,base,scale,b) >= scale*rhs:
                stats["conflicts_"+str(size+1)] += 1
                return True
    return False


def obstruction(jobs, stats, multiplier=(1,1)):
    rows = [job[0] for job in jobs]
    support = [job[1] for job in jobs]
    patterns = sorted({tuple(map(sum,zip(*p))) for p in product(*support)})
    base = tuple(map(min,zip(*patterns)))
    scale = lcm(*(E//a for A,E,a,U in rows))*multiplier[1]
    b = tuple(max([0]+[scale*E*multiplier[0]//((E//a)*multiplier[1])
                       for A,E,a,U in rows if A & t]) for t in BITS)
    stats["different_positive_scales"] += int(len(set(b)-{0})>1)
    stats["three_used_slots"] += int(min(b)>0)
    baseline = {s:lower(UNIT[s],base,scale,b) for s in CUTS}
    clauses = set()
    stats["distinct_demand_vectors"] += len(patterns)
    for p in patterns:
        choices = tuple((s,p[s]) for s in CUTS if scale*p[s]>baseline[s])
        if not choices:
            stats["common_support"] += 1
            return None
        clauses.add(choices)
    clauses = sorted(clauses, key=lambda a:(len(a),a))
    stats["branch_required"] += 1
    def visit(k, bounds):
        stats["nodes"] += 1
        while k < len(clauses) and any(s in bounds and bounds[s] <= cap
                                          for s,cap in clauses[k]):
            k += 1
        if k == len(clauses):
            return bounds
        for s,cap in clauses[k]:
            new = dict(bounds)
            new[s] = cap
            if weighted_conflict(new,s,base,scale,b,stats):
                continue
            bad = visit(k+1,new)
            if bad is not None:
                return bad
        return None
    return visit(0,{})


def main():
    types = list(row_types())
    assert len(types) == 283
    # Wrong half-scale guarantee. A single legal activation of size 3,
    # uniform mean 1 and q=(1/3,1/3,1/3) would give capacities (2,2,2).
    trap = ((7,3,2,4),row_profiles(7,3,2,4))
    bad = obstruction([trap],Counter(),(1,2))
    assert bad and all(2*SIZE[s]<cap for s,cap in bad.items()), bad
    assert obstruction([trap],Counter()) is None
    print("Half-scale negative control. Strict obstruction at (2,2,2)",bad,flush=True)
    stats = Counter(unresolved=0)
    for jobs in combinations_with_replacement(types,2):
        bad = obstruction(jobs,stats)
        stats["pairs"] += 1
        if bad:
            stats["unresolved"] += 1
            if stats["unresolved"] <= 4:
                print("Investigate", [j[0] for j in jobs], bad,flush=True)
    print(json.dumps(dict(stats),sort_keys=True,indent=2))
    assert stats["pairs"] == 40186
    assert stats["unresolved"] == 0


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    main()
