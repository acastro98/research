"""Independent arithmetic and support checks for examples in the manuscript."""
from fractions import Fraction as Q
from itertools import combinations, product
import json
import independent as v


def support_peaks(n, E, a, U, mode):
    """One exact energy on n slots. A partial slot has no positive lower rate.

    At fixed labelled positive support the total upper condition gives
    p >= E/count, and each required lower rate must be <= p. Equality is
    attainable by filling the minimum amounts and distributing the rest.
    Empty final slots are handled by omitting them from the support.
    """
    out = {}
    for count in range(1, n+1):
        for S in combinations(range(n), count):
            full = count if mode == "whole" else count-1 if mode == "last" else 0
            if E > count*U or E < full*a or (full < count and E == full*a):
                continue
            best = max(Q(E, count), a if full else 0)
            assert best <= U
            out[",".join(map(str, S))] = str(best)
    return out


def evaluate():
    E = Q(19, 10)
    mixed = E/4
    variants = {}
    for mode, answer in [("whole", E), ("last", 1), ("all", mixed)]:
        cases = support_peaks(4, E, 1, 2, mode)
        best = min(map(Q, cases.values()))
        assert best == answer
        variants[mode] = dict(peak=str(best), extra=str(best-mixed), cases=cases)
    assert Q(19, 10)-Q(19, 40) == Q(57, 40)
    first = v.parse_jobs([[[0, 1, 2, 3], E, 1, 2]], 4)
    average = [list(enumerate([mixed]*4))]
    assert v.check_rows(first, average, 4, "hull") == [mixed]*4
    assert not v.exact_possible(first, [E-1/Q(1000)]*4, 4)
    assert v.exact_possible(first, [E]*4, 4)

    # A vertex of either flow lift, with an explicit two-sided perturbation.
    a = v.parse_jobs([[[0, 1, 2], 5, 2, 4]]*2, 3)
    layers = [(2, 2, 0), (0, 0, 1)]
    assert sum(layers[0]) == 4 and max(layers[0]) == 2
    assert sum(layers[1]) == 1 and max(layers[1]) == 1
    for move in [Q(-1, 2), 0, Q(1, 2)]:
        shifted = [list(enumerate((2+z, 2-z, 1))) for z in [move, -move]]
        assert v.check_rows(a, shifted, 3, "hull") == [4, 4, 2]

    # Fixed prefix obstruction. Restricting the residual mass to the tail
    # requires exactly one active slot. Reduction of the first power suffices.
    A = list(range(5))
    j = v.parse_jobs([[A, 236, 40, 160]], 5)
    x = v.check_rows(j, [list(enumerate([160]+[19]*4))], 5, "hull")
    y = v.check_rows(j, [[(0, 156), (1, 40), (2, 40)]], 5, "legal")
    v.check_increase(j, x, y, 5)
    tail = v.parse_jobs([[list(range(4)), 76, 40, 160]], 4)
    assert not v.exact_possible(tail, [19+Q(236, 5)]*4, 4)
    assert v.exact_possible(tail, [76]*4, 4)

    tree = dict(T=3, jobs=[[[0, 1], 3, 2, 4], [[1, 2], 3, 2, 4]], caps=[2]*3,
                x=[[[0,2],[1,1]], [[1,1],[2,2]]], y=[[[0,3]], [[2,3]]], site=[4]*3)
    v.check(tree)
    J = v.parse_jobs(tree["jobs"], 3)
    assert not v.exact_possible(J, [Q(299, 100)]*3, 3)
    assert v.exact_possible(J, [3]*3, 3)
    assert all(not (q*Q(7,3) <= 5 and (3-q)*Q(7,3) <= 2) for q in range(4))

    # A finite menu with a gap at the top. Even individual feasibility holds.
    discrete = {}
    for M in [5, 11, 40]:
        sums = [r for r in product([0, 1, M], repeat=2) if sum(r) == M]
        assert sorted(sums) == [(0, M), (M, 0)]
        discrete[str(M)] = str(Q(M, 2))
    return dict(opening=variants, projection_delta="1/2", tree=tree, discrete=discrete,
                fixed_prefix_increase=57, lowered_peak_increase=21)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    print(json.dumps(evaluate(), sort_keys=True, indent=1))
