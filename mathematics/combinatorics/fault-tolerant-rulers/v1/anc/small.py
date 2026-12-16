"""Independent finite controls. All search decisions remain in search.py.
Use literal coordinate differences and membership here, even across bit 64.
The seeded examples test implementation details. No theorem relies on sampling.
"""
from collections import Counter
from itertools import combinations
from math import comb
from random import Random

from ledger import canonical, distances, reflect, reconcile, score
import replay
import search


def prefix(s):
    D = s[-1]
    return (sum(1 << x for x in s if x <= 6), sum(1 << (D-x) for x in s if x >= D-6))


def expected_masks(n, D):
    # All end choices. Only the two endpoints prescribed.
    out = set()
    for x in range(1, 128, 2):
        for y in range(x, 128, 2):
            s = [i for i in range(7) if x >> i & 1] + [D-i for i in range(7) if y >> i & 1]
            if len(s) > n:
                continue
            c = Counter(abs(a-b) for a,b in combinations(s, 2))
            if all(c[d] >= 2 for d in range(D-6, D)):
                out.add((x,y))
    return out


def check_state(n, D, j, r, a, b, once, twice, exempt=()):
    positions = [x for x in range(j) if a >> (j-x) & 1]
    positions.extend(D-x for x in reversed(range(j)) if b >> (j-x) & 1)
    assert a.bit_count() + b.bit_count() == len(positions) == n-r
    assert positions == sorted(set(positions)) and positions[0] == 0 and positions[-1] == D
    freq = distances(positions)
    for d in exempt:
        assert freq[d] == 1
        freq[d] += 1
    assert once == sum(1 << d for d in range(1,D) if freq[d] >= 1)
    assert twice == sum(1 << d for d in range(1,D) if freq[d] >= 2)
    assert all(freq[d] >= 2 for d in range(D-j+1, D))


def checked(engines):
    def run(name, args):
        value = search.direct(name, args)
        for engine in engines:
            assert engine(name, args) == value, ('translation', name, args)
        return value
    return run


def small(engines):
    run = checked(engines)
    tested = weak = strong = scans = inputs = asymmetric = fixed = odd = odd_sets = states = 0

    def observe(*args):
        nonlocal states
        check_state(*args)
        states += 1

    for D in range(3,19):
        for n in range(2,D+2):
            all_w, all_r = set(), set()
            for xs in combinations(range(1,D), n-2):
                s = (0,*xs,D)
                tested += 1
                w = distances(s)
                if any(w[d] < 2 for d in range(1,D)):
                    continue
                all_w.add(s)
                if score(s) >= D-1:
                    all_r.add(s)
            weak += len(all_w)
            strong += len(all_r)
            if D % 2:
                text, layouts = replay.layered(search.direct, n, D, observer=observe)
                assert (text, layouts) == replay.layered(run, n, D)
                tally = reconcile(n, D, text, layouts)
                assert set(layouts) == all_w, ('walk', n, D)
                odd += 1
                odd_sets += sum(tally.values())
            if n < 4 or D < 14:
                continue
            log, raw, good = replay.general(run, n, D)
            expected = {s for s in all_w if prefix(s)[0] <= prefix(s)[1]}
            assert len(raw) == len(set(raw)) and set(raw) == expected, ('scan',n,D)
            assert good == set(map(canonical,all_r))
            assert len(log) == len(set(row[:2] for row in log))
            assert set(row[:2] for row in log) == expected_masks(n,D)
            W = Counter(prefix(s) for s in expected)
            R = Counter(prefix(s) for s in expected & all_r)
            for x,y,calls,leaves,wc,rc in log:
                assert calls >= 1 and leaves >= wc == W[x,y] and rc == R[x,y]
            assert replay.general(run, n, D, mode=0) == (log,raw,good)
            relaxed, candidates, passed = replay.general(run, n, D, mode=2)
            assert [r[:2]+r[4:] for r in relaxed] == [r[:2]+r[4:] for r in log]
            assert passed == good and sorted(candidates) == sorted(raw)
            asymmetric += sum(prefix(s)[0] == prefix(s)[1] and reflect(s) != s for s in raw)
            fixed += sum(reflect(s) == s for s in raw)
            scans += 1
            inputs += comb(D-1, n-2)
    assert (tested, weak, strong) == (262140,26594,24954)
    assert (scans, inputs, asymmetric, fixed) == (70,253872,400,181)
    assert (odd, odd_sets, states) == (80,87380,19213)
    print('D=3..18 subsets',tested,'double',weak,'robust',strong)
    print('Layers',odd,'queries,',odd_sets,'inputs,',states,'literal state tests')
    print('Scanner',scans,'queries in three modes,',inputs,'inputs, ties',asymmetric,
          'asymmetric orientations and',fixed,'fixed points')


def order(engines):
    # Intentionally unreachable interval. A test of the guard, not a valid search root.
    run = checked(engines)
    T = (0,1,3,5,14,16,18,19,20)
    pool = [tuple(sorted(T+add)) for add in combinations(range(7,12),3)]
    weak = [s for s in pool if min(distances(s)[d] for d in range(1,20)) >= 2]
    good = [s for s in pool if score(s) >= 19]
    assert len(good) == 3 and tuple(sorted(T+(7,8,10))) in good
    base = (12,20,*search.state(20,T),7,11,3,30)
    assert base[4].bit_length() == 13 and base[5] & (1 << 12)
    plain, empty = run('scan', (*base,0))
    guarded, none = run('scan', (*base,1))
    free, saved = run('scan', (*base,2))
    assert not empty and not none and plain == {0:1} and guarded == {0:1,2:1}
    assert sorted(map(search.coordinates, saved)) == sorted(weak)
    assert {s for s in map(search.coordinates, saved) if replay.robust(s)} == set(good)
    print('Deliberate imbalance D=20, [7,11]. Unguarded loses all, guard fires, bypass finds',
          len(weak),'double and',len(good),'robust')


def outer():
    tests = 0
    for D in range(14,101):
        for L in range(3,128,4):
            for R in range(L,128,4):
                fringe = [i for i in range(7) if L >> i & 1] + [D-i for i in range(7) if R >> i & 1]
                a, b, U, V = search.state(D, fringe)
                counts = Counter(abs(x-y) for x,y in combinations(fringe,2))
                ok = all(counts[d] >= 2 for d in range(D-6,D))
                for n in range(4,23):
                    assert (a.bit_count() <= n and not (U >> (D-6))) == (len(fringe) <= n and ok)
                    tests += 1
    assert tests == 872784
    print('Boundary filters', tests)
    intervals = reaches = 0
    for D in range(14,127):
        lo, hi = 7, D-7
        while lo <= hi:
            intervals += 1
            assert abs(D-lo-hi) <= 1
            for d in range(1,D):
                # Count all edges touching any undecided site by literal endpoints.
                possible = sum(lo <= x <= hi or lo <= x+d <= hi for x in range(D-d+1))
                if max(D-lo,hi) < d:
                    assert possible == 0
                if 2*d > D and min(D-lo,hi) < d:
                    assert possible <= 1
                reaches += 1
            if D-lo >= hi:
                lo += 1
            else:
                hi -= 1
    assert (intervals,reaches) == (6441,564661)
    print('Reach intervals',intervals,'lag tests',reaches)


def masks(engines):
    run = checked(engines)
    rng = Random(17011)
    tests = 0
    for D in range(14,127):
        for _ in range(12):
            S = []
            c = Counter()
            xs = list(range(D+1))
            rng.shuffle(xs)
            for x in xs:
                c.update(abs(y-x) for y in S)
                S.append(x)
                a, b, U, V = search.state(D,S)
                assert a == sum(1 << y for y in S) and b == sum(1 << (D-y) for y in S)
                assert U == sum(1 << d for d in range(1,D) if c[d] < 2)
                assert V == sum(1 << d for d in range(1,D) if c[d] == 0)
                tests += 1
    assert tests == 96276
    rng = Random(9107)
    slices = trials = 0
    for D in range(14,127):
        for rep in range(24):
            lo, hi = 7, D-7
            width = rng.randint(1,min(17,D-13))
            while hi-lo+1 > width:
                if D-lo >= hi:
                    lo += 1
                else:
                    hi -= 1
            S = [x for x in range(D+1) if not lo <= x <= hi and
                 (x < 2 or x > D-2 or rng.randrange(24) < rep)]
            expected = []
            for x in range(hi,lo-1,-1):
                trials += 1
                s = tuple(sorted(S+[x]))
                if replay.double(s):
                    expected.append(s)
            state = (len(S)+1,D,*search.state(D,S),lo,hi,1,len(S),1)
            stats, actual = run('scan',state)
            assert list(map(search.coordinates,actual)) == expected
            assert stats.get(1,0) == len(expected)
            slices += 1
    assert slices == 2712
    print(tests,'state updates,',slices,'one-mark slices,',trials,'literal completions')


def branches():
    # Split at the actual frontier. An independent ordered fringe construction
    # should give precisely the same sets, including the 11 and 5 fixed masks.
    for omit in (False,True):
        root = search.initial(22,87,omit)
        def observe(*args):
            check_state(*args, exempt=(85,) if omit else ())
        _, _, parts = search.direct('walk',root,observer=observe,split=7)
        expected = set()
        for key,args in search.boundaries(22,87,omit):
            expected.add(key)
            expected.add(key[::-1])
        actual = [(sum(1 << x for x in range(7) if a >> (7-x) & 1),
                   sum(1 << x for x in range(7) if b >> (7-x) & 1))
                  for _,_,_,_,a,b,_,_ in parts]
        assert len(actual) == len(expected) == (43 if omit else 489)
        assert set(actual) == expected
        print('Depth-7 partition, exempt 85' if omit else 'Depth-7 partition, all lags',
              len(actual),'oriented blocks')


def test(engines=()):
    order(engines)
    branches()
    small(engines)
    outer()
    masks(engines)

