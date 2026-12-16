"""Exhaustive runs, with no ledger, witness or query counts used for pruning.

Calls to either engine take a function name and a tuple of arguments and
return sparse integer counters and a list of occupancy masks. Comparisons
with data occur after enumeration. No solver or network service is used.
"""
from collections import Counter
import csv
from itertools import combinations
import json
from math import comb
from pathlib import Path
import time
import search

ROOT = Path(__file__).resolve().parent


def read(key):
    return json.loads((ROOT / (key + '.json')).read_text(encoding="utf-8"))


def rows(name, header=True):
    with (ROOT / (name + '.csv')).open(newline='', encoding='ascii') as f:
        data = csv.reader(f)
        if header:
            next(data)
        return [tuple(map(int, row)) for row in data]


def reflect(s):
    return tuple(s[-1] - x for x in reversed(s))


def canonical(s):
    return min(s, reflect(s))


def robust(s):
    # All n literal deletions, always using the original span.
    need = set(range(1, s[-1]))
    failed = []
    for i in range(len(s)):
        available = {y - x for x, y in combinations(s[:i] + s[i+1:], 2)}
        if not need <= available:
            failed.append(i)
    return not failed


def double(s, omit=False):
    freq = Counter(y - x for x, y in combinations(s, 2))
    return all(freq[d] >= 2 for d in range(1, s[-1]) if not omit or d != 85)


def direct_subsets(n, D):
    """Section 5, below 14. Use only reflection and fixed endpoints."""
    weak, good = set(), set()
    for inside in combinations(range(1, D), n - 2):
        s = (0, *inside, D)
        if s != canonical(s):
            continue
        if double(s):
            weak.add(s)
        if robust(s):
            good.add(s)
    assert good <= weak
    return weak, good


def ceiling(n):
    # Increasing tests, both exact. Termination follows from the pair bound.
    D = 2
    while 2 * D - 1 <= comb(n, 2) and 80 * (2 * D - 1) < 33 * n * n:
        D += 1
    return D - 1


def general(call, n, D, omit=False, mode=1):
    """A complete scan at one span, preserving boundary order and ties."""
    log, raw, good = [], [], set()
    for (L, R), args in search.boundaries(n, D, omit, mode):
        stats, masks = call('scan', args)
        assert set(stats) <= {0, 1} and stats[0] >= 1, (L, R, stats)
        solutions = [search.coordinates(mask) for mask in masks]
        assert stats.get(1, 0) >= len(solutions)
        passed = 0
        for s in solutions:
            assert len(s) == n and s[0] == 0 and s[-1] == D and double(s, omit)
            assert not omit or (sum(x + 85 in s for x in s) == 1)
            if robust(s):
                passed += 1
                good.add(canonical(s))
        raw.extend(solutions)
        log.append((L, R, stats[0], stats.get(1, 0), len(solutions), passed))
    assert len(raw) == len(set(raw))
    return log, raw, good


def layer_csv(n, D, stats):
    lines = ['depth,remaining,entered,lag_cut,pair_cut,failed,emitted']
    accounted = set()
    for j in range(1, (D + 3)//2):
        for r in range(n-1):
            start = 5 * (21 * j + r)
            cells = [stats.get(start + i, 0) for i in range(5)]
            if any(cells):
                lines.append(','.join(map(str, [j, r, *cells])))
                accounted.update(range(start, start+5))
    assert set(stats) <= accounted
    return '\n'.join(lines) + '\n'


def layered(call, n, D, omit=False, split=False, observer=None):
    """Unsymmetrized traversal. A split permits checkpointing each depth-7 subtree."""
    args = search.initial(n, D, omit)
    if split:
        early, hits, pending = search.direct('walk', args, split=7)
        stats = Counter(early)
        assert len(pending) == (43 if omit else 489)
        for part in pending:
            counts, masks = call('walk', part)
            stats.update(counts)
            hits.extend(masks)
    elif observer is not None:
        stats, hits = search.direct('walk', args, observer=observer)
    else:
        stats, hits = call('walk', args)
    return layer_csv(n, D, stats), [search.coordinates(m) for m in hits]


def compare_rows(log, raw, key):
    if key == 'omit85':
        assert [(a,b,x,w) for a,b,x,_,w,_ in log] == rows(key)
    else:
        assert log == rows(key, header=False), key
    assert raw == list(map(tuple, read("layouts")[key])), key


def verify_layer(call, omit):
    key = 'layers85' if omit else 'layers'
    ledger, hits = layered(call, 22, 87, omit, split=True)
    assert ledger.encode('ascii') == (ROOT / (key+'.csv')).read_bytes()
    assert hits == list(map(tuple, read('layouts')[key]))
    assert len(hits) == len(set(hits)) == (2 if omit else 30)
    assert all(not robust(s) for s in hits)
    print(key, 'exact rows', len(ledger.splitlines())-1, 'oriented', len(hits), 'robust 0', flush=True)
    return set(hits)


def schedule():
    """Analytic upper range and its recorded results, also checked independently below."""
    strong, weak = read('robust'), read('double')
    cases = []
    assert len(strong) == len(weak) == 19
    for n, a, b in zip(range(4,23), strong, weak, strict=True):
        assert a['n'] == b['n'] == n and n-1 <= a['D'] <= b['D'] <= ceiling(n)
        for data in (a, b):
            assert data['R'] == data['D'] - 1 and data['representatives']
            want = [[n,d-1,d,len(data['representatives']) if d==data['D'] else 0]
                    for d in range(ceiling(n), data['D']-1, -1)]
            assert data['queries'] == want
            reps = list(map(tuple,data['representatives']))
            assert len(reps) == len(set(reps)) and all(s == canonical(s) for s in reps)
            for s in reps:
                assert len(s) == n and s == tuple(sorted(set(s))) and s[0] == 0 and s[-1] == data['D']
                assert double(s)
                if data is a:
                    assert robust(s)
            if data is b:
                damage = []
                for s in reps:
                    gaps = []
                    for x in s:
                        diffs = {abs(v-u) for u, v in combinations(set(s)-{x}, 2)}
                        lost = sorted(set(range(1, s[-1])) - diffs)
                        if lost:
                            gaps.append([x, lost])
                    damage.append(gaps)
                assert damage == b['violations']
        cases.extend((n,d) for d in range(ceiling(n), a['D']-1, -1))
    assert len(cases) == len(set(cases)) == 108 and sum(d<14 for _,d in cases)==9
    assert (22,87) not in cases
    assert [r[:2] for r in rows('upper')] == [(22,87)]+[p for p in cases if p[1]>=14]
    return cases


def complete(call):
    """Actual runs. Discover each maximum by descent, never stop at a weak hit."""
    start = time.monotonic()
    expected = schedule()
    counts = {(n,d):(w,s) for n,d,w,s in rows('upper')}
    assert len(counts)==100
    print('Running both exact-87 traversals', flush=True)
    log, raw, good = general(call, 22, 87)
    compare_rows(log, raw, 'scan87')
    assert not good and counts[22,87] == (len(raw),len(good)) == (15,0)
    assert {canonical(s) for s in raw} == {tuple(o['marks']) for o in read('gap')['relaxed']}
    print('scan87', len(log), 'blocks', sum(r[2] for r in log), 'visits, 15 hits, 0 robust', flush=True)
    both = set(raw) | set(map(reflect, raw))
    hits = verify_layer(call, False)
    assert both == hits
    print('Running both restricted traversals', flush=True)
    log, raw, good = general(call, 22, 87, omit=True)
    compare_rows(log, raw, 'omit85')
    assert len(log)==24 and len(raw)==1 and not good
    print('omit85',len(log),'blocks',sum(r[2] for r in log),'visits, 1 hit, 0 robust',flush=True)
    both = set(raw) | set(map(reflect, raw))
    hits = verify_layer(call, True)
    assert both == hits
    executed = []
    for n in range(4,23):
        a,b = read('robust')[n-4],read('double')[n-4]
        first_weak = None
        for D in range(ceiling(n), n-2, -1):
            executed.append((n,D))
            if D < 14:
                weak, good = direct_subsets(n,D)
                visits, hits = None, len(weak)
            else:
                log, raw, good = general(call,n,D)
                weak = set(map(canonical,raw))
                visits, hits = sum(row[2] for row in log), len(raw)
                if (n,D)==(22,88):
                    compare_rows(log, raw, 'scan88')
                assert counts[n,D] == (hits,len(good)), (n,D)
            print('upper', n, D, 'visits', visits, 'hits', hits, 'robust classes', len(good), flush=True)
            if weak and first_weak is None:
                first_weak = D
                assert D == b['D'] and weak == set(map(tuple,b['representatives']))
            if good:
                assert D == a['D'] and good == set(map(tuple,a['representatives']))
                break
        else:
            raise AssertionError(('No feasible length',n))
        assert first_weak == b['D']
    assert executed == expected
    print('Exact agreement on 108 upper cases, both 87 searches and both restricted searches.')
    print('Elapsed seconds in full replay', round(time.monotonic()-start,2))
