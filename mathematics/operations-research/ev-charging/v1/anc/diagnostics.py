"""Exact, synthetic tests for order, peak sensitivity and failed reductions.

The three-slot audit consumes the same instances as checks.three. The forward
allocation is evaluated first. The two alternatives never change its support.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
import random

import checks
import comparison as c
import e01 as e
import independent as v


def validate(jobs, T, rows):
    return v.check_rows(v.parse_jobs(checks.data(jobs), T),
                        checks.pairs(rows), T, "legal")


def priority():
    """Both representations, all 12 schedules, two implementations."""
    count = 0

    def compare(J,T):
        nonlocal count
        answer = c.rules(J,T,retain=True)
        other = list(c.alternatives(v.parse_jobs(checks.data(J),T),T))
        assert len(other) == len(answer["runs"]) == 12
        for (_,_,peak),out,(p,w) in zip(answer["runs"], answer["snapshots"], other):
            assert peak == p and out == w
        count += len(other)
        return answer

    for A in [(1,0),(0,1)]:
        assert compare([e.Job(A,1,1,1),e.Job((0,),1,1,1)],2)["runs"][0][2] == 1
    for A in [(2,1),(1,2)]:
        assert compare([e.Job((0,1,2),8,3,4),e.Job(A,5,1,5)],3)["runs"][0][2] == 5
    rng = random.Random(1602)
    for _ in range(120):
        T = rng.randrange(2,9)
        jobs = []
        for i in range(rng.randint(1,8)):
            A = tuple(rng.sample(range(T),rng.randint(1,T)))
            a = rng.randint(1,6)
            U = rng.randint(a,4*a)
            n = rng.randint(1,len(A))
            jobs.append(e.Job(A,rng.randint(n*a,n*U),a,U))
        rev = [e.Job(j.A[::-1],j.E,j.a,j.U) for j in jobs]
        assert compare(jobs,T) == compare(rev,T)
        assert e.peak(jobs,T) == e.peak(rev,T)
    assert count == 2928
    return count


def grid():
    """The subset condition and a constructive failure on a half-unit grid."""
    stats = Counter()
    for n in range(1,6):
        for p in product(range(6),repeat=n):
            # m=1, r=p/2. Cost in quarter shares.
            cost = sum(max(0,4-a) for a in p)
            valid = all(sum(a for t,a in enumerate(p) if mask>>t&1)>=4*(bin(mask).count("1")-1)
                        for mask in range(1,1<<n))
            assert valid == (cost<=4)
            if valid:
                stats["criterion"] += 1
                stats["boundary"] += int(cost==4)
            else:
                weight = [max(0,31-8*a) for a in p]
                assert sum(weight)>31
                C = [Q(31*w,16*sum(weight)) for w in weight]
                assert sum(C)==Q(31,16)
                assert all(C[t]+Q(a,2)<Q(31,16) for t,a in enumerate(p) if weight[t]>0)
                # If only the bound B_i <= b=2 is specified, take E=a=b
                # on the indicated support. No limiting perturbation is needed.
                C2 = [Q(2*max(0,4-a),cost) for a in p]
                support = tuple(t for t,x in enumerate(C2) if x)
                assert sum(C2)==2 and len(support)>1
                assert all(C2[t]+Q(p[t],2)<2 for t in support)
                assert e.Job(support,2,2,4).B == 2
                stats["obstructed"] += 1
    assert stats == dict(criterion=1451,boundary=620,obstructed=7879)
    return dict(stats)


def examples():
    # Tight prefix. Freezing 3 leaves a mass of 3 that cannot be split or put in one cap.
    x = [Q(3),Q(5,2),Q(1,2)]
    j = e.Job((0,1,2),6,2,3)
    assert e.valid_hull(j,dict(enumerate(x))) and set(e.tail(j,dict(enumerate(x))))=={1,2}
    caps = [x[0],x[1]+2-Q(8,5),x[2]+2-Q(2,5)]
    assert max(caps[1:])<3<4 and all(z>=2 for z in caps)
    assert e.select(j,dict(enumerate(caps)))=={0:2,1:2,2:2}

    # Restricted accounting rejects an optimal direct implementation.
    J = [j,j]
    H,_,rows,_ = e.peak(J,3)
    st = e.forest(J,3,rows)
    assert H==4 and e.loads(rows,3)==[4]*3
    assert st[0]==[{0:2,1:3,2:1},{0:2,1:1,2:3}]
    y,_ = e.certify(J,3,st)
    assert validate(J,3,y)==[4]*3 and c.tree_test(J,3,st,[4]*3) is None

    # Uniform pieces, even with stacking. Ten illegal averages, exact aggregate.
    u = e.Job((0,1,2),7,2,5)
    assert e.valid_hull(u,{0:5,1:1,2:1}) and u.B==Q(7,3)
    z = validate([u]*10,3,[{0:5,1:2},{0:5,2:2}]*5)
    assert z == [50,10,10]
    minimum_outside = 10*(u.f-u.U//u.B)*u.B
    room = z[1]+z[2]+2*u.B*Q(2,3)
    assert minimum_outside==Q(70,3) and room==Q(208,9) and minimum_outside>room

    # Choosing just one coordinate to increase cannot realize this mixture.
    avg = {t:Q(3,2) for t in range(4)}
    j = e.Job(tuple(range(4)),6,2,3)
    assert e.valid_hull(j,avg) and j.k==2 and max(avg.values())<j.a
    for t in range(4):
        assert e.select(j,{**avg,t:j.U}) is None

    # The first slot must stay saturated in a mean-preserving lottery.
    j = e.Job(tuple(range(5)),236,40,160)
    avg = {0:160,1:19,2:19,3:19,4:19}
    assert e.valid_hull(j,avg) and 0<j.E-j.U<2*j.a
    assert j.E-j.U-19==57>j.B==Q(236,5)
    assert max(a-b for a,b in zip(validate([j],5,[{0:156,1:40,2:40}]),avg.values()))==21
    y,_ = checks.audit([j],5,[avg],[Q(1,5)]*5)
    assert y[0][0]<160

    # A fixed planning vector can be easier. A matching obstruction uses a choice of C.
    assert sum(max(0,1-Q(r,2)) for r in [0,0])>1
    for E in [1,Q(1,2),Q(3,4)]:
        j = e.Job((0,1),E,E,1)
        assert e.rational_plan([j],[1,0])["y"] == [{0:E}]
    assert e.rational_plan([], [0], [1])["q"] == [1]
    try:
        e.Job((0,0),1,1,1)
    except ValueError:
        pass
    else:
        raise AssertionError("Repeated availability")
    # A single available slot need not force f=1 or beta=E.
    assert e.Job((0,),6,2,6).f==3 and e.Job((0,),6,2,6).B==2
    pk = c.synthetic()
    assert pk["peak"]=="6" and pk["rounded"]==[["5","3","0"],["1","1","1"]]
    assert pk["tree"]=={"passes":258,"fails":192}
    assert pk["first"][0] == [[0,3],[1,3],[2,1]]
    assert max(validate([e.Job((0,1,2),8,3,8),e.Job((0,1,2),3,1,1)],3,
                        [{0:4,1:4},{0:1,1:1,2:1}]))==5
    return {"priority_schedules":priority(), "profiles":grid(),
            "equal_pieces_deficit":str(minimum_outside-room),"tree_controls":pk["tree"]}


def fills(jobs, state, old, shares):
    """Two capped leveling policies with exactly the same active positions."""
    x,tails,_,parent,order,_,_ = state
    tied,allcaps = list(old),list(old)
    below = {u:(shares[u] if u<3 else 0) for u in order}
    for u in reversed(order):
        if parent[u] is not None:
            below[parent[u]] += below[u]
    for i,j in enumerate(jobs):
        if not tails[i] or len(old[i])<2:
            continue
        caps = dict(x[i])
        for t in tails[i]:
            d = (1-below[3+i]) if t==parent[i+3] else below[t]
            caps[t] = min(j.U,x[i][t]+j.B*(1-d))
        assert e.select(j,caps)==old[i]
        n,rest = len(old[i]),Q(j.E)
        z = {}
        for t in sorted(old[i],key=lambda t:(caps[t],t)):
            val = min(caps[t],rest/n)
            assert j.a<=val<=j.U
            z[t] = val
            rest -= val
            n -= 1
        assert rest==0 and set(old[i])==set(z)
        allcaps[i] = z
        if len({caps[t] for t in old[i]}) == 1:
            tied[i] = z
    return tied,allcaps


def complete():
    stats = Counter()

    def compare(jobs, state, rows, y, d, bg, peak, H, best):
        def height(z):
            return max(b+Q(a,d) for a,b in zip(e.loads(z,3),bg))

        # State and all powers are on the scale d. H, best, peak and bg are unscaled.
        stats["trials"] += 1
        stats["forward"] += int(peak==best)
        stats["max_gap"] += int(best-H==max(j.B for j in jobs)*Q(2,3*d))
        _,q = e.certify(jobs,3,state)
        for label,z in zip(("ties","all"),fills(jobs,state,y,q)):
            b = peak
            if z!=y:
                after = validate(jobs,3,z)
                v.check_increase(v.parse_jobs(checks.data(jobs),3),e.loads(rows,3),after,3,q)
                b = height(z)
            assert best<=b
            stats[label+"_changed"] += int(peak!=b)
            stats[label+"_optimal"] += int(b==best)
            stats[label+"_gains"] += int(peak>best==b)
            stats[label+"_losses"] += int(peak==best<b)
        at_best = c.tree_test(jobs,3,state,[d*(best-b) for b in bg])
        if at_best is not None:
            assert height(at_best)==best
            validate(jobs,3,at_best)
            stats["tree_optimal"] += 1
        else:
            stats["missed_optimal_direct"] += int(peak==best)
        if peak==best:
            at_direct = at_best
        else:
            at_direct = c.tree_test(jobs,3,state,[d*(peak-b) for b in bg])
            if at_direct is not None:
                assert height(at_direct)<=peak
                validate(jobs,3,at_direct)
        stats["missed_at_direct_peak"] += int(at_direct is None)

    report = checks.three(compare)
    print("Sensitivity", json.dumps(dict(stats),sort_keys=True),flush=True)
    assert stats==dict(trials=120558,forward=107573,max_gap=190,
                       ties_changed=1179,ties_optimal=108303,ties_gains=787,ties_losses=57,
                       all_changed=10991,all_optimal=102840,all_gains=801,all_losses=5534,
                       tree_optimal=112271,missed_optimal_direct=9,missed_at_direct_peak=16)
    return report


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    print(json.dumps(examples(),sort_keys=True,indent=2))
