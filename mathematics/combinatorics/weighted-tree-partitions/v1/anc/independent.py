"""Reconstruct the branch lower certificate from the raw file by a second route.
No use of the lowlink routine, quotient builder, margin table or component helper.
"""
import hashlib
from pathlib import Path
from collections import defaultdict
import os
from quick import data

def check():
    raw=Path(os.environ['BALERMA_INP']).read_bytes()
    assert hashlib.sha256(raw).hexdigest()=='f18248aa7b1deff7646018a1081fcb98554e634dd9135259c86518f4eac99743'
    def read(sec):
        part=raw.decode('latin1').split('['+sec+']',1)[1].split('[',1)[0]
        return [s.split() for s in part.splitlines() if s.strip()]
    supply={r[0] for r in read('RESERVOIRS')}
    pts={v for v,x in read('DEMANDS') if float(x)>0}
    assert len(pts)==442 and len(supply)==4
    def rep(v):return '#' if v in supply else v
    E={r[0]:(rep(r[1]),rep(r[2])) for r in read('PIPES')}
    adj=defaultdict(list)
    for i,(u,v) in E.items():
        adj[u].append((i,v))
        adj[v].append((i,u))
    def reach(block, start='#', core=None):
        queue={start}
        seen=set()
        while queue:
            u=queue.pop()
            seen.add(u)
            queue.update(x for e,x in adj[u] if e not in block and x not in seen and (core is None or e in core))
        return seen
    allnodes=set(adj)
    assert reach(set())==allnodes and len(E)==454
    shadows={e:allnodes-reach({e}) for e in E}
    eligible={e for e,z in shadows.items() if z}
    assert len(eligible)==292
    # Maximal nested disconnections, without invoking any tree partition implementation.
    branches=[z for z in shadows.values() if z and not any(z<b for b in shadows.values())]
    assert len(branches)==68 and sum(map(len,branches))==len(set.union(*branches))
    assert sorted([len(pts&z) for z in branches],reverse=True)[:11]==[64,58,17,11,10,9,6,6,6,6,5]
    assert len(pts-set.union(*branches))==120
    b=sorted(branches,key=lambda z:len(pts&z),reverse=True)
    report=data()
    assert len(pts)==report['total']
    assert [len(z&pts) for z in b[:11]]==report['largest_branches']
    for z,big,expected in zip(b,report['largest_children'],[[63],[54,3]]):
        below=[x for x in shadows.values() if x and x<z]
        children=[x for x in below if not any(x<y for y in below)]
        sizes=sorted((len(t&pts) for t in children),reverse=True)
        assert sizes==expected and sizes[0]==big
    print('Independent source-reachability reconstruction agrees on mass, top branches and children.')

    # Independently re-evaluate all the failure-first greedy steps from demand sets.
    # Bit sets index positive hypotheses. A tuple position is a selected edge.
    index={v:i for i,v in enumerate(sorted(pts))}
    tests=[sum(1<<index[v] for v in x&pts) for x in shadows.values() if x]
    assert len(set(tests))==len(tests)==292 and 0 not in tests
    def objective(taken):
        # Split actual hypothesis masks, then inspect every one-coordinate collapse.
        groups={0:(1<<len(index))-1}
        for j,i in enumerate(taken):
            result={}
            for key,mask in groups.items():
                m=mask&tests[i]
                if m:result[key|1<<j]=m
                if m!=mask:result[key]=mask^m
            groups=result
        counts={key:mask.bit_count() for key,mask in groups.items()}
        normal=max(counts.values())
        loss=normal
        for key,z in counts.items():
            for j in range(len(taken)):
                if key>>j&1:
                    loss=max(loss,z+counts.get(key^(1<<j),0))
        return loss,normal
    active={frozenset()}
    for k in range(1,11):
        nxt=set()
        for state in active:
            choices={state|{v}:objective(state|{v}) for v in range(len(tests)) if v not in state}
            goal=min(choices.values())
            nxt.update(z for z,s in choices.items() if s==goal)
        active=nxt
    assert len(active)==12 and {objective(m) for m in active}=={(278,267)}
    for m in active:
        assert min(objective((m-{a})|{b}) for a in m for b in range(len(tests))
                   if b not in m)==(278,261)
    print('All 12 failure-first terminal sets and each one-exchange optimum agree.')
    names=[e for e,z in shadows.items() if z]
    return {frozenset(names[i] for i in F) for F in active}

if __name__=='__main__':check()
