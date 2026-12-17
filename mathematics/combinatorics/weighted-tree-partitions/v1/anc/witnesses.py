"""Reconstruct the physical witnesses in Section 5 with the exact input.

Use python3 -E -B anc/verify.py --witnesses Balerma.inp. That command
checks the source inventory and input first, then displays the computed
positions. Only aggregate logs and fingerprints are stored in the archive.

For each individual branch, compare raw disconnection from all four
sources to descendants in the contracted tree. For joint tests keep the
whole graph. Neither test emulates hydraulics.
"""
from collections import Counter, defaultdict
from decimal import Decimal
from functools import lru_cache, reduce
from itertools import combinations, product
from math import comb, prod
from operator import or_
from pathlib import Path
import hashlib
import json
import os
import sys

import baselines
import benchmark
import independent
import joint
import quick
import ties
import zones


def fingerprint(obj):
    s=json.dumps(obj,sort_keys=True,separators=(",",":"))
    return hashlib.sha256(s.encode()).hexdigest()


def check(path):
    # The input is pinned even when this module is used without the driver.
    assert Path(path).resolve()==benchmark.INPUT.resolve()
    E,w,S=benchmark.read(path)
    data=Path(path).read_bytes()
    inp=hashlib.sha256(data).hexdigest()
    blob=hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
    assert (len(data),inp,blob)==(135732,benchmark.DIGEST,"bb79ba9ec790a61ec3d158585f9be154f75b9ee4")
    detail={"input_sha256":inp,"input_git_blob":blob}

    # Read labels independently of the numeric indices in benchmark.read.
    sections=defaultdict(list)
    heading=None
    for line in data.decode("latin1").splitlines():
        row=line.partition(";")[0].split()
        if not row:
            continue
        if row[0].startswith("["):
            heading=row[0]
        else:
            sections[heading].append(row)
    source={r[0] for r in sections["[RESERVOIRS]"]}
    positive={r[0] for r in sections["[DEMANDS]"] if Decimal(r[1])>0}
    ordered=[r[0] for key in ("[JUNCTIONS]","[RESERVOIRS]") for r in sections[key]]
    pipes={r[0]:(r[1],r[2]) for r in sections["[PIPES]"]}
    labels=list(pipes)
    all_physical=set(ordered)
    assert (len(positive),len(source),len(ordered),len(all_physical),len(labels))==(442,4,447,447,454)
    adj=defaultdict(list)
    for e,(u,v) in pipes.items():
        adj[u].append((e,v))
        adj[v].append((e,u))

    def reach(start,removed):
        seen=set(start)
        queue=list(start)
        for vertex in queue:
            for edge,u in adj[vertex]:
                if edge not in removed and u not in seen:
                    queue.append(u)
                    seen.add(u)
        return frozenset(seen)


    def partition(removed):
        # All actual supplies are interchangeable only via the virtual links.
        supply=reach(source,removed)
        blocks={supply}
        todo=all_physical.difference(supply)
        while todo:
            C=reach([next(iter(todo))],removed)
            assert C<=todo
            blocks.add(C)
            todo.difference_update(C)
        return frozenset(blocks)


    assert reach([ordered[0]],set())==all_physical
    direct={e:frozenset(positive-reach(source,{e})) for e in labels}
    tests={e:group for e,group in direct.items() if group}
    inverse={group:e for e,group in tests.items()}
    assert len(tests)==len(inverse)==292
    print("Input bytes, SHA-256, Git blob",len(data),inp,blob)

    # Map each original junction to a block using the low-link result.
    assert [(ordered[a],ordered[b]) for a,b in E]==list(pipes.values())
    assert {ordered[i] for i in S}==source
    assert {ordered[i] for i,x in enumerate(w) if x}==positive
    G=benchmark.graph(448,E+[(447,s) for s in S])
    cut=benchmark.lowlink(G,447)
    assert cut=={i for i,e in enumerate(labels) if e in tests}
    block,m=benchmark.components(G,cut)
    p,weights,inc=benchmark.tree()
    assert set(inc[1:])==cut and m==len(p)==293
    rep=[block[447]]
    for v in range(1,len(p)):
        ends={block[i] for i in E[inc[v]]}
        ends.remove(rep[p[v]])
        child,=ends
        rep.append(child)
    assert len(set(rep))==293
    verts=[{ordered[i] for i in range(447) if block[i]==c} for c in rep]
    assert set(map(frozenset,verts))==partition(set(tests))
    assert [len(z&positive) for z in verts]==weights
    groups=[z&positive for z in verts]
    for i in reversed(range(1,293)):
        groups[p[i]].update(groups[i])
    via_tree={labels[inc[v]]:frozenset(groups[v]) for v in range(1,293)}
    assert all(direct[e]==via_tree.get(e,frozenset()) for e in labels)
    assert len(groups[0])==442
    detail["all_454_descendants_sha256"]=fingerprint({e:sorted(direct[e]) for e in labels})
    detail["all_293_blocks_sha256"]=fingerprint(sorted(sorted(g) for g in verts))
    print("PASS 454 full demand sets match all descendants, 292 nonempty, 162 empty. All 293 full labeled blocks match.")

    # Joint contact witnesses. Compare all physical vertex identities, including zero loads.
    def read_joint():
        designs=joint.find(E,w,G)
        expected=quick.data()["examples"]
        detail["joint"]=[]
        for F,target in zip(designs,expected,strict=True):
            M={labels[i] for i in F}
            intact=partition(M)
            own={u:b for b in intact for u in b}
            by_id={e:sorted(len(own[u]&positive) for u in pipes[e]) for e in sorted(M)}
            contacts=sorted(by_id.values())
            assert contacts==target["contacts"]
            assert len(own[next(iter(source))]&positive)==target["supply"]
            records=[]
            for tags,mass,live in joint.restore(G,w,F):
                assert live<=F
                removed={labels[i] for i in live}
                got=partition(removed)
                claimed=frozenset(frozenset(ordered[i] for i in range(447) if tags[i]==g)
                                  for g in range(len(mass)))
                assert claimed==got
                assert all(len(positive & {ordered[i] for i in range(447) if tags[i]==g})==mass[g]
                           for g in range(len(mass)))
                assert {tags[ordered.index(s)] for s in source}=={tags[-1]}
                missing=M-removed
                if missing:
                    lost,=missing
                    x,y=(own[v] for v in pipes[lost])
                    assert x!=y and got==(intact-{x,y})|{x|y}
                else:
                    lost=None
                    assert got==intact
                records.append(dict(lost=lost,mass=sorted(mass),supply_mass=mass[tags[-1]],
                                    all_nodes_sha256=fingerprint(sorted(sorted(g) for g in got))))
            assert records[0]["lost"] is None
            assert len(records)==len(M)+1 and {z["lost"] for z in records}==M|{None}
            assert [max(records[0]["mass"]),max(max(z["mass"]) for z in records)]==target["scores"]
            detail["joint"].append(dict(pipe_ids=sorted(M),contacts=contacts,
                                        contact_by_pipe=by_id,scenarios=records))
            print("PASS",len(F),"meter IDs, exact physical component labels, contacts and all",len(records),"scenarios")
    read_joint()


    # A concrete set attaining every row in the paper's branch certificate.
    # Sort ties by original input position, matching the printed construction.
    def verify_groups(F):
        # Physical reachability and splitting by contracted descendants.
        actual=frozenset(z&positive for z in partition(F) if z&positive)
        groups=[frozenset(positive)]
        for e in F:
            t=via_tree[e]
            groups=[v for u in groups for v in (u&t,u-t) if v]
        assert actual==frozenset(groups)
        return max(map(len,actual))

    def branch_witnesses():
        detail["branches"]=[]
        sub=zones.masses(p,weights)
        children=zones.children_of(p)
        tops=sorted(children[0],key=lambda v:(-sub[v],inc[v]))
        big=[max(children[v],key=sub.__getitem__) for v in tops[:2]]
        cert=quick.data()
        assert [sub[v] for v in big]==cert["largest_children"]
        assert [sub[v] for v in tops[:11]]==cert["largest_branches"]
        for k in (3,5,9,10):
            for f,target in zip(([0] if k==3 else [0,2]),cert["efficient"][str(k)],strict=True):
                F={labels[inc[v]] for v in tops[:k-f]+big[:f]}
                assert len(F)==k
                N=verify_groups(F)
                losses={e:verify_groups(F-{e}) for e in sorted(F)}
                assert [N,max(losses.values())]==target
                detail["branches"].append(dict(pipe_ids=sorted(F),scores=target,losses=losses))
            print("Branch witnesses verified",k,cert["efficient"][str(k)])

    branch_witnesses()

    def by_node_mask(mask):
        return frozenset(labels[inc[v]] for v in zones.cutset(mask))


    # Evaluate coverage directly on physical labels. The all-zero class dominates.
    names=sorted(positive)
    bits={v:1<<j for j,v in enumerate(names)}
    cols={e:sum(bits[v] for v in z) for e,z in tests.items()}
    union=lambda F:reduce(or_,(cols[e] for e in F),0)
    assert max(z.bit_count() for z in cols.values())==64<442-union(cols).bit_count()==120
    places=frozenset(tests)

    @lru_cache(None)
    def rank(F):
        normal=442-union(F).bit_count()
        return max([normal]+[442-union(F-{e}).bit_count() for e in F]),normal


    def best(seq):
        opts={F:rank(F) for F in seq}
        value=min(opts.values())
        return value,sorted((s for s,v in opts.items() if v==value),key=sorted)


    def check_greedy():
        _,_,best_next,swap,_=baselines.models()
        coverage={frozenset()}
        selected=[]
        previous=frozenset()
        for k,states in baselines.greedy_layers(best_next,"R"):
            coverage={z for F in coverage for z in best(F|{e} for e in places-F)[1]}
            assert set(map(by_node_mask,states))==coverage
            if k<=5:
                assert len(coverage)==1
                current,=coverage
                new,=current-previous
                selected.append(tests[new])
                previous=current
            if k==5:
                base=previous
                assert list(map(len,selected))==[64,63,58,54,17]
                assert selected[1]<selected[0] and selected[3]<selected[2]
                print("Unique first five additions by subtree weight",list(map(len,selected)))
                third,=(tests[e] for e in base if len(tests[e])==17)
                eleven,=(e for e in places if len(tests[e])==11 and not any(tests[e]<a for a in inverse))
                assert rank(base|{eleven})==(309,292)
                for e in places:
                    if tests[e]<third:
                        c=len(tests[e])
                        assert rank(base|{e})==(303+max(4,17-c),303)
            if k==6:
                assert all(base<F and len(F)==6 for F in coverage)
                added=[tests[next(iter(F-base))] for F in coverage]
                assert all(z<third for z in added)
                assert sorted(map(len,added))==[13,15,16]
                assert {rank(F) for F in coverage}=={(307,303)}
                print("Sixth additions inside 17:",sorted(map(len,added)),"(N,R) = (303,307)")
            if k>=7:
                prefix=[6,9,10,11][10-k:]
                # Remove the internal cut in the third branch before comparing sizes.
                for F in coverage:
                    added=[len(tests[e]) for e in F-base if not tests[e]<third]
                    assert sorted(added)==prefix
                    assert all(not any(tests[e]<a for a in inverse)
                               for e in F-base if not tests[e]<third)
        second=independent.check()
        assert coverage==second and len(coverage)==12
        print("All 12 physical greedy sets agree by identity.")
        coded={by_node_mask(m):m for m in states}
        sixes={e for e in places if len(tests[e])==6 and not any(tests[e]<a for a in inverse)}
        assert len(sixes)==4
        exchanges=set()
        stats=[]
        for F in sorted(coverage,key=sorted):
            choices={F-{e}|{u} for e in F for u in places-F}
            assert len(choices)==2820
            value,optimal=best(choices)
            assert value==(278,261)
            internal,=(e for e in F if tests[e]<third)
            assert {F-{internal}|{e} for e in sixes-F}==set(optimal)
            assert set(map(by_node_mask,swap(coded[F],-1)))==set(optimal)
            exchanges.update(optimal)
            stats.append(dict(pipes=sorted(F),best_rank_R_N=value,
                              best_moves=sorted([sorted(F-z)[0],sorted(z-F)[0]] for z in optimal)))
        detail["greedy"]=stats
        assert len(exchanges)==6
        print("PASS 12 x 2820 swaps and 6 distinct best physical outcomes.")
        normal,=(frozenset(d["pipe_ids"]) for d in detail["branches"] if d["scores"]==[249,313])
        neighbours={normal-{e}|{u} for e in normal for u in places-normal}
        assert len(neighbours)==2820
        assert best(neighbours)[0]==(313,250)>rank(normal)==(313,249)
        print("PASS no improving exchange from (249,313) among 2820 neighbours.")
        return exchanges


    exchanges=check_greedy()

    def check_floating():
        saved=baselines.floating(rules=("R",),budgets=(10,))
        computed={by_node_mask(m) for m in saved["R",10]}
        assert computed==exchanges
        # Store every tied transition, indexed by path and by original pipe label.
        # An addition is followed by all strictly beneficial smaller-size returns.
        traces={}
        def explore(F,history,trace,undo):
            assert len(history)==len(F)+1 and history[-1]==rank(F)
            if undo and len(F)>2:
                val,prev=best(F-{x} for x in F)
                if val<history[-2]:
                    for z in prev:
                        e,=F-z
                        step=("drop",e,*val)
                        explore(z,history[:-2]+(val,),trace+(step,),True)
                    return
            if len(F)==10:
                traces.setdefault(F,set()).add(trace)
            else:
                val,opts=best(F|{x} for x in places-F)
                for z in opts:
                    e,=z-F
                    step=("add",e,*val)
                    explore(z,history+(val,),trace+(step,),True)
        start=frozenset()
        explore(start,(rank(start),),(),False)
        assert set(traces)==computed
        assert len(traces)==6 and sum(map(len,traces.values()))==36
        assert {len(t) for paths in traces.values() for t in paths}=={12}
        detail["floating_step_columns"]=["operation","pipe_id","R","N"]
        detail["floating"]=[dict(terminal=sorted(F),paths=sorted(traces[F])) for F in sorted(traces,key=sorted)]
        print("PASS exact match of 6 physical floating terminals, tied paths",sum(map(len,traces.values())),
             "distinct lengths",sorted({len(t) for paths in traces.values() for t in paths}))
        print("One objective trajectory",[(s[0],s[2],s[3]) for s in detail["floating"][0]["paths"][0]])


    check_floating()

    def check_all_ties():
        from_product={frozenset(inverse[v] for v in m) for m in ties.count(path)}
        assert len(from_product)==1344

        branches=sorted((e for e in places if not any(tests[e]<v for v in inverse)),
                        key=lambda e:(-len(tests[e]),e))
        b=[len(tests[e]) for e in branches]
        assert b[:11]==[64,58,17,11,10,9,6,6,6,6,5]
        under=[[v for v in places if tests[v]<tests[top]] for top in branches]
        assert all(tests[u].difference(*(tests[v] for v in group)) for u,group in zip(branches,under))
        sub=[sorted((len(tests[v]) for v in group),reverse=True) for group in under[:4]]
        detail["proper_subtest_sizes_top_four"]=sub
        for i,seq in enumerate(sub):
            print("Branch",b[i],"proper test histogram",sorted(Counter(seq).items()))
        recovered=set()
        for f in (2,3):
            fixed=set(branches[:6])-{branches[f]}
            for q in range(b[f+1],b[f]+1):
                main=[e for e in [branches[f]]+under[f] if len(tests[e])==q]
                second=[[e for e in under[i] if len(tests[e])>=b[i]-q] for i in range(f)]
                ways=[comb(4,4-f),len(main),*map(len,second)]
                old=len(recovered)
                for light,single,*others in product(combinations(branches[6:10],4-f),main,*second):
                    F=frozenset(fixed.union(light,{single},others))
                    assert len(F)==10 and F not in recovered and rank(F)==(278,278-q)
                    recovered.add(F)
                made=len(recovered)-old
                assert made==prod(ways)
        assert from_product==recovered
        bins=Counter()
        entries=[]
        erasures=0
        for F in sorted(recovered,key=sorted):
            ids=sorted(F)
            intact=verify_groups(F)
            vector=[verify_groups(F-{e}) for e in ids]
            assert max(vector)==278 and (278,intact)==rank(F)
            erasures+=len(vector)
            entries.append((ids,intact,vector))
            bins[intact]+=1
        assert erasures==13440 and bins=={261:126,262:126,263:126,265:126,267:420,268:420}
        detail["identity_loss_vectors_sha256"]=fingerprint(entries)
        detail["N_counts_at_R_278"]=dict(sorted(bins.items()))
        print("PASS exact underlying pipe sets for all",len(recovered),"placements. Physical BFS against tree signatures for",
             erasures,"losses and every intact placement.")


    check_all_ties()

    rank.cache_clear()
    return detail


def show(detail):
    print("Computed PIPES identifiers on the supplied input")
    for d in detail["branches"]:
        print("Branch",len(d["pipe_ids"]),"(N,R)",d["scores"],"| pipe ID -> maximum if lost",d["losses"])
    for d in detail["joint"]:
        print("Joint",len(d["pipe_ids"]),"| pipe ID -> endpoint block weights",d["contact_by_pipe"])
        for row in d["scenarios"]:
            print("  missing",row["lost"],"block sizes",row["mass"],"supply",row["supply_mass"])
    for row in detail["greedy"]:
        print("Greedy",row["pipes"],"best [out,in] swaps",row["best_moves"])
    for row in detail["floating"]:
        print("Floating endpoint",row["terminal"],"paths",len(row["paths"]))
        for path in row["paths"]:
            print("  operations [sign, pipe, R, N]", " ".join(
                f"{'+' if op=='add' else '-'}{edge}({R},{N})" for op,edge,R,N in path))


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    detail=check(Path(os.environ["BALERMA_INP"]))
    print("Reconstruction SHA-256",fingerprint(detail))
    if sys.argv[1:]==["--show"]:
        print("--- computed witnesses ---")
        show(detail)
