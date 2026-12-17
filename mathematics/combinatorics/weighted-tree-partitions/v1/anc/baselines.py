"""Independent reference strategies. Only aggregate outputs are reported."""
from collections import Counter
from functools import lru_cache
from benchmark import tree, raw_masks, raw_score
from zones import masses, cutset, literal

def separation_bits(S):
    """Bit i(i-1)/2+j corresponds to unordered outlets i>j."""
    events=list(cutset(S))
    def separated(mask):
        bits=0
        below=0
        for i,u in enumerate(events):
            present=(mask>>u)&1
            targets=below ^ (((1<<i)-1) if present else 0)
            bits|=targets<<(i*(i-1)//2)
            below|=present<<i
        return bits
    return separated,(1<<(len(events)*(len(events)-1)//2))-1

def models():
    p,w,edges=tree()
    full,allsets=raw_masks()
    sep,universe=separation_bits(full)
    sizes=masses(p,w)
    order=sorted(range(1,len(w)),key=lambda v:(-sizes[v],edges[v]))
    # No ties in parent/child inclusion because this instance has no empty block.
    assert min(w)>0
    anc=[0]
    for v in range(1,len(w)):
        anc.append((anc[p[v]]|1<<p[v])&~1)
    bits={v:sep(allsets[edges[v]]) for v in order}
    assert all(bits[v].bit_count()==sizes[v]*(sum(w)-sizes[v]) for v in order)
    def score(m):
        nodes=list(cutset(m))
        q={a:((anc[a]&m).bit_length()-1 if anc[a]&m else 0) for a in nodes}
        counts={0:sizes[0]}
        for v in nodes: counts[v]=sizes[v]
        for v in nodes: counts[q[v]]-=sizes[v]
        norm=max(counts.values())
        return norm,max([norm]+[counts[v]+counts[q[v]] for v in nodes])
    def validate(m):
        val=score(m)
        assert val==literal(p,w,m)==raw_score(full,allsets,[edges[v] for v in cutset(m)])
        return val
    def best_next(m,rule):
        if type(rule)==int:
            # At-least-j coverage bit vectors, capped at rule.
            levels=[universe]+[0]*rule
            for v in cutset(m):
                for i in reversed(range(1,rule+1)):
                    levels[i]|=levels[i-1]&bits[v]
            eligible=universe^levels[rule]
            def key(v):return -(bits[v]&eligible).bit_count()
        else:
            def key(v):
                a,b=score(m|1<<v)
                return (a,b) if rule=='N' else (b,a)
        scores=[(key(v),v) for v in order if not (m>>v)&1]
        best=min(z for z,v in scores)
        return [v for z,v in scores if z==best]
    def swap(m,reverse):
        start=score(m)[::reverse]
        best=start
        options=set()
        for v in cutset(m):
            for u in order:
                if m & (1<<u):continue
                other=m ^ (1<<v) ^ (1<<u)
                val=score(other)[::reverse]
                if val<best:
                    best=val
                    options={other}
                elif val==best and best<start:
                    options.add(other)
        return options
    return score,validate,best_next,swap,order

def greedy_layers(best_next,rule):
    """Keep distinct sets after each tied best addition."""
    current={0}
    for k in range(1,11):
        current={m | (1<<v) for m in current for v in best_next(m,rule)}
        yield k,current

def explore(all_swaps=False):
    score,validate,best_next,swap,order=models()
    # Enumerate distinct designs resulting from every greedy tie, merging equal prefixes.
    for rule in ('N','R',1,2,3):
        first=0
        for k,current in greedy_layers(best_next,rule):
            first|=1<<best_next(first,rule)[0]
            assert first in current
            if k not in (3,5,10): continue
            h=Counter(validate(m) for m in current)
            print('rule',rule,'k',k,'prefixes',len(current),'first',score(first),'all',sorted(h.items()),flush=True)
            if rule=='N':assert score(first)=={3:(303,367),5:(282,346),10:(249,313)}[k]
            if rule=='R':assert score(first)=={3:(320,378),5:(303,320),10:(267,278)}[k]
            if not all_swaps: continue
            if rule=='R' and k==10:
                assert len(current)==12
                assert all({score(u) for u in swap(m,-1)}=={(261,278)} for m in current)
                print('  all twelve admit a single exchange to the optimum')

            for direction in (1,-1):
                @lru_cache(None)
                def ends(m):
                    opts=swap(m,direction)
                    if not opts:return frozenset((m,))
                    return frozenset().union(*(ends(j) for j in opts))
                terminals=set().union(*(ends(j) for j in current))
                print('  best improving swap',('N' if direction==1 else 'R'),
                      'distinct terminals',len(terminals),'scores',sorted(Counter(validate(j) for j in terminals).items()),flush=True)
                ends.cache_clear()

def floating(rules=('N','R'),budgets=(3,5,10)):
    # Soldevila et al. Alg. 1 with n_c=n_s, both argmins over all eligible
    # positions, objective replaced by our two lexicographic criteria.
    score,validate,best_next,swap,order=models()
    terminals={}
    for rule in rules:
        def cost(mask):
            a,b=score(mask)
            return (a,b) if rule=='N' else (b,a)
        @lru_cache(None)
        def backward(m,h):
            k=m.bit_count()
            if k>2:
                removal=[(cost(m^(1<<v)),m^(1<<v)) for v in cutset(m)]
                best=min(z for z,t in removal)
                if best<h[k-1]:
                    return frozenset().union(*(backward(t,h[:k-1]+(best,)) for z,t in removal if z==best))
            return frozenset(((m,h),))
        for K in budgets:
            # Histories below current cardinality suffice, future additions overwrite higher entries.
            todo=[(0,(cost(0),))]
            seen=set()
            out=set()
            while todo:
                m,h=todo.pop()
                if (m,h) in seen:continue
                seen.add((m,h))
                if m.bit_count()==K:
                    out.add(m)
                else:
                    for v in best_next(m,rule):
                        t=m|1<<v
                        todo.extend(backward(t,h+(cost(t),)))
            terminals[rule,K]=out
            print('floating',rule,K,sorted(Counter(validate(j) for j in out).items()))
        backward.cache_clear()
    return terminals

if __name__=='__main__':
    explore(True)
    floating()
