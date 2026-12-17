"""Balerma parser and low-link contraction.
No reliance on coordinates, directions in the file, a hydraulic solver or operating data.
"""
import hashlib
from pathlib import Path
from collections import Counter
from decimal import Decimal
from zones import children_of, masses

import os
INPUT=Path(os.environ.get('BALERMA_INP','Balerma.inp'))
DIGEST='f18248aa7b1deff7646018a1081fcb98554e634dd9135259c86518f4eac99743'

def read(path=INPUT):
    raw=Path(path).read_bytes()
    if len(raw)!=135732 or hashlib.sha256(raw).hexdigest()!=DIGEST:
        raise ValueError('Balerma file mismatch')
    blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
    assert blob=='bb79ba9ec790a61ec3d158585f9be154f75b9ee4'
    data={}
    for line in raw.decode('latin1').splitlines():
        terms=line.partition(';')[0].split()
        if not terms:
            continue
        if terms[0].startswith('['):
            key=terms[0].strip('[]').upper()
            assert key not in data
            data[key]=[]
        else:
            data[key].append(terms)
    assert all(not data[k] for k in ('TANKS','PUMPS','VALVES','EMITTERS','STATUS','PATTERNS','CONTROLS','RULES'))
    ids=[u for u,elev in data['JUNCTIONS']]
    src=[s for s,head in data['RESERVOIRS']]
    nodes={u:i for i,u in enumerate(ids+src)}
    assert len(nodes)==447 and len(ids)==443 and len(src)==4
    demands={u:Decimal(x) for u,x in data['DEMANDS']}
    assert len(data['DEMANDS'])==len(demands)==443 and set(ids)==set(demands)
    assert Counter(demands.values())=={Decimal('0'):1,Decimal('5.55'):442}
    assert ['DEMAND','MULTIPLIER','0.4500'] in data['OPTIONS']
    assert ['UNITS','LPS'] in data['OPTIONS'] and ['DURATION','0:00:00'] in data['TIMES']
    assert len(set(r[0] for r in data['PIPES']))==454
    edges=[(nodes[u],nodes[v]) for line,u,v,l,d,r,m in data['PIPES']]
    assert len(edges)==454 and all(u!=v for u,v in edges)
    return edges,[int(demands[u]>0) for u in ids]+[0]*len(src),[nodes[s] for s in src]

def graph(n,edges):
    adj=[[] for _ in range(n)]
    for i,(u,v) in enumerate(edges):
        adj[u].append((v,i))
        adj[v].append((u,i))
    return adj

def lowlink(adj,root):
    times={}
    low={}
    bridges=set()
    def dfs(u,parentedge):
        times[u]=low[u]=len(times)
        for v,e in adj[u]:
            if e==parentedge:
                continue
            if v in times:
                low[u]=min(low[u],times[v])
            else:
                dfs(v,e)
                low[u]=min(low[u],low[v])
                if low[v]>times[u]:
                    bridges.add(e)
    dfs(root,None)
    assert len(times)==len(adj)
    return bridges

def components(adj,delete):
    label=[-1]*len(adj)
    m=0
    for v in range(len(adj)):
        if label[v]>=0:
            continue
        queue=[v]
        label[v]=m
        for u in queue:
            for a,i in adj[u]:
                if i not in delete and label[a]<0:
                    label[a]=m
                    queue.append(a)
        m+=1
    return label,m

def tree(report=False):
    edges,w,sources=read()
    n=len(w)
    physical=lowlink(graph(n,edges),sources[0])
    augmented=edges+[(n,u) for u in sources]
    adj=graph(n+1,augmented)
    allowed=lowlink(adj,n) & set(range(len(edges)))
    label,m=components(adj,allowed)
    block=[0]*m
    for u,a in enumerate(w):
        block[label[u]]+=a
    skeleton=[[] for _ in range(m)]
    for i in sorted(allowed):
        x,y=edges[i]
        a,b=label[x],label[y]
        assert a!=b
        skeleton[a].append((b,i))
        skeleton[b].append((a,i))
    order=[label[n]]
    idx={order[0]:0}
    p=[-1]
    incoming=[None]
    for a in order:
        for b,e in skeleton[a]:
            if b not in idx:
                idx[b]=len(order)
                p.append(idx[a])
                order.append(b)
                incoming.append(e)
    w2=[block[i] for i in order]
    assert len(order)==len(allowed)+1==m
    subtree=masses(p,w2)
    assert min(subtree)>0
    assert (m,w2[0],sum(w2))==(293,120,442)
    if report:
        c=children_of(p)
        print('physical V E cycle_rank reservoirs positive demand',n,len(edges),len(edges)-n+1,len(sources),sum(w))
        print('augmented V E cycle_rank',n+1,len(augmented),len(augmented)-n)
        print('physical bridges / eligible / removed by source condition',len(physical),len(allowed),len(physical-allowed))
        print('blocks',m,'root weight',w2[0],'weights histogram',sorted(Counter(w2).items()))
        print('branches',len(c[0]),'weights',sorted((subtree[v] for v in c[0]),reverse=True))
        print('two largest branches and immediate subbranch weights',
              sorted([(subtree[v],sorted([subtree[i] for i in c[v]],reverse=True)) for v in c[0]],reverse=True)[:2])
    return p,w2,incoming

def raw_masks():
    """For every physical bridge, test disconnection from ALL sources without augmenting."""
    edges,w,sources=read()
    adj=graph(len(w),edges)
    full=sum(x<<u for u,x in enumerate(w))
    sets={}
    for e in range(len(edges)):
        seen=set(sources)
        queue=list(sources)
        for u in queue:
            for v,j in adj[u]:
                if j!=e and v not in seen:
                    queue.append(v)
                    seen.add(v)
        missing=full & ~sum(1<<v for v in seen)
        if missing:
            sets[e]=missing
    return full,sets

def raw_score(full,sets,edges):
    groups={0:full}
    for i,e in enumerate(edges):
        test=sets[e]
        nxt={}
        for key,z in groups.items():
            for j,part in ((key,z & ~test),(key|(1<<i),z & test)):
                if part:
                    nxt[j]=part
        groups=nxt
    sizes={j:z.bit_count() for j,z in groups.items()}
    norm=max(sizes.values())
    out=norm
    for i in range(len(edges)):
        out=max(out,max(a+sizes.get(key^(1<<i),0) for key,a in sizes.items()))
    return norm,out

if __name__=='__main__':
    p,w,edges=tree(True)
    full,sets=raw_masks()
    assert set(sets)==set(edges[1:])
    assert all(sets[e].bit_count()==x for e,x in zip(edges[1:],masses(p,w)[1:]))
    print('all physical single removals agree with augmented lowlink tree')
