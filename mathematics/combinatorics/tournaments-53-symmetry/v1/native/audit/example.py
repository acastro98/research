"""Verify the explicit W assignment through individual arcs."""
import itertools as it
I=range(13)
base={'U':(2954,622),'V':(623,5236),'A':(311,2618),'B':(237,5237)}
vertices=list(it.product("UVAB",I))
W=vertices[:26]
def edge(u,v):
    assert u in W
    j,idx=u
    i,t=v
    return bool(base[i][int(j=="V")]&(1<<((idx-t)%13)))
assert all(not edge(u,u) for u in W)
assert all(edge(u,v)!=edge(v,u) for u,v in it.combinations(W,2))
for t,sizes in zip('UVAB',[(6,6),(7,6),(6,6),(6,7)]):
    assert tuple(sum(edge((s,j),(t,0)) for j in I) for s in "UV")==sizes
partial = {v:{u for u in W if edge(u,v)} for v in vertices}
def min_size(pool,pred,count):
    return min(len(set.intersection(*(pred[x] for x in L))) for L in it.combinations(pool,count))
mins=[min_size(vertices,partial,i) for i in [1,2,3]]
print("example, fixed target, additional targets 1 to 3",mins)
assert all(x>=y for x,y in zip(mins,[11,5,1]))
full = {u:{v for v in vertices if v!=u and not edge(u,v)} for u in W}
assert min_size(W,full,2)>=11
triple=set.intersection(*(full[('U',i)] for i in [0,1,8]))
print("example, U0 U1 U8, predecessors",sorted(triple))
assert triple=={('U',9),('A',2),('B',4)}
