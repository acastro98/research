"""Construct the 410-site cell using rational operations only. Python >= 3.9.
The lookup tables specify reproducible pieces, not the global geometry.
Prints the complete integer table to standard output. Does not read data files.
Shares the rotation convention of de Groot, Hexagon 2612.02197v1.
"""
from fractions import Fraction
from itertools import product
from typing import NamedTuple

if not __debug__:
    raise RuntimeError("Run without -O")

# Field basis indexed by bits for sqrt(33), sqrt(321), I=sqrt(-3).
class Q(tuple):
    def __new__(cls, x=0):
        v = (x,)+(0,)*7 if type(x) is int else tuple(x)
        assert len(v) == 8
        return super().__new__(cls, map(Fraction,v))

    def __neg__(self):
        return Q(-x for x in self)

    def __add__(self, other):
        if type(other) is int:
            other = Q(other)
        return Q(a+b for a,b in zip(self,other))

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if type(other) is int:
            return Q(a*other for a in self)
        v = [0]*8
        for i,x in enumerate(self):
            if x:
                for j,y in enumerate(other):
                    if y:
                        v[i^j] += x*y*(1,33,321,10593,-3,-99,-963,-31779)[i&j]
        return Q(v)

    __rmul__ = __mul__

    def __truediv__(self,n):
        return Q(x/n for x in self)

    def flip(self,sign=-1):
        return Q((*self[:4],*(sign*y for y in self[4:])))

    def norm(self):
        return self*self.flip()

    def pack(self):
        assert all(2808 % x.denominator == 0 for x in self)
        return [int(x*2808) for x in self]


I = Q((0,0,0,0,1,0,0,0))
R = Q((0,1,0,0,0,0,0,0))
S = Q((0,0,1,0,0,0,0,0))
W = (1+I)/2

def T(i,j):
    return i+j*W

def chain(a,b):
    assert (b-a).norm() == Q(13)
    z = (b-a)*(57-I*S)/78
    t = [a,a+(3-I)*z/6,a+z,b]
    return t+[(u+v)/2+e*I*(v-u)/6
              for u,v in zip(t,t[1:]) for e in (1,-1)]

# First row number, closed horizontal intervals, signed ports (h,l,sign), cap.
# G,C,B from de Groot Tables 1-2, with reversed port order on G,C.
pieces = {
    'X': (-7,[(3,5),(2,5),(1,5),(0,5),(0,4),(0,3),(0,2)],
          [(0,0,2,-1,-1),(-1,-3,0,-2,-1),(5,-8,3,-7,-1),(6,-6,5,-4,1)],10),
    'Y': (-6,[(3,6),(0,5),(-1,4),(-1,4),(-1,3),(0,2)],
          [(0,0,2,-1,-1),(-2,-3,-1,-2,-1),(2,-6,0,-5,-1),(5,-4,6,-6,-1)],10),
    'G': (-2,[(-1,2),(-2,2),(-3,2),(-2,2),(-2,1),(-2,0)],
          [(-3,-1,-1,-2,1),(3,-2,2,0,1),(2,2,0,3,1)],12),
    'C': (-2,[(-1,1),(-2,3),(-3,2),(-2,2),(-2,1),(-2,0)],
          [(-3,-1,-1,-2,1),(2,-2,3,-1,1),(2,2,0,3,1)],12),
    'B': (-4,[(0,2),(-1,2),(-1,2),(-1,2),(-1,1),(-2,-1),(-2,-2)],
          [(0,1,-2,2,1),(1,-5,2,-4,1)],10),
    'L': (-6,[(2,4),(1,4),(1,4),(1,4),(1,3),(0,2)],
          [(0,0,2,-1,-1),(3,-7,4,-6,1)],10)
}

class Motion(NamedTuple):
    a: Q = Q(1)
    e: int = 1
    t: Q = Q()

    def __call__(self,z):
        return self.a*z.flip(self.e)+self.t

class Piece(NamedTuple):
    pts: list
    ports: list
    cap: int

    def move(self,f):
        return Piece([f(z) for z in self.pts],
                     [(f(h),f(l),f.e*s) for h,l,s in self.ports],self.cap)

def make(name):
    j0,intervals,ports,k = pieces[name]
    pts = [T(i,j) for j,(a,b) in enumerate(intervals,j0) for i in range(a,b+1)]
    if name in 'GC':
        pts += chain(T(-3,3),T(-4,0))
    if name == 'B':
        pts += chain(T(-3,2),T(-2,-2))
    if name == 'L':
        pts += [T(0,-4)+W.flip()*z.flip() for z in chain(Q(),T(-1,-3))]
    return Piece(pts,[(T(a,b),T(c,d),s) for a,b,c,d,s in ports],k)

def align(x,i,y,j):
    h,l,s = x.ports[i]
    H,L,r = y.ports[j]
    e = -s*r
    a = (l-h)*(15-s*I*R)*(L-H).flip(-e)/54
    f = Motion(a,e,h-a*H.flip(e))
    assert a.norm() == Q(1) and f(H) == h and (l-f(L)).norm() == Q(1)
    return f

def cell():
    X,Y,G,C,B,L = map(make,'XYGCBL')
    Y = Y.move(align(X,1,Y,3))
    G = G.move(align(Y,0,G,0))
    C = C.move(align(G,1,C,1))
    assert align(C,0,X,2) == Motion()
    centre = (Y.ports[2][0]+X.ports[0][0])/2
    P = [p.move(Motion(t=-centre)) for p in (X,Y,G,C)]
    turn = Motion(a=Q(-1))
    P += [p.move(turn) for p in P]
    B = B.move(align(P[0],3,B,1))
    L = L.move(align(B,0,L,1))
    P += [B,L,B.move(turn),L.move(turn)]
    u = align(L,0,P[1],1)
    v = align(P[2],2,P[7],2)
    assert u == Motion(t=u.t) and v == Motion(t=v.t)
    return P,u.t,v.t

def table():
    pieces,u,v = cell()
    pts = [z for b in pieces for z in b.pts]
    interior = {z:i for i,z in enumerate(pts)}
    assert len(interior) == len(pts) == 392
    joins = {}
    rows = []
    for b in pieces:
        rows.extend(([len(b.pts),len(b.ports),b.cap],[interior[z] for z in b.pts]))
        for h,l,_ in b.ports:
            if h not in joins:
                for a,c in product(range(-1,2),repeat=2):
                    p = h+a*u+c*v
                    assert p not in joins
                    joins[p] = (len(pts),a,c)
                pts.append(h)
            rows.append([*joins[h],interior[l]])
    assert len(pts) == 410
    rows = [[410,2808,12],u.pack(),v.pack(),*(p.pack() for p in pts),*rows]
    return ''.join(' '.join(map(str,row))+'\n' for row in rows)

if __name__ == '__main__':
    print(table(),end='')

