"""Conditional finite-probability LP over many objectives. Discovery only."""
import numpy as np
from scipy.optimize import linprog
from math import *
class Oracle:
 def __init__(s,H,l,u):
    n=s.n=H.shape[1];m=len(l);p=s.p=1+2*m
    s.A=A=np.column_stack([np.vstack([np.ones(n),H,-H]),np.r_[np.zeros((1,2*m)),np.eye(2*m)]])
    s.b=b=np.r_[1.,u,-np.asarray(l)]
    s.k=A.shape[1]
    c=np.random.default_rng(42).standard_normal(s.k)
    z=linprog(c,A_eq=A,b_eq=b,bounds=(0,None),method='highs')
    s.feasible=z.success
    if not z.success:return
    sel=np.where(z.x>1.e-9)[0].tolist()
    if len(sel)<p:
     for j in np.argsort(abs(z.lower.marginals)):
        if j in sel:continue
        if np.linalg.matrix_rank(A[:,sel+[j]])>len(sel):sel.append(j)
        if len(sel)>=p:break
    s.init=np.array(sel,dtype=int)
    assert len(sel)==p
 def opt(s,Y,start=None,neg=False):
    if not s.feasible:raise ValueError('infeasible')
    d=Y.shape[0]
    b=s.b;A=s.A;p=s.p;n=s.n
    c=np.pad(Y,((0,0),(0,s.k-n)))
    if neg:c=-c
    ids=np.tile(s.init,(d,1)) if start is None else start.copy()
    sol=np.zeros((d,s.k))
    allidx=np.arange(d);idx=allidx
    shadow=np.zeros((d,p))
    for k in range(45):
        if not len(idx):break
        j=ids[idx]
        M=np.linalg.inv(A[:,j].transpose(1,0,2))
        u=np.einsum('ij,ijk->ik',c[idx[:,None],j],M)
        x=M@b
        y=u@A-c[idx]
        i=np.arange(len(idx))
        y[i[:,None],j]=0
        ent=y.argmax(axis=1)
        good=y[i,ent]<1.e-10
        sol[idx[good,None],j[good]]=x[good]
        shadow[idx[good]]=u[good]
        take=~good
        if not take.any():
            idx=[]
            break
        idx=idx[take]
        ent=ent[take];x=x[take];M=M[take]
        t=np.einsum('ijk,ki->ij',M,A[:,ent])
        ratio=np.full_like(x,1e16)
        np.divide(np.maximum(0.,x),t,out=ratio,where=t>1.e-10)
        out=ratio.argmin(axis=1)
        ids[idx,out]=ent
    if len(idx):
        for i in idx:
            res=linprog(c[i],A_eq=A,b_eq=b,bounds=(0,None),method='highs')
            sol[i]=res.x;shadow[i]=res.eqlin.marginals
            ids[i]=s.init
    value=np.einsum('ij,ij->i',Y,sol[:,:n])
    if sol.min()<-1.e-6 or np.max(abs(sol@A.T-b))>1.e-6:raise ValueError('unstable')
    return value,sol[:,:n],ids,shadow
