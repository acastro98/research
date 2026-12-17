"""Separate vectorized integer checks of affine minorants."""
from charts import *
from propose import Oracle
from math import isqrt
LIMIT=2**63-1

def big(a):
    return max(int(a.max()),-int(a.min()))
def checked(a):
    need(big(a)<=LIMIT,'int64 conversion')
    return np.asarray(a,dtype=np.int64)
def mult(a,b):
    # Bound every possible partial sum, irrespective of evaluation order.
    need(a.shape[1]==b.shape[0] and a.dtype==b.dtype==np.int64)
    cap=sum(big(v)*big(w) for v,w in zip(a.T,b,strict=True))
    if cap>LIMIT:
        return checked(a.astype(object)@b.astype(object))
    return a@b

class Strip:
    def __init__(s,H,l,u):
        need(big(H)<2*Q and len(H)==2 and len(l)==len(u)==2)
        need(all(-N<=v<w<=2*N for v,w in zip(l,u)))
        s.H=H
        s.l=np.array([(v*Q)//N-1 for v in l],dtype=np.int64)
        s.u=np.array([-((-v*Q)//N)+1 for v in u],dtype=np.int64)
        s.m=H.shape[1]
        s.seek={}
        s.n=0;s.need=0
    def certify(s,values,tag):
        need(values.shape[1]==s.m and values.dtype==np.int64)
        s.n+=len(values)
        B=values[values.min(axis=1)<=0]
        if not len(B):return
        s.need+=len(B)
        for start in range(0,len(B),210):
            s.part(B[start:start+210],tag)
    def part(s,P,tag):
        # LP answers can only propose slopes. Verify them on every integer
        # control column, including the isolated slack column.
        for step in (20,5,1):
            if step not in s.seek:
                idx=np.unique(np.r_[np.arange(0,s.m,step),s.m-1,s.m-2])
                oracle=Oracle(s.H[:,idx]/Q,s.l/Q,s.u/Q)
                s.seek[step]=oracle,idx
            ora,idx=s.seek[step]
            if not ora.feasible:continue
            val=P[:,idx].astype(float)
            norm=np.maximum(np.max(abs(val),axis=1),1.)
            try:x=ora.opt(val/norm[:,None])[3]
            except (ValueError,np.linalg.LinAlgError):continue
            cand=(x[:,1:3]-x[:,3:5])*(norm[:,None]/Q)
            need(np.isfinite(cand).all() and np.max(np.abs(cand))<2**62)
            W=np.rint(cand).astype(np.int64)
            # P + slope*(endpoint - H) must be positive for every column.
            # Expanded endpoints account for independent h rounding.
            ok=np.ones(len(W),dtype=bool)
            for d in range(2):
                size=big(W[:,d])*(big(s.H[d])+max(abs(int(s.l[d])),abs(int(s.u[d]))))
                if d==0: bound=big(P)+size
                else:bound+=size
            if bound<=LIMIT:
                V=P.copy()
                for d in range(2):
                    a=W[:,d:d+1]
                    V+=a*(np.where(a>=0,s.l[d],s.u[d])-s.H[d])
                ok=V.min(axis=1)>0
            else:
                for k,((a,b),row) in enumerate(zip(W.tolist(),P,strict=True)):
                    h1=int(s.l[0] if a>=0 else s.u[0]);h2=int(s.l[1] if b>=0 else s.u[1])
                    if big(row)+(abs(a)+abs(b))*5*Q<=LIMIT:
                        ok[k]=(row+a*(h1-s.H[0])+b*(h2-s.H[1])).min()>0
                    else:
                        ok[k]=all(v+a*(h1-i)+b*(h2-j)>0 for v,i,j in
                            zip(row.tolist(),s.H[0].tolist(),s.H[1].tolist(),strict=True))
            if ok.all():return
            P=P[~ok]
        raise ValueError(('support rejected',tag,len(P),big(P)))

def normtest(box,U,a,tag):
    # Use 64 directions rotated by a rational unit complex number of modulus 1.
    m=16
    cond=[]
    for k in range(m):
        p,q=5*(m*m-k*k),5*2*m*k
        p,q=(3*p-4*q)//5,(4*p+3*q)//5
        denom=5*(m*m+k*k)
        need(p*p+q*q==denom**2)
        z=denom*((2*m*m-1)*Q*a-2*m*m*N)//(2*m*m*N)
        for _ in range(4):
            cond.append((p,q,z))
            p,q=-q,p
    need(big(U)<64*Q and 0<a<N)
    C=checked(np.array(cond,dtype=object))
    term=mult(C[:,:2],U.T)
    bound=big(term)+big(C[:,2])
    gain=min(2**19,LIMIT//(16*max(bound,1)))
    need(gain>0)
    Y=(C[:,2:3]-term)*gain
    box.certify(Y,tag)

def simple(theta,fx,cs):
    # Fully pay for every root displacement and the entire theta budget.
    coeff=[];A=[]
    for X,(p,q) in zip(fx,cs[:-1],strict=True):
        coeff.append([p,-q,-(isqrt(p*p+q*q)+1)])
        A.append(X[:,[0,1,5]])
    B=np.column_stack(A)
    v=checked(np.array(coeff,dtype=object).reshape(-1,1))
    u,w=cs[-1];scale=isqrt(u*u+w*w)+1
    Y=mult(B,v).ravel().astype(object)+mult(theta,checked(np.array([[u],[-w]],dtype=object))).ravel()
    return int(Y.min()) > sum(-a[-1] for a in coeff)+scale+up(scale*Cost*Q)

def full(box,theta,fx,params,betas,cs,tangent,tag):
    # Use real coordinates for each complex inner product with an actual
    # rather than rounded shift, then pay the two independent rounding errors.
    # Work in units den/Q^2 in the final row.
    u,w=cs[-1]
    sc=isqrt(u*u+w*w)+1
    den=max(N,sum(abs(p)+abs(q) for p,q in cs)//18)
    base=(u*theta[:,0].astype(object)-w*theta[:,1].astype(object)-sc)
    A=[]; penalty=0
    for X,(p,q),rec in zip(fx,cs[:-1],params,strict=True):
        a=rec[4]
        s=isqrt(p*p+q*q)+1
        rr,ii,t,r,e,_=[v.astype(object) for v in X.T]
        base+=p*rr-q*ii-s*(1+e)
        # Re((p+iq)*(t+ir)*beta)
        A.extend([(p*t-q*r)//den,(-p*r-q*t)//den])
        # rounding q costs s*a/(den*N) * Q, two integer components of
        # the product cost at most 2*a/N * Q.
        penalty+=((s+2*den)*a*Q+den*N-1)//(den*N)
    M=checked(np.column_stack(A))
    base=(Q*base)//den-penalty-np.abs(M.astype(object)).sum(axis=1)
    left=up(Cost*sc*Q**2*tangent/(2*N*den))
    star=up(Cost*sc*Q**2*N/(2*tangent*den))
    base=checked(base-left)
    Z=np.column_stack(betas).T.copy()
    for i in range(0,len(M),384):
        H=mult(M[i:i+384],Z)
        v=base[i:i+384,None]
        need(big(v)+big(H)+star<LIMIT,'row size')
        H+=v;H[:,-1]-=star
        box.certify(H,tag)

