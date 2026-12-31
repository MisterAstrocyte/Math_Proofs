"""outer.py: which pairs (s,e) pass the first odd derivatives (orders 1,3,..,L) of the crossing equation on a line, with the fields e and [g,oo)?  Ordinary numbers after an exact change of basis (40 digits)."""
import os; DATA=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','data','')
import numpy as np, mpmath as mp
from scipy.optimize import linprog
mp.mp.dps=40
_c={}
def block(D,L):
    """Taylor coefficients of G_D at z = 1/2 (orders 0..L), divided by G_D(1/2)"""
    k=(round(float(D),9),L)
    if k in _c: return _c[k]
    D=mp.mpf(D); lam=D*(D-1); h=mp.mpf(1)/2
    if D==0: o=[mp.mpf(1)]+[mp.mpf(0)]*L; _c[k]=o; return o
    F=mp.hyp2f1(D,D,2*D,h); g0=h**D*F; g1=D*g0/h+h**D*D/2*mp.hyp2f1(D+1,D+1,2*D+1,h); c=[g0,g1]
    # (1-z) G'' - G' = lam G/z^2,  z = 1/2+t : multiply by z^2:  z^2(1-z)G'' - z^2 G' - lam G = 0;  z^2(1-z) = 1/8 + t/4 - t^2/2 - t^3,  z^2 = 1/4 + t + t^2
    p=[mp.mpf(1)/8,mp.mpf(1)/4,-h,-mp.mpf(1)]; q=[mp.mpf(1)/4,mp.mpf(1),mp.mpf(1)]
    for n in range(L-1):
        S=-lam*c[n]
        for i in range(1,4):
            if n-i+2>=2 and n-i+2<len(c)+0: S+=p[i]*(n-i+2)*(n-i+1)*c[n-i+2]
        for i in range(3):
            if n-i+1>=1: S-=q[i]*(n-i+1)*c[n-i+1]
        c.append(-S/(p[0]*(n+2)*(n+1)))
    o=[x/g0 for x in c]; _c[k]=o; return o
def rows(s,Ds,L):
    s=mp.mpf(s); w=[mp.binomial(-2*s,k)*mp.mpf(2)**k for k in range(L+1)]     # (1+2t)^(-2s)
    R=[]
    for D in Ds:
        b=block(D,L); R.append([mp.fsum(b[k-i]*w[i] for i in range(k+1))/mp.mpf(2)**k*1 for k in range(1,L+1,2)])
    return R
class Outer:
    def __init__(o,s,g,L):
        o.s,o.L=s,L; o.D=np.concatenate([np.arange(g,14,.02),np.arange(14,40,.1),np.arange(40,120,1.),[150.,200.,400.,1000.,4000.]]); V=mp.matrix(rows(s,o.D,L)); n=V.cols
        # change of basis: orthonormalize over a sample of rows
        ref=[i for i in range(0,len(o.D),max(1,len(o.D)//(6*n)))]; A=mp.matrix(len(ref),n)
        for a,i in enumerate(ref):
            r=mp.sqrt(mp.fsum(V[i,k]**2 for k in range(n)))
            for k in range(n): A[a,k]=V[i,k]/r
        o.U=mp.inverse(mp.cholesky(A.T*A).T); W=V*o.U; B=np.array([[float(W[i,k]) for k in range(n)] for i in range(W.rows)]); o.W=B/np.linalg.norm(B,axis=1)[:,None]
        z=mp.matrix(rows(s,[0],L))*o.U; o.z=np.array([float(z[0,k]) for k in range(n)]); o.z/=np.linalg.norm(o.z)
    def excluded(o,e):
        x=mp.matrix(rows(o.s,[e],o.L))*o.U; x=np.array([float(x[0,k]) for k in range(x.cols)]); x/=np.linalg.norm(x); A=np.vstack([o.W,x]); r=linprog(-o.z,A_ub=-A,b_ub=np.zeros(len(A)),bounds=[(-1,1)]*A.shape[1],method='highs'); return -r.fun
def edges(s,L,g=4.):
    """lowest and highest e that pass (the interval around the best place), None if nothing passes"""
    o=Outer(s,g,L); f=o.excluded; es=np.linspace(max(.6,2*s-.9),2*s+1.6,60); v=np.array([f(e) for e in es]); ok=v<1e-9
    if not ok.any():
        k=int(np.argmin(v)); fine=np.linspace(es[max(k-1,0)],es[min(k+1,len(es)-1)],41); w=np.array([f(e) for e in fine])
        if not (w<1e-9).any(): return None,None
        es,ok=fine,w<1e-9
    i=np.flatnonzero(ok); a,b=i[0],i[-1]; r=[]
    for bad,good in ((es[a-1] if a else es[a]-.05,es[a]),(es[b+1] if b+1<len(es) else es[b]+.05,es[b])):
        for _ in range(14):
            q=(bad+good)/2
            if f(q)<1e-9: good=q
            else: bad=q
        r.append(float(good))
    return r
if __name__=='__main__':
    import time,json,sys; t=time.time(); out=[]
    for L in ([int(x) for x in sys.argv[1:]] or [11,21,41]):
        for s in (.5,.53,.56,.6,.65,.7,.8,.9,1.): a,b=edges(s,L); out.append([L,s,a,b]); print(L,s,a,b,'%.0fs'%(time.time()-t),flush=True)
    json.dump(out,open(DATA+'outer_new.json','w'))
