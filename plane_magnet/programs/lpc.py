"""lpc.py  (ordinary numbers)  One correlator <ssss> in the plane.
Largest central charge c that the first equations allow, at given (s,e), with the assumptions
 even scalars: e and then >= G0 ;  spin 2: T at 2 and then >= G2 ;  spin 4,6,...: >= spin.
Blocks k_h(z) k_hb(zb) + k_hb(z) k_h(zb),  k_h(z)=z^h 2F1(h,h;2h;z).   z=(1+x)/2, everything is expanded in x."""
import os
for k_ in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'): os.environ.setdefault(k_,'1')
import numpy as np
from scipy.optimize import linprog
R2=(3-2*np.sqrt(2))**2
def S(h,J=40):
    """S_h(x)=2F1(1/2,h;h+1/2;x) and x S' at x=R2"""
    h=np.asarray(h,float); t=np.ones_like(h); s=t.copy(); d=np.zeros_like(h)
    for j in range(J):
        t=t*(.5+j)*(h+j)/((h+.5+j)*(j+1))*R2; s=s+t; d=d+(j+1)*t
    return s,d
def kmid(h):
    s,d=S(h); return (4*(3-2*np.sqrt(2)))**np.asarray(h,float)*s
def cheb(h,L):
    """Taylor coefficients in x of k_h((1+x)/2)/k_h(1/2), orders 0..L"""
    h=np.asarray(h,float); s,d=S(h); c=np.zeros((len(h),L+1)); c[:,0]=1; c[:,1]=np.sqrt(2)*(h+2*d/s); C=2*h*(h-1)
    # (1+x-x^2-x^3) k'' - (1+2x+x^2) k' - 2C k = 0
    for n in range(0,L-1):
        t=C*c[:,n]+(n+1)*c[:,n+1]-(n+1)*n*c[:,n+1]
        t=t+2*n*c[:,n]+n*(n-1)*c[:,n]
        if n>=1: t=t+(n-1)*c[:,n-1]+(n-1)*(n-2)*c[:,n-1]
        c[:,n+2]=t/((n+2)*(n+1))
    return c
def phi(h,s,L):
    c=cheb(h,L); b=np.ones(L+1)
    for j in range(1,L+1): b[j]=b[j-1]*(j-1-s)/j       # (1-x)^s
    o=np.zeros_like(c)
    for m in range(L+1): o[:,m]=c[:,:m+1]@b[m::-1]
    return o
def index(L): return [(m,S_-m) for S_ in range(1,L+1,2) for m in range((S_+1)//2)]
def rows(h,hb,s,L):
    hs,inv=np.unique(np.concatenate([h,hb]),return_inverse=True); P=phi(hs,s,L); A=P[inv[:len(h)]]; B=P[inv[len(h):]]
    ix=index(L); m=[i for i,_ in ix]; n=[j for _,j in ix]
    return A[:,m]*B[:,n]+A[:,n]*B[:,m]
def fields(L,G0=2.,G2=3.,SM=None,dens=1.):
    SM=SM or 3*L+8; t=[0.]; x=.02/dens
    while x<80: t.append(x); x+=(.03+.07*x)/dens
    t=np.array(t+[100.,150,250,500,1500,5000]); sp=list(range(0,SM+1,2))+[2*int(SM*f/2) for f in (1.25,1.6,2.1,3,5,12,50)]
    H,B=[],[]
    for l in sp:
        lo=G0 if l==0 else G2 if l==2 else float(l); D=lo+t; H.append((D+l)/2); B.append((D-l)/2)
    return np.concatenate(H),np.concatenate(B)
K2=float(kmid(np.array([2.]))[0])
class LP:
    def __init__(q,L,G0=2.,G2=3.,**k):
        q.L=L; q.h,q.hb=fields(L,G0,G2,**k); q.N=len(index(L))
    def table(q,s,e):
        e=np.atleast_1d(e); h=np.concatenate([q.h,e/2]); hb=np.concatenate([q.hb,e/2]); M=rows(h,hb,s,q.L); one=rows(np.array([0.]),np.array([0.]),s,q.L)[0]/2; T=rows(np.array([2.]),np.array([0.]),s,q.L)[0]*K2
        return M,one,T
    def cmax(q,s,e,full=False):
        """smallest strength of T, as central charge;  returns c (0 if the point is excluded without T; inf if T is not needed)"""
        M,one,T=q.table(s,e); M=M/np.linalg.norm(M,axis=1)[:,None]; U=np.linalg.qr(np.vstack([M,one/np.linalg.norm(one)]),mode='r'); Ui=np.linalg.inv(U); sc=np.abs(M@Ui).max(axis=1)
        A=(M@Ui)/sc[:,None]; o=one@Ui; tt=T@Ui; no=np.linalg.norm(o); nt=np.linalg.norm(tt)
        # maximize -a.o  with a.tt = 1, A a <= 0
        r=linprog(o/no,A_ub=A,b_ub=np.zeros(len(A)),A_eq=(tt/nt)[None,:],b_eq=[1.],bounds=[(None,None)]*q.N,method='highs',options=dict(primal_feasibility_tolerance=1e-10,dual_feasibility_tolerance=1e-10))
        if r.status==3: return (0.,None) if full else 0.
        if r.status!=0: return (np.nan,None) if full else np.nan
        P=-r.fun*no/nt; c=s*s/(2*P) if P>0 else np.inf
        return (c,Ui@r.x) if full else c
