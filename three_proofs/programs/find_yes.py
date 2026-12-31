"""find_yes.py: searches yes-certificates (linear programming, ordinary numbers), rounds them and lets certify.py prove them"""
import numpy as np, json, sys, time
from fractions import Fraction as F
from scipy.optimize import linprog
from walk import table
import certify
def grid(g): return np.concatenate([np.arange(g+.02,12,.06),np.arange(12.03,24,.12),np.arange(24.05,50.01,.3)])
def find(s,e,g,M=80):
    s,e,g=F(s),F(e),F(g); fs,fe,fg=float(s),float(e),float(g); Dg=grid(fg); m=np.arange(M+1); forb=2*fs+m<fg-1e-12; Dg=np.array([d for d in np.round(Dg,2) if abs((d-2*fs)-round(d-2*fs))>1e-6]); A=np.hstack([table(fs,[fe],M),table(fs,Dg,M)]); n=A.shape[1]
    Aub=np.hstack([-A[~forb],np.ones(((~forb).sum(),1))]); Aeq=np.hstack([A[forb],np.zeros((forb.sum(),1))]); c=np.zeros(n+1); c[-1]=-1; c[1:n]=1e-3        # few and small strengths
    r=linprog(c,A_ub=Aub,b_ub=np.ones((~forb).sum()),A_eq=Aeq,b_eq=-np.ones(forb.sum()),bounds=[(0,None)]*n+[(None,.5)],method='highs')
    if r.status!=0 or r.x[-1]<1e-6: return None
    x=r.x[:n]; idx=[0]+[i for i in range(1,n) if x[i]>1e-7]; fields=[str(e)]+['%.2f'%Dg[i-1] for i in idx[1:]]; k=int(forb.sum())
    # unknown strengths: the k fields whose columns are best conditioned, epsilon first
    sub=A[forb][:,idx]; best=None
    import itertools
    for q in itertools.combinations(range(len(idx)),k):
        w=min(x[idx[i]] for i in q); sm=np.linalg.svd(sub[:,q],compute_uv=False)[-1]
        if best is None or w*sm>best[0]: best=(w*sm,q)
    if best is None: return None
    q=set(best[1]); return dict(s=str(s),e=str(e),g=str(g),fields=fields,strengths=[None if i in q else str(F(round(x[j]*10**6),10**6)) for i,j in enumerate(idx)],slack=float(r.x[-1]))
