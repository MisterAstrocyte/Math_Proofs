"""find2.py: yes-certificates with a constant.  R_m = 1 + k (-1)^m + sum p_i r_m(D_i): the constant k z^(2s) solves the crossing equation alone (|k| < 1).
linear programming in ordinary numbers; the proof is made by certify.py"""
import numpy as np, json, sys, time, itertools
from fractions import Fraction as F
from scipy.optimize import linprog
from walk import table
def grid(g,top=30.,h=.05): return np.concatenate([np.arange(g,g+4,h),np.arange(g+4,12+g,2*h),np.arange(12+g,top,4*h)])
class Search:
    """for one s and gap g: the columns of the grid are computed once"""
    def __init__(o,s,g,M=60,G=None):
        o.s,o.g,o.M=s,g,M; m=np.arange(M+1); o.forb=2*s+m<g-1e-12; o.alt=(-1.)**m; G=grid(g) if G is None else G; o.D=np.array([d for d in np.round(G,3) if abs((d-2*s)-round(d-2*s))>1e-6]); o.T=table(s,o.D,M)
    def solve(o,e,few=0.,want=None):
        A=np.hstack([table(o.s,[e],o.M),o.alt[:,None],o.T]); n=A.shape[1]; f=o.forb
        Aub=np.vstack([np.hstack([-A[~f],np.ones(((~f).sum(),1))]),np.r_[0,1.,np.zeros(n-2),1.],np.r_[0,-1.,np.zeros(n-2),1.]]); b=np.r_[np.ones((~f).sum()),1.,1.]; Aeq=np.hstack([A[f],np.zeros((f.sum(),1))]); c=np.zeros(n+1); c[-1]=-1; c[2:n]=few
        r=linprog(c,A_ub=Aub,b_ub=b,A_eq=Aeq,b_eq=-np.ones(f.sum()),bounds=[(0,None),(None,None)]+[(0,None)]*(n-2)+[(None,.5)],method='highs')
        if r.status!=0: return None
        return r.x[-1],r.x[0],r.x[1],[(o.D[i],r.x[2+i]) for i in range(n-2) if r.x[2+i]>1e-8]
if __name__=='__main__':
    t=time.time()
    for s in (.51,.6,.7,.8,.9,1-1e-3):
        S=Search(s,4.)
        def ok(e): x=S.solve(e); return x is not None and x[0]>1e-7
        es=np.linspace(max(1.2,2*s-.6),2*s+1.0,60); y=[e for e in es if ok(e)]
        if not y: print(s,'none'); continue
        a,b=y[0],y[-1]; h=es[1]-es[0]; lo,hi=a-h,a
        for _ in range(12):
            q=(lo+hi)/2; lo,hi=(lo,q) if ok(q) else (q,hi)
        c=hi; lo,hi=b,b+h
        for _ in range(12):
            q=(lo+hi)/2; lo,hi=(q,hi) if ok(q) else (lo,q)
        x=S.solve((c+b)/2,few=1e-4); print(s,'yes from %.5f to %.5f (2s+1 = %.3f)'%(c,lo,2*s+1),'in the middle: slack %.3f strength of e %.3f constant %.3f fields'%x[:3],[(d,round(p,3)) for d,p in x[3]],'%.0fs'%(time.time()-t),flush=True)
