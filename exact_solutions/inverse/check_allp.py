"""check_allp.py: the two formulas inside allp.py against direct numbers: (1) the bound for every |R_mn|; (2) B_kj written with h; (3) norms of the three matrices and the tail of h."""
import numpy as np
from flint import arb
import sys; sys.argv=['x']
import allp
from rung import columns
from neumann import explicit
f=lambda x: float(x.mid())
for p in (1.4,2.,3.,5.,10.):
    N=40; n=np.arange(N); qo=p+.5+2*n; qe=p-.5+2*n; R1=columns(p,p+1+2*n,2*N-1)[1]; K=R1[0::2]; R=abs(K-4*qo**3/(qo**4-qe[:,None]**4)); b=(p-1)**2; e=abs(.5-b)
    lam=qo**2-.25; c=p+lam-(p-.5)**2; q=np.arange(0,600)+p-.5; nu=np.array([(abs((.5-b-2*C)*q*q-3/8+b/2-C/2+b*C)/(((q-1)**2+C)*((q+1)**2+C))).max() for C in c]); s=qe[:,None]**2+qo**2; D=s+.5-b; bd=2*qo*e/(D*s)+2*qo*nu/((lam-nu)*D)
    P=arb(p); hh=lambda u: f(allp.h(P,arb(float(u)))); a=np.array([hh(q) for q in qe]); d=np.array([hh(q) for q in qo]); B=a/d[:,None]*(4/np.pi**2)*(1/(qo[:,None]-qe)-1/(qo[:,None]+qe)+2*qe/(qo[:,None]**2+qe**2)); B0=explicit(p,N)[2]
    T3=2*qe/(qo[:,None]**2+qe**2); print('p=%.1f  largest |R|/bound %.4f   |R|_HS %.4f, bound of the same block %.4f   B by h against B by residues: %.1e   sup h %.4f, sup 1/h %.4f   norms of the three matrices %.4f %.4f %.4f (limits 1.5708, 1.5708, 2.2214 x factor)   |h-1| at u=q_30: %.4f, tail bound there %.4f'%(p,(R/bd).max(),np.linalg.norm(R),np.linalg.norm(bd),abs(B/B0-1).max(),a.max(),(1/d).max(),np.linalg.norm(1/(qo[:,None]-qe),2),np.linalg.norm(1/(qo[:,None]+qe),2),np.linalg.norm(T3,2),abs(a[30]-1),f(allp.tail_h(P,arb(float(qe[30]))))))
