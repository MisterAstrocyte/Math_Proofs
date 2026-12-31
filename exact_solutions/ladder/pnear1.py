"""pnear1.py (ordinary numbers): how good is the inverse matrix of p = 1 as an approximate inverse at another p?   E = (4/pi^2) (2m+1) K_m(n) [p = 1]  times  M_p = d r_m/dD at the free fermion of p,  minus 1.
Weighted norm: sup_n X_n sum_k |E_nk|/X_k  (a contraction is possible if it is clearly below 1)."""
import os; HERE=os.path.dirname(os.path.abspath(__file__))
import numpy as np, sys
sys.path.insert(0,HERE); import num, walk
Mx=3000; Nn=60; ns=2*np.arange(Nn)+1; m=np.arange(0,Mx+1,2); I=num.Itab(ns.astype(float),Mx)[::2]; X=ns*(ns+1.); Xm=(m*(m+1.))[:,None]; b=(4/np.pi**2)*(2*m[:,None]+1)*(1/(X-Xm)+2*I)      # b[m,n]
for p in (1.,1.0363,1.1,1.26,1.5,2.):
    h=1e-4; Mp=(walk.table(p/2,p+ns+h,Mx,extra=1500)-walk.table(p/2,p+ns-h,Mx,extra=1500))[::2]/(2*h); E=b.T@Mp-np.eye(Nn); W=np.abs(E)*X[:,None]/X[None,:]; row=W.sum(1)
    print('p %.4f'%p,'norm %.4f'%row.max(),'rows n = 1,3,11,41,99:',np.round(row[[0,1,5,20,49]],4),' diagonal E_nn n = 1,3,11,41:',np.round(np.diag(E)[[0,1,5,20]],5),flush=True)
