import os; HERE=os.path.dirname(os.path.abspath(__file__))
import numpy as np, mpmath as mp, sys, time
sys.path.insert(0,HERE); from num import *
import walk
# 1. r_m against walk.py
D=np.array([1.5,2.3,4.7]); print('r_m - walk.py',np.abs(rtab(D-1,12)-walk.table(.5,D,12,extra=1500)).max())
# 2. inverse: sum over even m of (4/pi^2)(2m+1) K_mn r_m(nu) = B_n(nu)
nu=np.array([.5,1.3,3.8]); K=4000; R=rtab(nu,K)[::2]; ns=np.array([1,3,5]); m=np.arange(0,K+1,2.); I=Itab(ns.astype(float),K)[::2]; Kmn=1/(ns*(ns+1.)-(m*(m+1))[:,None])+2*I
print('sum b r',((4/np.pi**2)*((2*m+1)[:,None,None]*Kmn[:,:,None]*R[:,None,:]).sum(0))); print('B_n     ',Btab(nu,ns)); print('orthogonal',(4/np.pi**2)*np.einsum('m,mi,mj->ij',2*m+1,Kmn,Kmn)*(2*ns+1))
for e,g in ((1.5,.2),(1.5,.5),(1.5,1.),(1.2,.5),(3.,.5)):
    t=time.time(); gam,P,F=solve(e,g,40); print('e',e,'g',g,'res %.1e'%np.abs(F).max(),'gam',np.round(gam[:6],6),'P',np.round(P[:6],6),'%.1fs'%(time.time()-t)); n=2*np.arange(40)+1; X=n*(n+1.); print('   gam X',np.round((gam*X)[[0,1,2,5,10,20,39]],5),' (P-2)X',np.round(((P-2)*X)[[0,1,2,5,10,20,39]],5))
    for z in (.3,.15): a,b=crossing(gam,P,e,g,z); print('   crossing z',z,mp.nstr(a,12),mp.nstr(b,12),mp.nstr(a-b,3))
