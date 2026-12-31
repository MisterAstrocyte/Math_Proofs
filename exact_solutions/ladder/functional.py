"""functional.py (ordinary numbers): the functional w = sum_n x_n Phi_n + y_n Psi_n that belongs to the shift of D_0 (first row of the inverse Jacobi matrix at the solution).
It has w(D_j) = 0 for all j, w'(D_j) = 0 for j >= 1, w'(D_0) = 1/P_0 > 0.  If w >= 0 for all D >= D_0, then no other solution with the same (e,g) has all other fields at D >= D_0."""
import os; HERE=os.path.dirname(os.path.abspath(__file__))
import numpy as np, sys
sys.path.insert(0,HERE); import num, prove as pr
for e,g,N in ((1.5,.5,40),(1.5,.5,80),(1.5,1.,80)):
    gam,P,c,J=pr.center(e,g,N); ns=2*np.arange(N)+1; w=np.linalg.inv(J)[0]; x,y=w[:N],w[N:]
    f=lambda nu: x@num.Btab(nu,ns)+y@num.rtab(nu,2*N-1)[ns]
    nu0=1+gam[0]; lim=N; grid=np.r_[np.linspace(nu0+1e-3,12,2200),np.linspace(12,lim,2500)]; v=f(grid); sc=v*(grid*(grid+1))**2/(2*grid+1); i=int(np.argmin(sc)); low=np.linspace(.02,nu0-1e-3,300); vl=f(low)
    print('e %.2f g %.2f N %d: identity+e: %.1e'%(e,g,N,2*y.sum()+g*f(np.array([e-1.]))[0]),' w(D_j) max %.1e'%np.abs(f(ns[:8]+gam[:8])).max(),' slope at D_0 %.4f (1/P_0 = %.4f)'%((f(np.array([nu0+1e-4]))[0]-f(np.array([nu0-1e-4]))[0])/2e-4,1/P[0]),'\n   smallest value of w lam^2/(2nu+1) for D_0 < D < %d: %.2e at D = %.4f'%(lim+1,sc[i],grid[i]+1),' values at D = 3,5,7,15,31:',np.round(np.interp([2,4,6,14,30],grid,sc),4),' below D_0: max of w %.2e'%vl.max(),flush=True)
