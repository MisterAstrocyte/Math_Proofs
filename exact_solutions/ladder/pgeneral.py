"""pgeneral.py: ordinary numbers for other sizes p = 2s: fields 0, e, D_n = p+1+2n+gam_n, kappa = -1; the rungs R_m = 0, m = 0..2N-1, solved directly with Newton (r_m from walk.py, no explicit inverse)."""
import os; HERE=os.path.dirname(os.path.abspath(__file__))
import numpy as np, mpmath as mp, sys; sys.path.insert(0,HERE)
import walk
def sol(p,e,g,N,it=8):
    s=p/2; n=np.arange(N); gam=np.zeros(N)+1e-6; P=2*np.ones(N); M=2*N-1; m=np.arange(M+1.); base=1-(-1.)**m; re=walk.table(s,[e],M,extra=1500)[:,0]
    for i in range(it):
        D=p+1+2*n+gam; R=walk.table(s,D,M,extra=1200); F=base+g*re+R@P; h=1e-5; Rp=(walk.table(s,D+h,M,extra=1200)-walk.table(s,D-h,M,extra=1200))/(2*h); d=np.linalg.solve(np.hstack([Rp*P,R]),-F); gam=gam+d[:N]; P=P+d[N:]
        if np.abs(d).max()<1e-11: break
    return gam,P,np.abs(F).max()
def a(D,p): return mp.gamma(D)**2*mp.gamma(D+p-1)/(mp.gamma(p)**2*mp.gamma(2*D-1)*mp.gamma(D-p+1))
G=lambda D,z: z**D*mp.hyp2f1(D,D,2*D,z)
for p,e,g in ((1.,1.5,.5),(1.0363,1.4126,.5),(1.26,1.8,.5),(2.,2.5,.5)):
    for N in (12,24):
        gam,P,r=sol(p,e,g,N); n=np.arange(N); q=2*n+p+.5; print('p %.4f e %.4f g %.2f N %d res %.0e'%(p,e,g,N,r),'gam',np.round(gam[:4],5),'P',np.round(P[:4],4),'gam q^2',np.round((gam*q*q)[[0,2,4,6,9]],4),end=' ')
        F=lambda z: (1+g*a(e,p)*G(e,z)+mp.fsum(P[j]*a(p+1+2*j+gam[j],p)*G(p+1+2*j+gam[j],z) for j in range(N)))/z**p
        print('crossing at z = .3: %s'%mp.nstr(F(mp.mpf('.3'))/F(mp.mpf('.7'))-1,2),flush=True)
