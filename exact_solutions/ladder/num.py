"""num.py: ordinary numbers for p = 2s = 1.  Unknown fields D_n = 1+n+gam_n (n = 1,3,5,...), strengths P_n (free fermion: gam = 0, P = 2), one given field e with strength g (unit a(e)).
nu = D-1, lam = nu(nu+1), X_m = m(m+1).   I_m(nu) = int_0^1 P_m(2z-1) Q_nu(2/z-1) dz/z  solves  (X_m+1+2 lam) I_m + ((m+1)^3 I_(m+1) + m^3 I_(m-1))/(2m+1) = 1.
r_m(nu)  = -(-1)^m (2nu+1) sin(pi nu)/pi * ( 1/(lam-X_m) + 2 I_m )          (single zeros, rungs m = 0,1,2,...)
B_n(nu)  = (4/pi^2)(2nu+1) cos(pi nu/2)^2 * ( 1/(lam-X_n) - 2 I_n )           (double zeros at the odd rungs, n odd)"""
import numpy as np
from scipy.linalg import solve_banded
EXTRA=600
def Itab(nu,K,extra=None):
    """I_m(nu), m = 0..K for a vector nu: array (K+1,len(nu))"""
    nu=np.atleast_1d(np.asarray(nu,float)); M=K+(extra or EXTRA)+int(2*nu.max()); m=np.arange(M+1.); X=m*(m+1); out=np.empty((K+1,len(nu)))
    for j,v in enumerate(nu):
        lam=v*(v+1); ab=np.zeros((3,M+1)); ab[1]=X+1+2*lam; ab[0,1:]=((m+1)**3/(2*m+1))[:-1]; ab[2,:-1]=(m**3/(2*m+1))[1:]; b=np.ones(M+1); b[-1]-=(M+1.)**3/(2*M+1)*.5/((M+1)*(M+2)+lam+1)
        out[:,j]=solve_banded((1,1),ab,b)[:K+1]
    return out
def rtab(nu,K):
    """r_m(nu) m = 0..K, regular also at the rungs"""
    nu=np.atleast_1d(np.asarray(nu,float)); I=Itab(nu,K); m=np.arange(K+1.)[:,None]; d=nu-m; sg=(-1.)**m
    return -(2*nu+1)*np.sinc(d)/(nu+m+1)-sg*(2*nu+1)*np.sin(np.pi*(nu-np.round(nu)))*(-1.)**np.round(nu)/np.pi*2*I
def Btab(nu,ns):
    nu=np.atleast_1d(np.asarray(nu,float)); ns=np.asarray(ns); I=Itab(nu,int(ns.max()))[ns]; n=ns[:,None].astype(float); lam=nu*(nu+1); d=nu-n
    with np.errstate(divide='ignore',invalid='ignore'):
        c=(4/np.pi**2)*np.cos(np.pi*nu/2)**2*np.ones_like(d); near=np.abs(d)<.7
        a=np.where(near,d*np.sinc(d/2)**2,c/np.where(d==0,1,d))        # cos^2(pi nu/2) = sin^2(pi d/2) for odd n
    return (2*nu+1)*(a/(nu+n+1)-c*2*I)
def residual(gam,P,e,g):
    N=len(gam); ns=2*np.arange(N)+1; nu=ns+gam; R=rtab(np.r_[e-1,nu],2*N-1); B=Btab(np.r_[e-1,nu],ns); w=np.r_[g,P]
    return np.r_[B@w, 2+R[ns]@w], R, B
def solve(e,g,N,it=12,verbose=False,start=None):
    gam=np.zeros(N); P=2*np.ones(N)
    if start is not None: k=min(N,len(start[0])); gam[:k]=start[0][:k]; P[:k]=start[1][:k]
    ns=2*np.arange(N)+1
    for i in range(it):
        F,R,B=residual(gam,P,e,g); h=1e-5; nu=ns+gam
        Bp=(Btab(nu+h,ns)-Btab(nu-h,ns))/(2*h); Rp=(rtab(nu+h,2*N-1)[ns]-rtab(nu-h,2*N-1)[ns])/(2*h)
        J=np.block([[Bp*P,B[:,1:]],[Rp*P,R[ns][:,1:]]]); d=np.linalg.solve(J,-F); mx=np.abs(d).max(); d=d*min(1,.3/mx); gam=gam+d[:N]; P=P+d[N:]
        if np.abs(gam).max()>1.9: raise ValueError('left the region')
        if verbose: print(i,np.abs(F).max(),np.abs(d).max())
        if np.abs(d).max()<1e-13: break
    return gam,P,F
def blockG(D,z):
    """a(D) G_D(z) for p = 1  = 2(2D-1) Q_(D-1)(2/z-1)"""
    import mpmath as mp
    D=mp.mpf(D); z=mp.mpf(z); return mp.gamma(D)**2/mp.gamma(2*D-1)*z**D*mp.hyp2f1(D,D,2*D,z)
def crossing(gam,P,e,g,z):
    import mpmath as mp
    f=lambda z: (1+g*blockG(e,z)+mp.fsum(float(P[j])*blockG(2*j+2+float(gam[j]),z) for j in range(len(gam))))/z
    return f(z),f(1-z)
