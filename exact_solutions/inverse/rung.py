"""rung.py: the linearized crossing equations on a line in the basis of the rungs p+m (the walker basis of paper 3).
A unit field at D costs r_m(D) on the rung m.  Here: r_m(D) and its first two derivatives in D, for all m <= M, by the tridiagonal system (eq. rec of the paper), ordinary numbers.
Solution mu = {(D_n, P_n)}, R_m = 1 + kappa (-1)^m + sum P_n r_m(D_n) = 0 for all m.   Linear part:  dR_m = dkappa (-1)^m + sum P_n (x_n r_m(D_n) + y_n r_m'(D_n)),  x = dP/P, y = dD."""
import numpy as np
from scipy.linalg import solve_banded
def rates(p,K):
    m=np.arange(K+1.); N=2*(2*p+2*m-1); return (m+1)*(p+m)*(2*p+m-1)/N, m*(p+m-1)*(2*p+m-2)/N
def rm(p,D,M,extra=600,second=False):
    """r_m(D), r_m'(D) (and r_m''(D)) for m = 0..M"""
    K=int(M+extra+4*D); A,C=rates(p,K); m=np.arange(K+1.); sg=(-1.)**m; lam=D*(D-1); l1=2*D-1; d=D-p; k=int(round(d)); e=d-k; sk=(-1.)**k
    S,Cs=sk*np.sin(np.pi*e),sk*np.cos(np.pi*e)
    si=(2*D-1)*S/np.pi; s1=2*S/np.pi+(2*D-1)*Cs; s2=4*Cs-(2*D-1)*np.pi*S
    ab=np.zeros((3,K+1)); ab[0,1:]=A[:-1]; ab[1]=-(A+C+lam); ab[2,:-1]=C[1:]; ab[1,-1]+=-A[-1]
    U=solve_banded((1,1),ab,sg*si); U1=solve_banded((1,1),ab,sg*s1+l1*U); n=np.arange(M+1.)
    # second term: -(2D-1)/(p+m+D-1) sinc(D-p-m) = (-1)^m (2D-1) S/pi /((p+m-D)(p+m+D-1))
    u=d-n; g=(2*D-1)/(p+n+D-1); g1=2/(p+n+D-1)-(2*D-1)/(p+n+D-1)**2; g2=-4/(p+n+D-1)**2+2*(2*D-1)/(p+n+D-1)**3
    f=np.sinc(u); near=np.abs(u)<1e-3; uu=np.where(near,1.,u); sn,cn=np.sin(np.pi*u),np.cos(np.pi*u)
    f1=np.where(near,-np.pi**2*u/3+np.pi**4*u**3/30,(cn-np.sinc(u))/uu); f2=np.where(near,-np.pi**2/3+np.pi**4*u*u/10,-(np.pi*sn)/uu-2*f1/uu)
    r=U[:M+1]-g*f; r1=U1[:M+1]-g1*f-g*f1
    if not second: return r,r1
    U2=solve_banded((1,1),ab,sg*s2+2*l1*U1+2*U); return r,r1,U2[:M+1]-g2*f-2*g1*f1-g*f2
def columns(p,Ds,M,second=False):
    X=[rm(p,D,M,second=second) for D in Ds]; return [np.array([x[i] for x in X]).T for i in range(len(X[0]))]
if __name__=='__main__':
    # tests: finite differences, and the crossing equation itself with blocks
    p,D=1.6,2.42; r,r1,r2=rm(p,D,12,second=True); h=1e-4; a,b=rm(p,D+h,12)[0],rm(p,D-h,12)[0]; print('r  ',np.round(r[:8],6)); print('slope error',np.abs((a-b)/(2*h)-r1).max(),' second',np.abs((a-2*r+b)/h**2-r2).max())
    p,D=1.6,4.6; r,r1,r2=rm(p,D,12,second=True); a,b=rm(p,D+h,12)[0],rm(p,D-h,12)[0]; print('at a rung: r',np.round(r[:6],6),'slope error',np.abs((a-b)/(2*h)-r1).max(),' second',np.abs((a-2*r+b)/h**2-r2).max())
    from mpmath import mp,mpf,hyp2f1,gamma
    mp.dps=25
    G=lambda D,z: mpf(z)**D*hyp2f1(D,D,2*D,z)
    fa=lambda D,p: gamma(D)**2*gamma(D+p-1)/(gamma(p)**2*gamma(2*D-1)*gamma(D-p+1))
    p,D=1.6,2.42; M=70; r=rm(p,D,M)[0]
    def W(z): return mpf(z)**(-p)*(fa(D,p)*G(D,z)+sum(fa(p+m,p)*float(r[m])*G(p+m,z) for m in range(M+1)))
    print('W(.3)-W(.7) =',W(.3)-W(.7),'  W(.3) =',W(.3))
