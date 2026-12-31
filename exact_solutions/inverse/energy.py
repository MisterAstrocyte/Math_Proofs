"""energy.py: test of the two energy identities (proof that the inverse on the line exists).
k = z^-p h symmetric, h = a(D)G_D + sum over the free places of 2 (x_n a G + y_n d/dD (a G)):  the exact answer to one new field at D, from the basis of the rungs.
On (0,1):  u = k,  v = z^-p sum 2 y_n a G,  j = z^-p a(D) G_D;   k_2(z) = (1-z)^-p k_+(1/(1-z)) = -u + i pi v + (1+e^(-i pi (D-p))) j   (without the new field: the relation of the proof).
Cauchy: (I) int g [k_1^2 + 2 Re(e^(i pi a) conj(k_2)^2)] = 0,  (II) int over the real line of g k (k|R) = 0,   g = (z(1-z))^a, a = 2(p-1)/3."""
import numpy as np
from mpmath import mp, mpf, hyp2f1, gamma, loggamma, exp, sin, cos, pi, log, diff
from scipy.special import hyp2f1 as H, gammaln
from rung import rm
from line1 import fermion
import sys
from scipy.special import digamma
def F0(D,w,q1):
    """2F1(1/2,D;D+1/2;w) = 2 Gamma(D+1/2)/(Gamma(1/2)Gamma(D)) int_0^oo (1+(1-w) sinh^2 s)^-D ds (trapezoidal rule), used for w > 0.8"""
    m=w>.8; o=np.empty_like(w); o[~m]=H(.5,D,D+.5,w[~m]); q=q1[m][:,None]; S=np.arcsinh(np.sqrt(np.expm1(42/D)/q)); t=np.linspace(0,1,401)[None,:]; f=np.exp(-D*np.log1p(q*np.sinh(S*t)**2)); I=S[:,0]*(f.sum(1)-f[:,0]/2-f[:,-1]/2)/400
    o[m]=2*np.exp(gammaln(D+.5)-gammaln(.5)-gammaln(D))*I; return o
def test(p,D,Nf=260,K=200):
    Ds,X,Y=fermion(p,Nf,2*Nf-1); r=rm(p,D,2*Nf-1)[0]; z_=np.linalg.solve(np.hstack([X,Y]),-r); x,y=z_[:Nf],z_[Nf:]
    # Gauss-Jacobi like substitution: z = sin^2
    M=600; t,w=np.polynomial.legendre.leggauss(M); th=(t+1)*np.pi/4; w=w*np.pi/4; z=np.sin(th)**2; w=w*2*np.sin(th)*np.cos(th); cz=np.cos(th)
    def aG(D):          # a(D) G_D(z) z^-p, vector; blocks through the radial variable: G = (4 rho)^D 2F1(1/2,D;D+1/2;rho^2)
        rho=z/(1+cz)**2;  la=2*gammaln(D)+gammaln(D+p-1)-2*gammaln(p)-gammaln(2*D-1)-gammaln(D-p+1); return np.exp(la+D*np.log(4*rho)-p*np.log(z))*F0(D,rho**2,4*cz/(1+cz)**2)
    e=1e-4; j=aG(D); u=j.copy(); v=np.zeros(M); K=min(Nf,K)
    for n in range(K):
        a,b,c=aG(Ds[n]),aG(Ds[n]+e),aG(Ds[n]-e); u+=2*(x[n]*a+y[n]*(b-c)/(2*e)); v+=2*y[n]*a
    sym=np.max(np.abs(u-u[::-1])[60:-60]); u=(u+u[::-1])/2 if False else u; a=2*(p-1)/3; g=(z*(1-z))**a; k2=-u+1j*np.pi*v+(1+np.exp(-1j*np.pi*(D-p)))*j
    I=lambda f:np.sum(w*g*f); k3=np.conj(k2[::-1])     # k_+(1-1/z) = z^p conj(k_2(1-z))
    one=[I(u**2),I(np.exp(-1j*np.pi*a)*k2**2),I(np.exp(1j*np.pi*a)*k3**2)]; two=[I(u*k2),I(np.exp(-1j*np.pi*a)*np.exp(1j*np.pi*p)*k2*k3),I(np.exp(1j*np.pi*a)*k3*u)]
    print('p=%.3f D=%.2f  symmetry of k %.1e   (I) sum %s of terms %s    (II) sum %s of terms %s'%(p,D,sym,np.round(sum(one),7),np.round(one,4),np.round(sum(two),7),np.round(two,4)))
if __name__=='__main__':
    for p,D in ((1.,1.5),(1.,4.6),(1.2,2.9),(1.4,1.9)):
        for K in (50,100,200,400): print('fields used',K,end='  '); test(p,D,Nf=600,K=K)
    f=lambda t:(4*np.cos(2*t)*np.cos(t)-1)*np.cos(2*t)-(np.sin(2*t)-np.cos(2*t)*np.sin(t))**2
    from scipy.optimize import brentq
    t0=brentq(f,.3,.7); print('positive for theta < %.6f, p < %.6f; smallest value of f on [0,.52]: %.4f'%(t0,1+3*t0/np.pi,min(f(np.linspace(0,.52,5001)))))
