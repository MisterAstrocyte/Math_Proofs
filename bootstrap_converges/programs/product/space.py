"""Blocks in three dimensions as sums over layers:  G_{D,l}(z,zb) = N_l sum_n sum_j B_nj s^D (2s)^n P_j(c),  s=sqrt(z zb), c=(z+zb)/(2s),  B_0l=1, N_l = 4^l l!^2/(2l)!,
so that G -> z^((D-l)/2) zb^((D+l)/2) for z << zb << 1 (normalization of Simmons-Duffin 2017).  The numbers B_nj >= 0 follow from the Casimir equation."""
import numpy as np, math
from scipy.special import gammaln
def layers(D,l,nmax):
    B={l:1.0}; out=[B]
    for n in range(1,nmax+1):
        E=D+n-1; N={}
        for j in range(max(0,l-n),l+n+1):
            if (j-l-n)%2: continue
            if n==1 and j==l-1: N[j]=(D-(l+1))*l/(4*(2*l+1)); continue
            s=0.
            if j-1 in B and j>0: s+=(E+j-1)**2*B[j-1]*j/(2*j-1)
            if j+1 in B: s+=(E-(j+2))**2*B[j+1]*(j+1)/(2*j+3)
            N[j]=s/(2*(2*n*D+n*n-3*n+j*(j+1)-l*(l+1)))
        B=N; out.append(B)
    return out
def legendre(c,J):
    P=[np.ones_like(c),c]
    for j in range(1,J): P.append(((2*j+1)*c*P[j]-j*P[j-1])/(j+1))
    return P
def block(D,l,z,zb,nmax=None,tol=1e-15):
    z=np.asarray(z,float); zb=np.asarray(zb,float); s=np.sqrt(z*zb); c=(z+zb)/(2*s); m=max(float((np.maximum(z,zb)).max()),.05); nmax=nmax or int(min(400,60+math.log(tol)/math.log(m)))
    P=legendre(c,l+nmax+1); G=0
    for n,B in enumerate(layers(D,l,nmax)): G=G+(2*s)**n*sum(b*P[j] for j,b in B.items())
    return G*s**D*math.exp(l*math.log(4)+2*gammaln(l+1)-gammaln(2*l+1))
