"""walk.py: the exact completions on a line through a random walk (birth-death chain) on the ladder of the heavy fields 2s+m, m = 0,1,2,...
rates up A_m = (m+1)(2s+m)(4s+m-1)/(2N), down C_m = m(2s+m-1)(4s+m-2)/(2N), N = 4s+2m-1.  For a field D put lam = D(D-1), sig = (2D-1) sin(pi(D-2s))/pi.  Then
r_m(D) = U_m + (-1)^m sig/((2s+m-D)(2s+m+D-1)),   A_m(U_(m+1)-U_m) - C_m(U_m-U_(m-1)) - lam U_m = (-1)^m sig,  U -> 0 (D > 1/2).
R_m = 1 + sum p_i r_m(D_i) >= 0 for all m  <=>  exact solution with the fields 0, D_i and 2s+m.   Ordinary numbers."""
import numpy as np
from scipy.linalg import solve_banded
def rates(s,M):
    m=np.arange(M+1.); N=4*s+2*m-1; return (m+1)*(2*s+m)*(4*s+m-1)/(2*N), m*(2*s+m-1)*(4*s+m-2)/(2*N)
def table(s,Ds,M,extra=400):
    Ds=np.atleast_1d(np.asarray(Ds,float)); K=M+extra+int(3*Ds.max()); A,C=rates(s,K); m=np.arange(K+1.); sg=(-1.)**m; R=np.empty((M+1,len(Ds)))
    for j,D in enumerate(Ds):
        lam=D*(D-1); d=D-2*s; k=round(d); si=(-1.)**k*np.sin(np.pi*(d-k)); sig=(2*D-1)*si/np.pi
        ab=np.zeros((3,K+1)); ab[0,1:]=A[:-1]; ab[1]=-(A+C+lam); ab[2,:-1]=C[1:]; b=sg*sig
        ab[1,-1]+=-A[-1]          # last row: U_(K+1) = - U_K (alternating)
        U=solve_banded((1,1),ab,b)[:M+1]; x=2*s+m[:M+1]-D; q=np.empty(M+1)
        with np.errstate(divide='ignore',invalid='ignore'): q=sg[:M+1]*sig/(x*(2*s+m[:M+1]+D-1))
        if 0<=k<=M and abs(d-k)<1e-7: q[k]=-(1-(np.pi*(d-k))**2/6)*(2*D-1)/(2*s+k+D-1)
        R[:,j]=U+q
    return R
if __name__=='__main__':
    print(np.round(table(.5,[1.5,15.5,3.,4.0000001],12),6))
    for s in (.5,.8):
        for M in (400,1200): print(s,table(s,[1.3,2.7],6,extra=M).T)
