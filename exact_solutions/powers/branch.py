
# decomposition of 4d blocks into 3d blocks, exact:  G4_{D,l} = sum_{n,i} B_{n,i}(D,l) G3_{D+2n,i},  i=l,l-2,...
from flint import fmpq
from functools import lru_cache
half=fmpq(1,2)
def poch(a,n):
    r=fmpq(1)
    for i in range(n): r*=(a+i)
    return r
def lam(E,j,nu): return (E*(E-2*nu-2)+j*(j+2*nu))/2
def om(j,nu): return fmpq(j)*(j+2*nu-1)/((j+nu)*(j+nu-1)) if j>0 else fmpq(0)
@lru_cache(maxsize=None)
def coefs(D,l,nu,M):
    """dict j -> a_{M,j} for block (D,l) in d=2nu+2"""
    if M==0: return {l:fmpq(1)}
    prev=coefs(D,l,nu,M-1); out={}
    for j,a in prev.items():
        E=D+M-1
        out[j+1]=out.get(j+1,fmpq(0))+a*((E+j)/2)**2
        if j>=1:
            x=a*om(j,nu)*((E-j-2*nu)/2)**2
            if x!=0: out[j-1]=out.get(j-1,fmpq(0))+x
    res={}
    for j,x in out.items():
        den=lam(D+M,j,nu)-lam(D,l,nu)
        if x==0: continue
        res[j]=x/den
    return res
@lru_cache(maxsize=None)
def conn(j):
    """U_j = sum_i w_{j,i} f_i, f_i monic Legendre"""
    out={}
    f=fmpq(1)
    for k in range(0,j//2+1):
        i=j-2*k
        c=(2*i+1)*poch(fmpq(1),j-k)*poch(half,k)/(poch(fmpq(1),k)*poch(fmpq(3,2),j-k))
        out[i]=c*poch(half,i)/poch(fmpq(1),i)      # P_i = f_i (1/2)_i/i!
    return out
def branch(D,l,nmax):
    B={}
    for M in range(0,2*nmax+1):
        T={}
        for j,a in coefs(D,l,fmpq(1),M).items():
            for i,w in conn(j).items(): T[i]=T.get(i,fmpq(0))+a*w
        for (n,i),b in list(B.items()):
            for j,a in coefs(D+2*n,i,half,M-2*n).items(): T[j]=T.get(j,fmpq(0))-b*a
        for i,x in T.items():
            if x!=0:
                assert M%2==0,(M,i,x)
                B[(M//2,i)]=x
    return B
