
# strengths p_{n,l}^{(A)}(C) of u^A v^{-C} in d dimensions, as polynomials in tau = C - A/2, exact rational arithmetic
# Casimir recursion:  (T - mu) p_n^{(A)} = S p_{n-1}^{(A+1)},
#  T p = (A/2+t)^2 (p(t+1)-p(t)) + (A/2-t)^2 (p(t-1)-p(t)),   S q = (A/2-t)^2 q(t-1/2) + (A/2+t)^2 q(t+1/2)
#  mu_{n,l} = l(l+2A-1) + 2n(n+l+2A-h),  h=d/2
from flint import fmpq, fmpq_poly
from functools import lru_cache
from math import comb
def rf(a,n):
    r=fmpq(1)
    for i in range(n): r*= (a+i)
    return r
X=fmpq_poly([0,1])
def shift(p,s): return p(fmpq_poly([s,1])) if p.degree()>=0 else p
def Tmono(k,A):
    q=X**k
    c=fmpq_poly([A/2,1]); b=fmpq_poly([A/2,-1])
    return c*c*(shift(q,fmpq(1))-q)+b*b*(shift(q,fmpq(-1))-q)
cacheT={}
def Tm(k,A):
    key=(k,A)
    if key not in cacheT: cacheT[key]=Tmono(k,A)
    return cacheT[key]
cacheP={}
def pol(n,l,A,h):
    """polynomial in t; block normalised u^{(D-l)/2}(1-v)^l"""
    key=(n,l,A,h)
    if key in cacheP: return cacheP[key]
    if n==0:
        rhs=fmpq_poly([0]); mu=l*(l+2*A-1)
        # top coefficient: C^l/l!  (y^l coefficient of (1-y)^{-C} has top C^l/l!)
        top=fmpq(1)
        for i in range(1,l+1): top/=i
        deg=l
    else:
        q=pol(n-1,l,A+1,h)
        c=fmpq_poly([A/2,1]); b=fmpq_poly([A/2,-1])
        rhs=b*b*shift(q,fmpq(-1,2))+c*c*shift(q,fmpq(1,2))
        mu=l*(l+2*A-1)+2*n*(n+l+2*A-h)
        deg=l+2*n; top=None
    p=fmpq_poly([0]); res=rhs   # want (T-mu)p = rhs
    for k in range(deg,-1,-1):
        d=k*(k+2*A-1)-mu
        if n==0 and k==deg: c0=top
        else:
            rk=res[k] if res.degree()>=k else fmpq(0)
            if d==0:
                if rk!=0: raise ZeroDivisionError('resonance %s'%(key,))
                c0=fmpq(0)
            else: c0=rk/d
        if c0!=0:
            p+=c0*X**k
            res-= c0*(Tm(k,A)-mu*X**k)
    assert res.degree()<0 or res==0, (key,res)
    cacheP[key]=p
    return p
def gff(n,l,A,h):
    """half of the generalized free strength (without 1+(-1)^l)"""
    f=1
    for i in range(1,n+1): f*=i
    for i in range(1,l+1): f*=i
    return rf(A-h+1,n)**2*rf(A,l+n)**2/(f*rf(l+h,n)*rf(2*A+n-2*h+1,n)*rf(2*A+2*n+l-1,l)*rf(2*A+n+l-h,n))
