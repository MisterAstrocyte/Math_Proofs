# strengths of power products with whole-number exponents (even spin), exact, by the Casimir recursion in C
#   p^A_{n,l}(C), C = 0..A, with p(0) = p(A) = g^A_{n,l}; S(k,l), V(k,l): Theorem 4, twist 2k, spin l
import os, sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from strengths import *
from functools import lru_cache
def mk(h):
    @lru_cache(maxsize=None)
    def g(n,l,A): return gff(n,l,fmpq(A),h) if n>=0 else fmpq(0)
    def mu(n,l,A): return fmpq(l*(l+2*A-1))+2*n*(n+l+2*A-h)
    @lru_cache(maxsize=None)
    def fam(n,l,A):
        if n<0: return [fmpq(0)]*(A+1)
        G=g(n,l,A); q=fam(n-1,l,A+1)
        if A==1: return [G,G]
        m=mu(n,l,A); N=A-1
        a=[fmpq((A-C)**2) for C in range(1,A)]; c=[fmpq(C*C) for C in range(1,A)]
        b=[-(a[i]+c[i]+m) for i in range(N)]
        d=[a[i]*q[i+1]+c[i]*q[i+2] for i in range(N)]
        d[0]-=a[0]*G; d[-1]-=c[-1]*G
        cp=[];dp=[]
        for i in range(N):
            den=b[i]-(a[i]*cp[i-1] if i else 0)
            cp.append(c[i]/den); dp.append((d[i]-(a[i]*dp[i-1] if i else 0))/den)
        x=[None]*N; x[-1]=dp[-1]
        for i in range(N-2,-1,-1): x[i]=dp[i]-cp[i]*x[i+1]
        return [G]+x+[G]
    def V(k,l):
        r=fmpq(0)
        if k>=3: r+=2*g(k-3,l,3)-2*fam(k-3,l,3)[2]
        if k>=4: r+=fam(k-4,l,4)[2]
        return r
    def S(k,l,t,gam):
        r=2*t*mu(k-1,l,1)*g(k-1,l,1)
        if k>=2: r-=gam*fam(k-2,l,2)[1]
        if k>=3: r+=2*g(k-3,l,3)-2*t*fam(k-3,l,3)[2]
        if k>=4: r+=t*fam(k-4,l,4)[2]
        return r
    return g,mu,fam,S,V
