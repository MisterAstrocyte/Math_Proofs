
# LP test with very large spins (floating numbers): strengths p_{0,l}, p_{1,l} from the three-term recurrence of the continuous Hahn polynomials
import sys, time, numpy as np
from math import lgamma, exp, log
from fractions import Fraction as Fr
from collections import defaultdict
from scipy.optimize import linprog
t0=time.time()
LMAX=10**6
cache={}
def table(A,C,ls):
    """(-1)^l 3F2(-l,2A+l-1,C;A,A;1) for the l in ls (sorted)"""
    key=(A,C)
    if key in cache: return cache[key]
    need=sorted(set(ls)); out={}
    a=float(A); c=float(C)
    pm=0.0; p=1.0; it=iter(need); nx=next(it)
    for n in range(0,need[-1]+1):
        while nx==n:
            out[n]=p
            try: nx=next(it)
            except StopIteration: nx=-1
        if nx<0: break
        if n==0:
            q=2*c/a-1.0      # (-1)^1 (1 - 2A C/A^2)
        else:
            An=(n+2*a-1)*(n+a)**2/((2*n+2*a-1)*(2*n+2*a))
            Cn=n*(n+a-1)**2/((2*n+2*a-2)*(2*n+2*a-1))
            # c P_n = -An P_{n+1} + (An - Cn) P_n + Cn P_{n-1};  p_n=(-1)^n P_n
            q=((c-An+Cn)*p+Cn*pm)/An
        pm,p=p,q
    cache[key]=out
    return out
def lognorm(A,l):   # log (A)_l^2/(l! (2A+l-1)_l)
    a=float(A)
    if l==0: return 0.0
    return 2*(lgamma(a+l)-lgamma(a))-lgamma(l+1)-(lgamma(2*a+2*l-1)-lgamma(2*a+l-1))
def coef(D,l,nu=0.5):
    be=D+l
    if l==0: return 0.0,D/4,nu*D*D/(16*(D+1)*(D-nu))
    return nu*l/(l+nu-1),(D-l)/4,nu*be*be*(D-1)/(16*(be*be-1)*(D-nu))
def rowvals(kind,A,C,l,ls,ref):
    """p_{0,l}^{(A)} or p_{1,l}^{(A)} divided by exp(ref)"""
    T=table(A,C,ls); a=float(A); c=float(C)
    if kind==0: return T[l]*exp(lognorm(A,l)-ref)
    f=lambda j: T[j]*exp(lognorm(A,j)-ref)
    return c*f(l+1)-(coef(2*a+l+2,l+2)[0]*f(l+2)+coef(2*a+l+1,l+1)[1]*f(l+1)+coef(2*a+l,l)[2]*f(l))
def test(s,N,M,lmaxs):
    S=int(s*N); lo=S-2*M
    orb=[(a,b,S-a-b) for a in range(M,lo-1,-1) for b in range(a,lo-1,-1) if lo<=S-a-b<=b]
    fam=defaultdict(list)
    for i,(a,b,c) in enumerate(orb):
        for (x,y,z) in set([(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)]): fam[x].append((z,i))
    fam[0]=fam[0]+[(S,-1),(0,-1)]
    allL=[0,2,4,6,8,10,14,20,28,40,60,100,160,250,400,640,1000,1600,2500,4000,6400,10000,16000,25000,40000,64000,100000]
    ls=sorted(set(x for l in allL for x in (l,l+1,l+2)))
    rowsL=[]
    for at in sorted(fam):
        if at+2*N in fam: continue                   # only complete with n<=1
        fams=[(at+n*N,n) for n in (0,1) if at+n*N in fam]
        for l in allL:
            Aref=Fr(S-at,N); ref=lognorm(Aref,l)
            v=np.zeros(len(orb)); g=0.0
            for a,n in fams:
                A=Fr(S-a,N)
                for C,i in fam[a]:
                    x=rowvals(n,A,Fr(C,N),l,ls,ref)
                    if i<0: g+=x
                    else: v[i]+=x
            sc=max(np.abs(v).max(),abs(g))
            rowsL.append((at,l,v/sc,g/sc))
    line=[i for i,o in enumerate(orb) if o[0]==M]
    res=[]
    for lm in lmaxs:
        Aeq=[];beq=[];Aub=[];bub=[]
        for at,l,v,g in rowsL:
            if l>lm: continue
            if l==0 and at==M: Aeq.append(v);beq.append(-g)
            else: Aub.append(-v);bub.append(g)
        best=0
        for i in line:
            for sg in (1,-1):
                c=np.zeros(len(orb)); c[i]=-sg
                r=linprog(c,A_ub=np.array(Aub),b_ub=np.array(bub),A_eq=np.array(Aeq),b_eq=np.array(beq),bounds=[(-1000,1000)]*len(orb),method='highs')
                if r.status==0: best=max(best,-r.fun)
                else: best=max(best,float('nan'))
        res.append('%.2e'%best)
    return res
lm=(10,100,1000,10000,100000)
print('largest possible |entry| on the line of the largest exponent when the lowest twist has no scalar; spins up to',lm)
for s,N,M in ((Fr(3,2),4,4),(Fr(3,2),4,3),(Fr(7,4),4,5),(Fr(7,4),4,4),(Fr(5,3),6,7),(Fr(11,6),6,8),(Fr(11,6),6,7),(Fr(2),4,6),(Fr(2),4,5),(Fr(9,4),4,7)):
    print('s=%s m=%s :'%(s,Fr(M,N)),test(s,N,M,lm),' %.0fs'%(time.time()-t0),flush=True)
