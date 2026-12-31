
# checks of the ingredients of the no-go theorem (exact rational arithmetic)
import os, sys, time
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from strengths import *
def f(x): return float(int(x.p))/float(int(x.q)) if abs(int(x.p)).bit_length()<900 and int(x.q).bit_length()<900 else float(fmpq(int(x.p)>>max(0,int(x.q).bit_length()-200),int(x.q)>>max(0,int(x.q).bit_length()-200)))
def coef(D,l,nu):
    be=D+l
    g=be*be/(16*(be*be-1))
    Am=(nu*l/(l+nu-1)) if l>0 else fmpq(0)
    return Am,(D-l)/4,nu*g*(D-1)/(D-nu)
# 1. three-term formula  p_{1,l} = C p_{0,l+1} - [Am(l+2) p_{0,l+2} + A0(l+1) p_{0,l+1} + Ap(l) p_{0,l}]
t0=time.time(); bad=0; cnt=0
for h in (fmpq(3,2),fmpq(2),fmpq(5,4)):
    nu=h-1
    for A in (fmpq(1003,1000),fmpq(5,7),fmpq(17,9)):
        for l in range(0,13):
            p1=pol(1,l,A,h)
            for C in (fmpq(13,10),fmpq(-3,7),fmpq(2,5),A,fmpq(0)):
                P=lambda j: pol(0,j,A,h)(C-A/2)
                r=C*P(l+1)
                r-=coef(2*A+l+2,l+2,nu)[0]*P(l+2)+coef(2*A+l+1,l+1,nu)[1]*P(l+1)+coef(2*A+l,l,nu)[2]*P(l)
                cnt+=1
                if r!=p1(C-A/2): bad+=1
print('1. three-term formula: tests',cnt,'bad',bad,'%.1fs'%(time.time()-t0))
# 2. large spin ratio p_{1,l}^{(A)}(C)/p_{0,l}^{(A+1)}(C) -> (C - nu - B)/2, B=A-C
h=fmpq(3,2)
def p0(l,A,C):   # fast 3F2 sum, exact
    # (-1)^l (A)_l^2/(l!(2A+l-1)_l) 3F2(-l,2A+l-1,C;A,A;1)
    t=fmpq(1); S=fmpq(1)
    for k in range(l):
        t*=fmpq(k-l)*(2*A+l-1+k)*(C+k)/((A+k)**2*(k+1)); S+=t
    fac=fmpq(1)
    for i in range(l): fac*=(A+i)**2/(fmpq(i+1)*(2*A+l-1+i))
    return (-1)**l*fac*S
for A,C in ((fmpq(7,10),fmpq(11,10)),(fmpq(1,2),fmpq(3,2)),(fmpq(3,4),fmpq(1,2)),(fmpq(6,5),fmpq(7,5))):
    B=A-C; nu=h-1; out=[]
    for l in (20,80,320):
        P=lambda j: p0(j,A,C)
        r=C*P(l+1)-(coef(2*A+l+2,l+2,nu)[0]*P(l+2)+coef(2*A+l+1,l+1,nu)[1]*P(l+1)+coef(2*A+l,l,nu)[2]*P(l))
        out.append(round(f(r/p0(l,A+1,C)),5))
    print('2. A=%s C=%s ratio at l=20,80,320:'%(A,C),out,' limit',f((C-nu-B)/2))
# 3. free Majorana fermion: s=2, orbits {3/2,3/2,-1}: +1, {3/2,1/2,0}: -1
eps=fmpq(1,10**30)
def P_maj(n2,l,h=fmpq(3,2),s=fmpq(2)):
    """strength at twist n2 (integer), spin l ; resonances avoided by a tiny shift of h (error of order 1e-28)"""
    pts=[]
    from itertools import permutations
    for orb,c in (((fmpq(2),fmpq(0),fmpq(0)),1),((fmpq(3,2),fmpq(3,2),fmpq(-1)),1),((fmpq(3,2),fmpq(1,2),fmpq(0)),-1)):
        S=[]
        for q in permutations(orb):
            if q not in S: S.append(q)
        for q in S: pts.append((q,c))
    tot=fmpq(0)
    for (a,b,c_),w in pts:
        A=s-a
        if A==0: continue
        n=fmpq(n2)/2-A
        if n<0 or n.q!=1: continue
        tot+=w*pol(int(n.p),l,A,h)(c_-A/2)
    return tot
hh=fmpq(3,2)+eps
print('3. free Majorana: twist, strengths for l=0,2,4,6,8')
for tw in range(1,13):
    v=[P_maj(tw,l,hh) for l in range(0,10,2)]
    print('   twist',tw,['%.6g'%f(x) if abs(f(x))>1e-20 else '0' for x in v])
mn=min(f(P_maj(tw,l,hh)) for tw in range(1,25) for l in range(0,31,2))
print('   smallest value for twist<=24, l<=30: %.3g'%mn,' %.1fs'%(time.time()-t0))
print('   twist 1 closed form 8 l^2 (1/2)_l^2/(l!(l)_l):',[f(8*l*l*rf(fmpq(1,2),l)**2/(rf(fmpq(1),l)*rf(fmpq(l),l))) for l in (2,4,6,8)])
