
# s=3, d=3: exact checks for Theorem 4
import os, sys, time
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from strengths import *
from branch import coefs, conn, branch, poch
from functools import lru_cache
t0=time.time()
half=fmpq(1,2)
from integer_strengths import mk
t=fmpq(45,41); gam=fmpq(30,41)
g3,mu3,fam3,S3,V3=mk(fmpq(3,2))
g4,mu4,fam4,S4,V4=mk(fmpq(2))
def fl(x):
    p,q=int(x.p),int(x.q); k=max(0,q.bit_length()-300); return float(p>>k)/float(q>>k) if k else p/q
KM,LM=24,40
# 1. closed form of V in d=4
def Nj(j): return poch(fmpq(1),j-1)**2/poch(fmpq(1),2*j-2)
bad=0
for k in range(3,KM+1):
    for l in range(0,LM+1,2):
        a,b=k-1,k+l; Ja,Jb=a*(a-1),b*(b-1)
        ref=Nj(a)*Nj(b)*Ja*Jb*(fmpq(Jb-Ja,2)-2*(-1)**a)
        if ref!=V4(k,l): bad+=1
        if 2*g4(k-3,l,3)!=Nj(a)*Nj(b)*Ja*Jb*fmpq(Jb-Ja,2): bad+=1
print('1. closed 4d form of V and of the free part: bad',bad)
# 2. scalar branching formula and theta_n = 9/350 bound
bad=0
B=branch(fmpq(6),0,6)
for n in range(0,7):
    th=poch(half,n)*poch(fmpq(3,2),n)*poch(fmpq(3),n)*poch(fmpq(2),n)/(poch(fmpq(5),n)*poch(fmpq(7,2),n)*poch(fmpq(5,2),n)*poch(fmpq(4),n))
    if B[(n,0)]!=th*g3(n,0,3): bad+=1
print('2. B_{n,0}(6,0) = theta_n g_{n,0}(3): bad',bad)
# 3. V in d=3 >= g(3) - delta_{l0} B, and the bound |p^(2)(1)| <= g(2), and R
bad3=bad4=bad5=0
for k in range(3,KM+1):
    for l in range(0,LM+1,2):
        n=k-3
        th=poch(half,n)*poch(fmpq(3,2),n)*poch(fmpq(3),n)*poch(fmpq(2),n)/(poch(fmpq(5),n)*poch(fmpq(7,2),n)*poch(fmpq(5,2),n)*poch(fmpq(4),n))
        if V3(k,l)<g3(n,l,3)-(th*g3(n,0,3) if l==0 else 0): bad3+=1
        m=k-2
        if abs(fam3(m,l,2)[1])>g3(m,l,2): bad4+=1
        R=m*(m+2)*(m+l+half)*(m+l+fmpq(5,2))/9
        if g3(m-1,l,3)!=R*g3(m,l,2): bad5+=1
print('3. V(3d) bound: bad',bad3,'; Cauchy-Schwarz: bad',bad4,'; ratio R: bad',bad5)
# 4. strengths
print('4. S(1..4, l=0):',[str(S3(k,0,t,gam)) for k in range(1,5)])
bad=0
for l in range(0,41,2):
    y=(l+1)*(l+2)
    if S3(2,l,t,gam)!=2*t*g3(0,l,2)*fmpq((3*y+1)*(y-2),3*y*(4*y+1)): bad+=1
print('   closed form for twist 4: bad',bad)
mn=min(S3(k,l,t,gam) for k in range(1,KM+1) for l in range(0,LM+1,2))
print('   smallest strength for twist <= %d, l <= %d: %s'%(2*KM,LM,mn),' %.0fs'%(time.time()-t0))
neg=[(2*k,l) for k in range(1,41) for l in range(0,61,2) if S3(k,l,t,gam)<0]
print('   negative strengths for twist <= 80, l <= 60:',neg,' %.0fs'%(time.time()-t0))
print('   table (twist, l=0,2,4,6):')
for k in range(1,7): print('   ',2*k,['%.6g'%fl(S3(k,l,t,gam)) for l in (0,2,4,6)])
# 5. independent test: expand both sides in r^E x (Legendre) and compare all coefficients exactly up to level ME
ME=14
def gegen(C,j):   # (1-2 r eta + r^2)^(-C) = sum r^j C_j^(C)(eta); returns coefficients in x^(j-2k), x=e^{i theta}
    return [poch(fmpq(C),k)*poch(fmpq(C),j-k)/(poch(fmpq(1),k)*poch(fmpq(1),j-k)) for k in range(j+1)]
def to_leg(vec,j):  # sum_k vec[k] x^(j-2k) -> monic Legendre f_i
    vec=list(vec); out={}
    for k in range(0,j//2+1):
        i=j-2*k; c=vec[k]; out[i]=c
        if c!=0:
            f=[poch(half,q)*poch(half,i-q)*poch(fmpq(1),i)/(poch(fmpq(1),q)*poch(fmpq(1),i-q)*poch(half,i)) for q in range(i+1)]
            for q in range(i+1): vec[k+q]-=c*f[q]
    return out
from itertools import permutations
def test(s,orbs,strength,twists):
    L={}
    for orb,w in orbs:
        for (a,b,c) in set(permutations(orb)):
            A=s-a
            if A==0: continue
            for j in range(0,ME+1):
                E=2*A+j
                if E>ME: break
                for i,x in to_leg(gegen(c,j),j).items(): L[(E,i)]=L.get((E,i),fmpq(0))+w*x
    for tw in twists:
        for l in range(0,ME+1):
            if tw+l>ME: break
            P=strength(tw,l) if l%2==0 else fmpq(0)
            if P==0: continue
            D=fmpq(tw+l)
            for M in range(0,ME-tw-l+1):
                for i,x in coefs(D,l,half,M).items(): L[(tw+l+M,i)]=L.get((tw+l+M,i),fmpq(0))-P*x
    return len(L),sum(1 for v in L.values() if v!=0)
print('5. s=3: number of coefficients compared, number of differences:',test(3,[((3,0,0),fmpq(1)),((2,2,-1),t),((2,1,0),-t),((1,1,1),-gam)],lambda tw,l:S3(tw//2,l,t,gam),range(2,ME+1,2)),' %.0fs'%(time.time()-t0))
