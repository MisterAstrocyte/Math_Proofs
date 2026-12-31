
# s=5/2: five orbits, five scalar conditions; exact rational solution and sign check
import os, sys, time
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from strengths import *
from fractions import Fraction as Fr
from itertools import permutations
H3=fmpq(3,2)+fmpq(1,10**40)
def Q(x): x=Fr(x); return fmpq(x.numerator,x.denominator)
def fl(x):
    p,q=int(x.p),int(x.q); k=max(0,q.bit_length()-300); return float(p>>k)/float(q>>k) if k else p/q
def strengths(orb,s,tw,l):
    """strength of the orbit sum (distinct permutations) at twist tw, spin l"""
    tot=fmpq(0)
    for (a,b,c) in set(permutations(orb)):
        A=Fr(s)-a
        if A==0: continue
        n=Fr(tw)/2-A
        if n<0 or n.denominator!=1: continue
        tot+=pol(int(n),l,Q(A),H3)(Q(c)-Q(A)/2)
    return tot
def solve(M,r):
    n=len(M); M=[row[:]+[r[i]] for i,row in enumerate(M)]
    for i in range(n):
        p=max(range(i,n),key=lambda j:abs(M[j][i])); M[i],M[p]=M[p],M[i]
        assert M[i][i]!=0
        for j in range(n):
            if j!=i:
                f=M[j][i]/M[i][i]; M[j]=[x-f*y for x,y in zip(M[j],M[i])]
    return [M[i][n]/M[i][i] for i in range(n)]
def rat(x,maxd=10**9):
    return Fr(int(x.p),int(x.q)).limit_denominator(maxd)
def run(s,orbs,scal,KMAX,LMAX,show=8):
    t0=time.time(); s=Fr(s); gffo=(s,Fr(0),Fr(0))
    M=[[strengths(o,s,d,0) for o in orbs] for d in scal]; r=[-strengths(gffo,s,d,0) for d in scal]
    x=solve(M,r)
    print('s=%s'%s,'coefficients:',{tuple(str(y) for y in o):str(rat(c)) for o,c in zip(orbs,x)})
    tws=sorted(set(2*(s-a)+2*n for o in list(orbs)+[gffo] for a in o if s-a>0 for n in range(0,KMAX)))
    tws=[tw for tw in tws if tw<=2*KMAX]
    neg=[];tab=0
    for tw in tws:
        v=[strengths(gffo,s,tw,l)+sum((c*strengths(o,s,tw,l) for o,c in zip(orbs,x)),fmpq(0)) for l in range(0,LMAX+1,2)]
        v=[fl(y) for y in v]
        if tab<show: print('   twist %s'%tw,['%.4g'%y if abs(y)>1e-25 else '0' for y in v[:6]]); tab+=1
        neg+=[(str(tw),2*i,y) for i,y in enumerate(v) if y<-1e-25]
    print('   negative:',neg[:8],len(neg),'of',len(tws)*(LMAX//2+1),' %.0fs'%(time.time()-t0),flush=True)
F=Fr
run(F(5,2),[(F(2),F(3,2),F(-1)),(F(2),F(1,2),F(0)),(F(3,2),F(1),F(0)),(F(3,2),F(1,2),F(1,2)),(F(1),F(1),F(1,2))],[1,2,3,4,5],10,20)
# general s between 2 and 3 with the lines m=(s+1)/2 : try the pattern of s=3
