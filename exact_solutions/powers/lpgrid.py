
import os, sys, json, time
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from strengths import *
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as Fr
H3=fmpq(3,2)+fmpq(1,10**24)       # d = 3 (tiny shift against resonances, numbers only)
def sf(x):
    p,q=int(x.p),int(x.q); k=max(0,q.bit_length()-300)
    return float(p>>k)/float(q>>k) if k else p/q
def Q(x): return fmpq(x.numerator,x.denominator)
def ev(p,t):   # value as float with scale
    return p(t)
def setup(s,N,amax=None,nmax=6,lmax=16,interior=True):
    """grid step 1/N ; s Fraction with s*N integer"""
    S=int(s*N); assert Fr(S,N)==s
    m=(s-Fr(1,2)) if amax is None else amax
    M=int((m*N).__floor__())
    orb=[]
    lo=S-2*M
    for a in range(M,lo-1,-1):
        for b in range(a,lo-1,-1):
            c=S-a-b
            if c<=b and c>=lo and a<=M: orb.append((a,b,c))
    return S,M,orb
def rows(S,N,M,orb,nmax,lmax):
    """returns list of (Atot(int units), l, vector over orbits, const from GFF) scaled"""
    from collections import defaultdict
    # families: dict a -> list of (C units, orbit index, mult)
    fam=defaultdict(list)
    for i,(a,b,c) in enumerate(orb):
        for (x,y,z) in set([(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)]):
            fam[x].append((z,i))
    fam[0]=fam[0]+[(S,-1),(0,-1)]
    amin=min(fam)
    out=[]
    alist=sorted(fam)
    targets=set()
    for a in alist:
        for n in range(nmax+1): targets.add(a-n*N)
    for at in sorted(targets,reverse=True):
        # complete only if all families a=at+n*N with n<=nmax are included: always include all
        fams=[(at+n*N,n) for n in range(0,nmax+1) if (at+n*N) in fam]
        # families with larger n than nmax
        if any(((x-at)%N==0 and (x-at)//N>nmax) for x in alist): continue
        for l in range(0,lmax+1,2):
            v=[fmpq(0)]*len(orb); g=fmpq(0); sc=fmpq(0)
            for (a,n) in fams:
                A=fmpq(S-a,N); p=pol(n,l,A,H3)
                for (C,i) in fam[a]:
                    val=p(fmpq(C,N)-A/2)
                    if i<0: g+=val
                    else: v[i]+=val
                    sc=max(sc,abs(val))
            if sc==0: continue
            out.append((at,l,[sf(x/sc) for x in v],sf(g/sc)))
    return out,fam
