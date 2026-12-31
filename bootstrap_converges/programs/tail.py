"""Certificates that use known high fields.  Hypothesis about a solution of the crossing equation of <ssss> in three dimensions (unitary, identical spins):
 (H1) for every spin l = 4, 6, ..., 32 the lowest field is the first one of the table, size and strength inside the errors (times `mult`), and all other fields have size >= l + GAP
 (H2) the other fields of the table with spin >= 4 are there, too (their strengths may be larger)
 nothing is assumed about spins 0, 2 and spins >= 34."""
import sys, os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import os
from cert import *
from table import *
GAP=2.4
def table(): return [r for r in SS0+SS1+EE0+REST if r[0]>=4]
def fr(x): return fmpq(round(x*10**9),10**9)
def dec(x):
    """a decimal number of the table as an exact fraction"""
    from fractions import Fraction
    q=Fraction(repr(x)); return fmpq(q.numerator,q.denominator)
def norm(l):
    """4^l l!^2/(2l)!"""
    r=fmpq(4)**l
    for i in range(1,l+1): r=r*fmpq(i,l+i)
    return r
def ivs(l,lo,hi,scal,gap2,lmax=32):
    """allowed parts of the cell [lo,hi] of spin l"""
    if l==0: return [(max(lo,a),min(hi,b)) for a,b in scal if max(lo,a)<min(hi,b)]
    g=gap2 if l==2 else fmpq(l)+fr(GAP) if l<=lmax else fmpq(l+1)
    return [(max(lo,g),hi)] if hi>g else []
class TailChecker(Checker):
    fail=None; dbg=False
    def check(s,al,d0,h,scal,mult=1.0,gap2=3,Y=3,tab_=None,ident=True):
        """al: exact numbers; ds in [d0-h,d0+h]; scal: list of intervals (fmpq) where fields with spin 0 are allowed; proves: no solution"""
        s.fail=None; s.fails=[]; s.cnt=0; s.cmax=getattr(s,'cmax',40000); b=s.bvec(al,d0,h,Y); hh=arb(arb(h).abs_upper()); n=len(s.ix); B=arb_mat([[b[i][k] for k in range(Y+1)] for i in range(n)]); gap2=fmpq(gap2)
        V=s.C*B; tot=[(arb_mat([gterm(s.L,s.G,arb(0),arb(0))])*B)[0,k] for k in range(Y+1)]; M=fmpq(round(mult*10**6),10**6)
        for l,D,eD,f,ef in (tab_ or table()):
            l=int(l); D,eD,f,ef=dec(D),dec(eD)*M,dec(f),dec(ef)*M; a,z=D-eD,D+eD; best=None
            for c,(lc,lo,hi) in enumerate(s.cells):
                if lc!=l or lo==hi or hi<a or lo>z: continue
                u,v=max(lo,a),min(hi,z); mid=(lo+hi)/2; c0=(u+v)/2; r=arb(0,arb((v-u)/2).abs_upper()); xb=arb(c0-mid)+r; o=s.off[c]; w=[]; p2=arb(2)**(-arb(c0)); pb=arb(2)**(-(arb(c0)+r)); ln2=arb(2).log()
                for k in range(Y+1):          # value at the centre plus slope (as a ball) times the half width: h(D) = 2^-D w(D), h' = 2^-D (w' - ln2 w)
                    t=arb(0); t1=arb(0); dt=arb(0); x0=arb(c0-mid)
                    for j in reversed(range(s.K+1)): t=t*x0+V[o+j,k]
                    for j in reversed(range(s.K+1)): dt=dt*xb+t1; t1=t1*xb+V[o+j,k]
                    w.append(p2*t+pb*(dt-ln2*t1)*r)
                best=w if best is None else [p.union(q) for p,q in zip(best,w)]
            lowp=max(fmpq(0),f-ef); P=(arb(lowp)**2).union(arb(f+ef)**2)*arb(norm(l))
            tot=[t+P*w for t,w in zip(tot,best)]
            if s.dbg: s.log.append((l,float(D),float((P*best[0]).mid()),float((P*best[0]).rad()),float((arb(f)**2*arb(norm(l))*best[0]).rad())))
        t=tot[0]-sum((arb(tot[k].abs_upper())*hh**k for k in range(1,Y+1)),arb(0)); s.idval=t
        if ident and not t>0: s.fail='identity'; return False
        for c,(l,lo,hi) in enumerate(s.cells):
            iv=[(lo,hi)] if lo==hi else ivs(l,lo,hi,scal,gap2)
            if lo==hi and gap2>3: iv=[(lo,hi)]
            if not iv: continue
            o=s.off[c]; q=s.K+1 if lo!=hi else 1; P=[[V[o+j,k] for j in range(q)] for k in range(Y+1)]; mid=(lo+hi)/2
            for x,y in iv:
                if not s.pos(P,float(x-mid)-1e-12,float(y-mid)+1e-12,hh): s.fail=('field',l,float(mid)+(s.fail[0] if s.fail else 0)); s.fails.append(s.fail)
                if len(s.fails)>=25: return False
        if s.fails: return False
        return s.tailpart(B,hh,min(1.0,float(min(a for a,_ in scal))) if scal else 1.0,Y)
