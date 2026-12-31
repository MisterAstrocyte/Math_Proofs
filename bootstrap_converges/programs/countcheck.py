"""countcheck.py   strict check (balls) of one certificate that uses counting only.
Assumptions about a solution of the crossing equation of <ssss> in three dimensions (unitary, identical fields with size ds, all strengths >= 0):
  spin 0: at most one field below 3;   spin 2: at most the stress tensor (size 3) below 11/2;   spin 4, 6, ...: nothing (fam=False), or no field with size between l+17/16 and l+12/5 for l=4,...,32 (fam=True).
No high-spin formula, no published number enters.  A certificate proves that no such solution has ds in [d0-h,d0+h] and its low field with spin 0 in [e0,e1],
or, with a slope k: with size of that field minus k*(ds-d0) in [e0,e1] (then this range has to lie inside one cell of the table)."""
import sys, os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from tail import *
import math
FAM=fmpq(17,16); GP=fmpq(12,5); G2=fmpq(11,2); LM=32
def windows(l,lo,hi,e0,e1,fam=True):
    """allowed parts of the cell [lo,hi] of spin l; fam=False: nothing is assumed about the families of spin 4, 6, ..."""
    if l==0: iv=[(e0,e1),(fmpq(3),fmpq(10**6))]
    elif l==2: iv=[(G2,fmpq(10**6))]
    elif l<=LM and fam: iv=[(fmpq(l+1),l+FAM),(l+GP,fmpq(10**6))]
    else: iv=[(fmpq(l+1),fmpq(10**6))]
    return [(max(lo,a),min(hi,b)) for a,b in iv if max(lo,a)<min(hi,b)]
class CountChecker(TailChecker):
    fam=True
    @staticmethod
    def shear(P,k,Y,hh):
        """P[j][q]: coefficients of x^q y^j; returns those of P(x+k y, y); powers of y above Y go into the last ball"""
        K=len(P[0]); R=[[arb(0)]*K for _ in range(Y+1)]; k=arb(k)
        for j in range(Y+1):
            for q in range(K):
                for m in range(q+1):                      # x^(q-m) (k y)^m C(q,m)
                    c=P[j][q]*k**m*math.comb(q,m); t=j+m
                    if t<=Y: R[t][q-m]=R[t][q-m]+c
                    else: R[Y][q-m]=R[Y][q-m]+arb(0,(arb(c.abs_upper())*hh**(t-Y)).abs_upper())
        return R
    def check(s,al,d0,h,e0,e1,k=fmpq(0),Y=3):
        """al: exact numbers; d0,h,e0,e1,k: fractions"""
        s.fail=None; s.fails=[]; s.cnt=0; s.cmax=getattr(s,'cmax',40000); b=s.bvec(al,d0,h,Y); hh=arb(arb(h).abs_upper()); n=len(s.ix); B=arb_mat([[b[i][k] for k in range(Y+1)] for i in range(n)]); V=s.C*B
        idv=arb_mat([gterm(s.L,s.G,arb(0),arb(0))])*B; t=idv[0,0]-sum((arb(idv[0,k].abs_upper())*hh**k for k in range(1,Y+1)),arb(0)); s.idval=t
        if not t>0: s.fail='identity'; return False
        if k!=0:
            r=abs(k)*h; c=[i for i,(l,lo,hi) in enumerate(s.cells) if l==0 and lo<=e0-r and e1+r<=hi]; assert len(c)==1,'the range has to lie inside one cell'
            c=c[0]; o=s.off[c]; mid=(s.cells[c][1]+s.cells[c][2])/2; P=s.shear([[V[o+j,q] for j in range(s.K+1)] for q in range(Y+1)],k,Y,hh)
            if not s.pos(P,float(e0-mid)-1e-12,float(e1-mid)+1e-12,hh): s.fail=('field',0,float(mid)+(s.fail[0] if s.fail else 0)); s.fails.append(s.fail); return False
        for c,(l,lo,hi) in enumerate(s.cells):
            iv=[(lo,hi)] if lo==hi else windows(l,lo,hi,e0 if k==0 else fmpq(3),e1 if k==0 else fmpq(3),s.fam)          # lo==hi: the stress tensor
            if not iv: continue
            o=s.off[c]; q=s.K+1 if lo!=hi else 1; P=[[V[o+j,k] for j in range(q)] for k in range(Y+1)]; mid=(lo+hi)/2
            for x,y in iv:
                if not s.pos(P,float(x-mid)-1e-12,float(y-mid)+1e-12,hh): s.fail=('field',l,float(mid)+(s.fail[0] if s.fail else 0)); s.fails.append(s.fail)
                if len(s.fails)>=25: return False
        if s.fails: return False
        return s.tailpart(B,hh,min(1.0,float(e0)),Y)
