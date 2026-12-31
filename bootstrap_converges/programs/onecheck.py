"""onecheck.py   strict check (balls) of a certificate that needs ONE assumption about a solution of the crossing equation of <ssss> in three dimensions (unitary, identical fields of size ds):
(T)  every field with spin 2, except the stress tensor (size 3), has size >= 11/2.
Any fields with spin 0 (size >= 1/2) and with spin 4, 6, 8, ... (size >= l+1) are allowed, in any number.
A certificate proves that no such solution has ds in [d0-h,d0+h].
With G4 = 251/50 a second assumption is used as well:   (F)  every field with spin 4 has size >= 5.02."""
import sys, os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from countcheck import *
class OneChecker(TailChecker):
    G2=fmpq(11,2); G4=fmpq(5); G0=fmpq(1,2)       # smallest allowed sizes: spin 2 behind T, spin 4, spin 0
    def check(s,al,d0,h,Y=3):
        s.fail=None; s.fails=[]; s.cnt=0; s.cmax=getattr(s,'cmax',40000); b=s.bvec(al,d0,h,Y); hh=arb(arb(h).abs_upper()); n=len(s.ix); B=arb_mat([[b[i][k] for k in range(Y+1)] for i in range(n)]); V=s.C*B
        idv=arb_mat([gterm(s.L,s.G,arb(0),arb(0))])*B; t=idv[0,0]-sum((arb(idv[0,k].abs_upper())*hh**k for k in range(1,Y+1)),arb(0)); s.idval=t       # the field 1
        if not t>0: s.fail='identity'; return False
        for c,(l,lo,hi) in enumerate(s.cells):                                                                 # every allowed field below ES (a cell with lo==hi is the stress tensor)
            a=lo if lo==hi else max(lo,s.G2) if l==2 else max(lo,s.G4) if l==4 else max(lo,s.G0) if l==0 else lo
            if lo!=hi and a>=hi: continue
            o=s.off[c]; q=s.K+1 if lo!=hi else 1; P=[[V[o+j,k] for j in range(q)] for k in range(Y+1)]; mid=(lo+hi)/2
            if not s.pos(P,float(a-mid)-1e-12,float(hi-mid)+1e-12,hh): s.fail=('field',l,float(mid)+(s.fail[0] if s.fail else 0)); s.fails.append(s.fail)
            if len(s.fails)>=25: return False
        if s.fails: return False
        return s.tailpart(B,hh,min(1.,float(s.G0.p)/float(s.G0.q)),Y)                                                                           # everything else, up to infinite sizes and spins
