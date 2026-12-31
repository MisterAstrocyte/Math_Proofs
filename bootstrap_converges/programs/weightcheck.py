"""weightcheck.py   strict check (balls) of a weight certificate: a list of numbers a (36 equations of <ssss>) for which a(D,l) > 0 on EVERY allowed field, for all sizes of sigma in [d0-h,d0+h] at once.
There is no condition on the field 1.  The equation 0 = a(1) + sum P a(D,l) then bounds the total weight of all fields of every solution by one number.
Allowed: spin 0 from 1/2 on, T, spin 2 from G2 on (G2 = 3: everything that unitarity allows), spin l >= 4 from l+1 on."""
import sys, os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from onecheck import *
class WeightChecker(OneChecker):
    def check(s,al,d0,h,Y=3):
        s.fail=None; s.fails=[]; s.cnt=0; s.cmax=getattr(s,'cmax',40000); b=s.bvec(al,d0,h,Y); hh=arb(arb(h).abs_upper()); n=len(s.ix); B=arb_mat([[b[i][k] for k in range(Y+1)] for i in range(n)]); V=s.C*B
        idv=arb_mat([gterm(s.L,s.G,arb(0),arb(0))])*B; s.idval=idv[0,0]+arb(0,1)*sum((arb(idv[0,k].abs_upper())*hh**k for k in range(1,Y+1)),arb(0))       # value on the field 1, for the whole range: only reported
        for c,(l,lo,hi) in enumerate(s.cells):
            a=lo if lo==hi else max(lo,s.G2) if l==2 else max(lo,s.G4) if l==4 else max(lo,s.G0) if l==0 else lo
            if lo!=hi and a>=hi: continue
            o=s.off[c]; q=s.K+1 if lo!=hi else 1; P=[[V[o+j,k] for j in range(q)] for k in range(Y+1)]; mid=(lo+hi)/2
            if not s.pos(P,float(a-mid)-1e-12,float(hi-mid)+1e-12,hh): s.fail=('field',l,float(mid)+(s.fail[0] if s.fail else 0)); s.fails.append(s.fail)
            if len(s.fails)>=25: return False
        return False if s.fails else s.tailpart(B,hh,min(1.,float(s.G0.p)/float(s.G0.q)),Y)
