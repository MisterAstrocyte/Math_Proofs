"""newcheck.py   strict check (balls) of a certificate, version of 30 December 2026.
STATEMENT.  Take a solution of the crossing equation of <ssss> in three dimensions: unitary, identical fields s of size ds, only fields with even spin l; sizes >= 1/2 (l = 0) and >= l+1 (l >= 2).
 (T)  every field with spin 2, except the stress tensor (size 3), has size >= G2
 (F)  every field with spin 4 has size >= G4            (G4 = 5: no assumption)
 (S)  every field with spin 0 has size >= G0             (G0 = 1/2: no assumption)
 (E)  only if the certificate has an entry "eb" = (e0, k0, e1, k1):  the fields with spin 0 have sizes from e0+k0(ds-d0) to e1+k1(ds-d0), or from 3 on.
      With the assumption "at most one field with spin 0 below 3, its size is De" this proves that De does not lie in that range (k0, k1 >= 0).
A certificate shows that there is no such solution with d0-h <= ds <= d0+h.  It holds a functional that may move with ds:  a(u) = A0 + u A1,  ds = d0 + h u,  -1 <= u <= 1.
HOW.  Every field is a sum of layers E = D+n, n = 0, 1, 2, ..., of terms s^E P_j with coefficients >= 0 and E-j >= D-l.
 1. a(u) on the field 1 is > 0.
 2. For every allowed field with D < ES the sum of ALL its layers with E < ES is > 0 (table fast_L_ES.pkl: K exact Taylor coefficients per cell and a ball for the rest).
 3. Every single term with E >= ES and E-j >= tw is >= 0 (tw = min(1, G0)), up to infinite sizes and spins.
So a(u) is > 0 on the field 1 and >= 0 on every allowed field: the crossing equation, a sum that has to vanish, is impossible.
The combined vector is b(u) = sum_{k<Y} b_k u^k + ball.  On a piece |u-u0| <= de the constant and the linear part are tested together at both ends, the higher orders are taken off as absolute values;
if that is not enough the piece is cut in two.  Near a double zero q0 + q1 x + q2 x^2 + ... is bounded from below by q0 - q1^2/(4 q2) - (cubic and higher terms)."""
import sys, os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from onecheck import *
import numpy as np
from flint import arb_poly
from math import comb
class NewChecker(OneChecker):
    dmax=40; umax=4; Y=4; eb=None
    def __init__(s,L,ES,prec=260,xi=None):
        if not os.path.exists(W+f'cells_{L}_{ES}.pkl'): os.symlink(f'fast_{L}_{ES}.pkl',W+f'cells_{L}_{ES}.pkl')
        OneChecker.__init__(s,L,ES,prec); s.cl=[l for l,_,_ in s.cells]; s.ca=np.array([float(x) for _,x,_ in s.cells]); s.cb=np.array([float(x) for _,_,x in s.cells])
    def bvec3(s,A0,A1,d0,h):
        """b_0 ... b_(Y-1) exact, b_Y a ball that holds the rest for |u| <= 1"""
        out=[]; one=arb(0,1); Y=s.Y
        for ball in (0,1):
            KK=Y+ball; ds=ser([arb(d0)+(arb(h)*one if ball else 0),arb(h)],KK); M,odd,ix=fmap(s.L,ds); al=[ser([x+(y*one if ball else 0),y],KK) for x,y in zip(A0,A1)]; v=[]
            for i in range(len(ix)):
                t=ser([arb(0)],KK)
                for r in range(len(odd)):
                    if type(M[r][i]) is not int: t=t+M[r][i]*al[r]
                v.append(t)
            out.append(v)
        return arb_mat([[out[0][i][q] for q in range(Y)]+[out[1][i][Y]] for i in range(len(out[0]))])
    def piece(s,u0,de,sg):
        """matrix that turns b_0..b_Y into: value at u0+sg*de of constant plus linear part, then the higher orders, then the ball"""
        Y=s.Y; c=lambda k: [arb(comb(i,k))*arb(u0)**(i-k)*arb(de)**k if i>=k else arb(0) for i in range(Y)]+[arb(0)]
        return arb_mat([[x+sg*y for x,y in zip(c(0),c(1))]]+[c(k) for k in range(2,Y)]+[[arb(0)]*Y+[arb(1)]]).transpose()
    @staticmethod
    def low2(P,x0,w):
        """lower bound of P[0](x) - sum_{k>=1} |P[k](x)| for |x-x0| <= w; P: list of arb_poly"""
        T=arb_poly([arb(x0),arb(1)]); w=arb(w); q=P[0](T).coeffs(); q+=[arb(0)]*(3-len(q)); hp=w*w; rest=arb(0)
        for c in q[3:]: hp=hp*w; rest=rest+arb(c.abs_upper())*hp
        lo=q[0]-arb(q[1].abs_upper())*w-rest-(arb(0) if q[2]>=0 else arb(q[2].abs_upper())*w*w)
        if q[2]>0:
            b=q[0]-q[1]*q[1]/(4*q[2])-rest
            if b.lower()>lo.lower(): lo=b
        for p in P[1:]:
            hp=arb(1)
            for c in p(T).coeffs(): lo=lo-arb(c.abs_upper())*hp; hp=hp*w
        return lo
    def pos2(s,P,a,b,depth=0):
        x0=(a+b)/2; w=(b-a)/2*(1+1e-9)+1e-14; s.cnt+=1
        if s.cnt>s.cmax: s.fail=(float(x0),99); return False
        if s.low2(P,x0,w)>0: return True
        if depth>s.dmax or not s.low2(P,x0,0.0)>0: s.fail=(float(x0),depth); return False
        return s.pos2(P,a,x0,depth+1) and s.pos2(P,x0,b,depth+1)
    def bottom(s,l,lo,hi): return lo if lo==hi else max(lo,s.G2) if l==2 else max(lo,s.G4) if l==4 else max(lo,s.G0) if l==0 else lo
    def parts(s,c,u0,de):
        """allowed sizes inside cell c for |u-u0| <= de (a little more than allowed if the border moves)"""
        l,lo,hi=s.cells[c]; a=s.bottom(l,lo,hi)
        if l or s.eb is None or lo==hi: return [(a,hi)] if a<hi or lo==hi else []
        e0,k0,e1,k1=s.eb; f=lambda x: fmpq(int(x*2**20),2**20); iv=[(max(a,e0+k0*s.h*(f(u0)-f(de))),min(hi,e1+k1*s.h*(f(u0)+f(de)))),(max(a,fmpq(3)),hi)]; return [(x,y) for x,y in iv if x<y]
    def cellok(s,V,c,u0,de,depth=0):
        l,lo,hi=s.cells[c]; iv=s.parts(c,u0,de); o=s.off[c]; q=s.K+1 if lo!=hi else 1; m=(lo+hi)/2; ok=True
        if not iv: return True
        X=arb_mat([[V[o+j,k] for k in range(s.Y+1)] for j in range(q)])
        for sg in (1,-1):
            Z=X*s.piece(u0,de,sg); P=[arb_poly([Z[j,k] for j in range(q)]) for k in range(s.Y)]
            for a,b in iv:
                if not s.pos2(P,float(a-m)-1e-12,float(b-m)+1e-12): ok=False; at=float(m)+(s.fail[0] if s.fail else 0.); break
            if not ok: break
        if ok: return True
        if depth>=s.umax: s.fail=('field',l,at,c); return False
        return s.cellok(V,c,u0-de/2,de/2,depth+1) and s.cellok(V,c,u0+de/2,de/2,depth+1)
    def tailok(s,B,u0,de,depth=0):
        if all(s.tailpart(B*s.piece(u0,de,sg),arb(1),min(1.,float(s.G0.p)/float(s.G0.q)),s.Y-1) for sg in (1,-1)): return True
        if depth>=s.umax-1: return False
        return s.tailok(B,u0-de/2,de/2,depth+1) and s.tailok(B,u0+de/2,de/2,depth+1)
    def check(s,A0,A1,d0,h,nf=60):
        s.h=fmpq(h); s.fail=None; s.fails=[]; s.cnt=0; s.cmax=getattr(s,'cmax_',2000000); A1=A1 or [arb(0)]*len(A0); B=s.bvec3(A0,A1,d0,h); idv=arb_mat([gterm(s.L,s.G,arb(0),arb(0))])*B; t=idv[0,0]-sum((arb(idv[0,k].abs_upper()) for k in range(1,s.Y+1)),arb(0)); s.idval=t
        if not t>0: s.fail='identity'; s.fails=['identity']; return False
        V=s.C*B
        for c,(l,lo,hi) in enumerate(s.cells):
            if not s.cellok(V,c,0.,1.): s.fails.append(s.fail)
            if len(s.fails)>=nf: return False
        if s.fails: return False
        if not s.tailok(B,0.,1.): s.fails.append(s.fail); return False
        return True
def arbs(v): return [arb(int(m))*arb(2)**int(e) for m,e in v]
def dec2f(x):
    a,_,b=str(x).partition('/'); return fmpq(int(a),int(b or 1))
