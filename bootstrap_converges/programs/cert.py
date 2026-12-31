"""Strict checker: given exact numbers alpha, prove with balls that the functional is > 0 on the identity and on every allowed field,
for all ds in [d0-h,d0+h] at once. Fields: scalars in [e0,e1] and from gap0 on, T, spin 2 from gap2 on, spins 4,6,... from l+1 on."""
import sys, os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import os
from rb import *
class Checker:
    def __init__(s,L,ES,prec=160):
        ctx.prec=prec; d=pickle.load(open(W+f'cells_{L}_{ES}.pkl','rb')); s.L,s.ES,s.K=L,ES,d['K']; s.G=Poly2(L//2); s.ix=index(L); n=len(s.ix)
        s.cells=[(l,fmpq(*lo),fmpq(*hi)) for l,lo,hi,_ in d['cells']]; K=s.K
        rows=[]; s.off=[]
        for l,lo,hi,c in d['cells']:
            s.off.append(len(rows)); q=K+1 if tuple(hi)!=tuple(lo) else K
            rows+= [[im(c[i][j]) for i in range(n)] for j in range(q)]
        s.C=arb_mat(rows)
        # g_mk as polynomials in E and rho, with J = rho E^2 - 1/4  (rho = ((j+1/2)/E)^2 runs over (0,1] because j <= E-1/2)
        s.tl={}
        for i,(m,k) in enumerate(s.ix):
            p={}
            for (a,b),x in s.G.g[k].items():          # J^b
                c=fmpq(1)
                for t in range(b+1):                   # C(b,t) (rho E^2)^t (-1/4)^(b-t)
                    p[(a+2*t,t)]=p.get((a+2*t,t),fmpq(0))+x*c*fmpq(-1,4)**(b-t); c=c*(b-t)/(t+1)
            for q in range(m):                         # times (E-2k-q)/(q+1)
                r={}
                for (a,t),x in p.items(): r[a+1,t]=r.get((a+1,t),fmpq(0))+x/(q+1); r[a,t]=r.get((a,t),fmpq(0))-x*(2*k+q)/(q+1)
                p=r
            for e,x in p.items():
                if x!=0: s.tl.setdefault(e,[]).append((i,arb(x)))
    def bvec(s,al,d0,h,Y=3):
        """b_i(y), y=ds-d0: exact Taylor coefficients 0..Y-1 and a ball for the rest"""
        out=[]
        for ball in (0,1):
            KK=Y+ball; ds=ser([arb(d0)+(arb(0,arb(h).abs_upper()) if ball else 0),arb(1)],KK); M,odd,ix=fmap(s.L,ds)
            v=[]
            for i in range(len(ix)):
                t=ser([arb(0)],KK)
                for r in range(len(odd)):
                    if type(M[r][i]) is not int: t=t+M[r][i]*al[r]
                v.append(t)
            out.append(v)
        return [[out[0][i][q] for q in range(Y)]+[out[1][i][Y]] for i in range(len(out[0]))]
    @staticmethod
    def low(P,x0,w,h):
        """lower bound of sum_q sum_k P[k][q] x^q y^k for |x-x0|<=w, |y|<=h"""
        xb=arb(x0,w); t=None; hp=1
        for k,p in enumerate(P):
            s=arb(0)
            for a in reversed(p): s=s*xb+a
            if k==0: t=s
            else: hp=hp*h; t=t-arb(s.abs_upper())*hp
        return t
    def pos(s,P,a,b,h,depth=0):
        x0=(a+b)/2; w=(b-a)/2*(1+1e-9)+1e-14; s.cnt+=1     # a little wider: rounding of the end points is covered
        if s.cnt>s.cmax: s.fail=(float(x0),99); return False
        if s.low(P,x0,w,h)>0: return True
        if depth>14 or not s.low(P,x0,0.0,h)>0: s.fail=(float(x0),depth); return False
        return s.pos(P,a,x0,h,depth+1) and s.pos(P,x0,b,h,depth+1)
    def check(s,al,d0,h,eps,gap0=3.0,gap2=5.5,Y=3,E1=None):
        """al: list of exact arbs. eps=(e0,e1) or None. d0,h fmpq (h may be 0)"""
        s.fail=None; s.fails=[]; s.cnt=0; s.cmax=getattr(s,'cmax',40000); b=s.bvec(al,d0,h,Y); hh=arb(h).abs_upper(); hh=arb(hh); n=len(s.ix); B=arb_mat([[b[i][k] for k in range(Y+1)] for i in range(n)])
        idv=arb_mat([gterm(s.L,s.G,arb(0),arb(0))])*B
        t=idv[0,0]-sum((arb(idv[0,k].abs_upper())*hh**k for k in range(1,Y+1)),arb(0))
        if not t>0: s.fail='identity'; return False
        V=s.C*B; g0,g2=fmpq(int(gap0*64),64),fmpq(int(gap2*64),64)
        for c,(l,lo,hi) in enumerate(s.cells):
            if lo==hi: iv=[(lo,hi)]
            elif l==0:
                iv=[]
                if hi>g0: iv.append((max(lo,g0),hi))
                if eps and hi>eps[0] and lo<eps[1]: iv.append((max(lo,eps[0]),min(hi,eps[1])))
            elif l==2: iv=[(max(lo,g2),hi)] if hi>g2 else []
            else: iv=[(lo,hi)]
            if not iv: continue
            o=s.off[c]; q=s.K+1 if lo!=hi else 1; P=[[V[o+j,k] for j in range(q)] for k in range(Y+1)]; mid=(lo+hi)/2
            for x,y in iv:
                if not s.pos(P,float(x-mid)-1e-12,float(y-mid)+1e-12,hh): s.fail=('field',l,float(mid)+(s.fail[0] if s.fail else 0)); s.fails.append(s.fail)
                if len(s.fails)>=25: return False
        if s.fails: return False
        # tail: all E>=ES
        A=max(a for a,_ in s.tl); T=max(t for _,t in s.tl)
        co=[[[arb(0)]*(T+1) for _ in range(A+1)] for _ in range(Y+1)]
        for (a,t),L in s.tl.items():
            for k in range(Y+1): co[k][a][t]=sum((B[i,k]*x for i,x in L),arb(0))
        def shift(q,E0):
            q=list(q); E0=arb(E0)
            for i in range(len(q)-1):
                for j in range(len(q)-2,i-1,-1): q[j]=q[j]+E0*q[j+1]
            return q
        def both(cr,E0):
            """coefficients around (E0, rho centre): cr[k][t] is a list over powers of E"""
            return [[shift(col,E0) for col in ck] for ck in cr]
        def bounds(S,dl):        # for each power a of (E-E0): centre value minus everything that rho and ds can change
            o=[]
            for a in range(A+1):
                v=S[0][0][a]; r=arb(0); hp=arb(1)
                for k in range(Y+1):
                    d=arb(1)
                    for t in range(T+1):
                        if k or t: r+=arb(S[k][t][a].abs_upper())*d*hp
                        d=d*dl
                    hp=hp*hh
                o.append((v,r))
            return o
        def tail(r0,r1,E0,depth):
            s.cnt+=1
            if s.cnt>3*s.cmax: s.fail=('tail',(r0+r1)/2,float(E0)); return False
            rc=(r0+r1)/2; dl=arb((r1-r0)/2*(1+1e-9)+1e-15); cr=[]
            for k in range(Y+1):       # recentre in rho, power by power
                rows=[shift(co[k][a],rc) for a in range(A+1)]; cr.append([[rows[a][t] for a in range(A+1)] for t in range(T+1)])
            E=E0
            for _ in range(24):
                b=bounds(both(cr,E),dl)
                if all((v-r>0) or (v-r).contains(0) and v.is_zero() for v,r in b): return True
                hi=E*1.2; st=[(E,hi,0)]; ok=True
                while st:
                    a,bb,dp=st.pop(); s.cnt+=1; m=(a+bb)/2; w=arb((bb-a)/2*(1+1e-9)+1e-10); b=bounds(both(cr,m),dl); t=b[0][0]-b[0][1]; wp=arb(1)
                    for v,r in b[1:]: wp=wp*w; t=t-(arb(v.abs_upper())+r)*wp
                    if t>0: continue
                    if dp>5 or not b[0][0]-b[0][1]>0: ok=False; s.at=(rc,m); break
                    st+=[(a,m,dp+1),(m,bb,dp+1)]
                if not ok: break
                E=hi
            if depth>8: s.fail=('tail',)+tuple(float(x) for x in getattr(s,'at',(rc,E))); return False
            m=(r0+r1)/2; return tail(r0,m,E0,depth+1) and tail(m,r1,E0,depth+1)
        E1=E1 or 2*s.ES; tw=1.0 if not eps else min(1.0,float(eps[0]))
        for j in range(0,E1):
            a=max(float(s.ES),j+tw)
            if a>=E1: break
            J=arb(2*j+1)**2/4; q=[[arb(0)]*(A+1) for _ in range(Y+1)]     # rho E^2 = (j+1/2)^2
            for (aa,t) in s.tl:
                for k in range(Y+1): q[k][aa-2*t]=q[k][aa-2*t]+co[k][aa][t]*J**t
            st=[(a,float(E1),0)]
            while st:
                x,z,dp=st.pop(); m=(x+z)/2; w=(z-x)/2*(1+1e-9)+1e-11; s.cnt+=1; Q=[shift(p,m) for p in q]
                if s.low(Q,0.0,w,hh)>0: continue
                if s.cnt>2*s.cmax or dp>12 or not s.low(Q,0.0,0.0,hh)>0: s.fail=('tail',((j+0.5)/m)**2,m); return False
                st+=[(x,m,dp+1),(m,z,dp+1)]
        for i in range(16):
            if not tail(1-(1-i/16)**2,1-(1-(i+1)/16)**2,float(E1),0): return False
        return True

    def tailpart(s,B,hh,tw,Y=3,regions=None):
        """all layers with E >= ES and E-j >= tw;  regions: list of (E from, E to, smallest E-j) if the demand is not the same everywhere (the last one ends where the part up to infinity starts)"""
        regions=regions or [(s.ES,2*s.ES,tw)]
        # tail: all E>=ES
        A=max(a for a,_ in s.tl); T=max(t for _,t in s.tl)
        co=[[[arb(0)]*(T+1) for _ in range(A+1)] for _ in range(Y+1)]
        for (a,t),L in s.tl.items():
            for k in range(Y+1): co[k][a][t]=sum((B[i,k]*x for i,x in L),arb(0))
        def shift(q,E0):
            q=list(q); E0=arb(E0)
            for i in range(len(q)-1):
                for j in range(len(q)-2,i-1,-1): q[j]=q[j]+E0*q[j+1]
            return q
        def both(cr,E0):
            """coefficients around (E0, rho centre): cr[k][t] is a list over powers of E"""
            return [[shift(col,E0) for col in ck] for ck in cr]
        def bounds(S,dl):        # for each power a of (E-E0): centre value minus everything that rho and ds can change
            o=[]
            for a in range(A+1):
                v=S[0][0][a]; r=arb(0); hp=arb(1)
                for k in range(Y+1):
                    d=arb(1)
                    for t in range(T+1):
                        if k or t: r+=arb(S[k][t][a].abs_upper())*d*hp
                        d=d*dl
                    hp=hp*hh
                o.append((v,r))
            return o
        def tail(r0,r1,E0,depth):
            s.cnt+=1
            if s.cnt>3*s.cmax: s.fail=('tail',(r0+r1)/2,float(E0)); return False
            rc=(r0+r1)/2; dl=arb((r1-r0)/2*(1+1e-9)+1e-15); cr=[]
            for k in range(Y+1):       # recentre in rho, power by power
                rows=[shift(co[k][a],rc) for a in range(A+1)]; cr.append([[rows[a][t] for a in range(A+1)] for t in range(T+1)])
            E=E0
            for _ in range(24):
                b=bounds(both(cr,E),dl)
                if all((v-r>0) or (v-r).contains(0) and v.is_zero() for v,r in b): return True
                hi=E*1.2; st=[(E,hi,0)]; ok=True
                while st:
                    a,bb,dp=st.pop(); s.cnt+=1; m=(a+bb)/2; w=arb((bb-a)/2*(1+1e-9)+1e-10); b=bounds(both(cr,m),dl); t=b[0][0]-b[0][1]; wp=arb(1)
                    for v,r in b[1:]: wp=wp*w; t=t-(arb(v.abs_upper())+r)*wp
                    if t>0: continue
                    if dp>5 or not b[0][0]-b[0][1]>0: ok=False; s.at=(rc,m); break
                    st+=[(a,m,dp+1),(m,bb,dp+1)]
                if not ok: break
                E=hi
            if depth>8: s.fail=('tail',)+tuple(float(x) for x in getattr(s,'at',(rc,E))); return False
            m=(r0+r1)/2; return tail(r0,m,E0,depth+1) and tail(m,r1,E0,depth+1)
        for E0,E1,tw in regions:
            for j in range(0,E1):
                a=max(float(E0),j+tw)
                if a>=E1: break
                J=arb(2*j+1)**2/4; q=[[arb(0)]*(A+1) for _ in range(Y+1)]     # rho E^2 = (j+1/2)^2
                for (aa,t) in s.tl:
                    for k in range(Y+1): q[k][aa-2*t]=q[k][aa-2*t]+co[k][aa][t]*J**t
                st=[(a,float(E1),0)]
                while st:
                    x,z,dp=st.pop(); m=(x+z)/2; w=(z-x)/2*(1+1e-9)+1e-11; s.cnt+=1; Q=[shift(p,m) for p in q]
                    if s.low(Q,0.0,w,hh)>0: continue
                    if s.cnt>2*s.cmax or dp>12 or not s.low(Q,0.0,0.0,hh)>0: s.fail=('tail',((j+0.5)/m)**2,m); return False
                    st+=[(x,m,dp+1),(m,z,dp+1)]
        for i in range(16):
            if not tail(1-(1-i/16)**2,1-(1-(i+1)/16)**2,float(E1),0): return False
        return True
