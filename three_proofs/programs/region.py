"""region.py: exact solutions on the line in a whole region of the plane (s,e), proved with ball arithmetic (python-flint).   Gap 4, 1/2 < s < 1.
The solution:  F = 1 + k z^p + (z/(1-z))^p + z^p (P W_e + Q W_4),  p = 2s;  fields 0, e, 4 and p+m (m >= 3).  The rungs p, p+1, p+2 lie below the gap: R_0 = R_1 = R_2 = 0.
Coordinates:  u = 2s-1,  e = 2s+1-t,  t = u T  (0 <= u <= 1, T >= 0).  T = 0 is the line of the free fermions, u = 0 is the corner (1/2, 2).
All small factors are taken out, so that everything stays regular for t = 0 and u = 0:
   r_m(e) = t x_m (m != 1),   r_m(4) = u y_m (m != 3),   k = -1 + t kk,   Q = T QQ,   QQ = P q,  kk = P c.
proved on a box of (u,T):  P > 0, Q > 0, -1 < k < 1 and R_m > 0 for all m >= 3 (for t > 0, u > 0)."""
from flint import arb, fmpq, ctx
import sys, time
ctx.prec=64
half=arb(1)/2
def hull(a,b): return arb(a).union(arb(b))
class Column:
    """field D = p + n - eps, eps the distance to the rung n.  sigma = eps * shat, shat = (2D-1) sinc(eps) (for odd n).  x[m] = r_m/eps for m != n, rn = r_n.
    near = rung n-1 is treated with the sinc formula (used if eps is not small)"""
    def __init__(o,p,eps,n,D=None,K=60,M=30):
        D=p+n-eps if D is None else D; lam=D*(D-1); sh=(2*D-1)*eps.sinc_pi(); b=(p-1)*(p-1); c=p+lam-(p-half)*(p-half); A2=half-b-2*c; A0=-arb(3)/8+b/2-c/2+b*c; nu=arb(0); o.ok=False
        if not c>0: return
        for m in range(30):
            q=m+p-half; nu=nu.max(abs(A2*q*q+A0)/(((q-1)*(q-1)+c)*((q+1)*(q+1)+c)))
        q=30+p-half; nu=nu.max((abs(A2)*q*q+abs(A0))/((q*q-1)*(q*q-1))); nu=arb(nu.abs_upper())
        if not lam>nu: return
        o.beta=arb((sh*nu/(lam-nu)).abs_upper()); o.sh=arb(sh.abs_upper()); o.p,o.D,o.lam,o.M=p,D,lam,M; den=lambda m: (m+p)*(m+p-1)-p*(p-2)+lam; o.den=den; x=[];y=[]
        for m in range(K+1):
            N=2*(2*p+2*m-1); A=(m+1)*(p+m)*(2*p+m-1)/N; C=m*(p+m-1)*(2*p+m-2)/N; d=A+lam+(C*(1-x[m-1]) if m else 0); x.append(A/d); y.append(((C*y[m-1] if m else 0)-(-1)**m*sh)/d)
        U=(-1)**K*sh/den(K+1)+arb(0,float((o.beta/den(K+1)).abs_upper())*1.0000001); us=[None]*(K+1)
        for m in range(K,-1,-1): U=x[m]*U+y[m]; us[m]=U
        o.rn=eps*us[n]-(2*D-1)*eps.sinc_pi()/(p+n+D-1); o.x=[None]*(M+1)
        for m in range(M+1):
            if m==n: continue
            if m==n-1 and eps>arb(2)/5: o.x[m]=us[m]-(2*D-1)*(1-eps).sinc_pi()/((p+m+D-1)*eps)        # r_m = U_m - (2D-1) sinc(D-p-m)/(p+m+D-1),  D-p-m = 1-eps
            else: o.x[m]=us[m]+(-1)**m*sh/((m-n+eps)*(p+m+D-1))                                       # p+m-D = m-n+eps
        o.ok=True
    def far(o,m):
        assert o.p+m>o.D; return (o.sh+o.beta)/o.den(m)+o.sh/((o.p+m-o.D)*(o.p+m+o.D-1))
def solve(u,T,K=60,M=30):
    p=1+u; t=u*T; a=Column(p,t,1,None,K,M); b=Column(p,u,3,arb(4),K,M)
    if not (a.ok and b.ok): return None
    q=-(a.x[0]-a.x[2])/(b.x[0]-b.x[2]); c=-a.x[0]-q*b.x[0]; P=2/(t*c-a.rn-t*q*b.x[1]); return P,q,c,a,b,t
def check(u,T,K=60,M=30):
    """(True, smallest scaled rung) if everything is proved on the box, else (False, reason)"""
    r=solve(u,T,K,M)
    if r is None: return False,'column'
    P,q,c,a,b,t=r; QQ=P*q; kk=P*c
    if not (P>0 and q>0 and c>0 and t*kk<2): return False,'P, Q or k'
    v=2-t*kk+t*P*a.x[3]+T*QQ*b.rn
    if not v>0: return False,'rung 3'
    lo=float(v.lower())
    for m in range(4,M+1):
        w=P*a.x[m]+QQ*b.x[m]; v=kk+w if m%2==0 else 2-t*kk+t*w
        if not v>0: return False,'rung %d'%m
        lo=min(lo,float(v.lower()))
    f=P*a.far(M+1)+QQ*b.far(M+1)
    if not (kk-f>0 and 2-t*kk-t*f>0): return False,'far rungs'
    return True,lo
def numbers(s,e,K=1500,M=90):
    """P, Q, k and the rungs R_0 ... R_M for one pair (s,e) as balls"""
    u=2*s-1; t=2*s+1-e; T=t/u; P,q,c,a,b,t=solve(u,T,K,M); QQ=P*q; Q=T*QQ; k=-1+t*P*c; R=[]
    for m in range(M+1): R.append(1+(-1)**m*k+P*(a.rn if m==1 else t*a.x[m])+Q*(b.rn if m==3 else u*b.x[m]))
    return P,Q,k,R
if __name__=='__main__':
    import numpy as np
    from walk import table
    for s,e in ((.6,2.18),(.7,2.34),(.8,2.5),(.9,2.5),(.95,2.35),(.99,2.12),(.505,2.009)):
        P,Q,k,R=numbers(arb(s),arb(e),M=12); T=table(s,[e,4.],12); print(s,e,'P %.8f Q %.8f k %.8f'%(float(P),float(Q),float(k)),'largest difference to the table %.1e'%max(abs(float(R[m])-(1+(-1)**m*float(k)+float(P)*T[m,0]+float(Q)*T[m,1])) for m in range(13)),'rungs',[round(float(x),4) for x in R[:7]])
    for u,T in ((.05,.1),(.2,.1),(.2,.17),(.6,.2),(.6,.33),(.9,.3),(.9,.6),(.98,.8),(0,.05),(0,.13)):
        o=[]
        for h in (1e-3,3e-3,1e-2,2e-2): t0=time.time(); r=check(arb(u,h),arb(T,h)); o.append((h,r[0],r[1] if not r[0] else round(r[1],3),'%.4fs'%(time.time()-t0)))
        print(u,T,o)
