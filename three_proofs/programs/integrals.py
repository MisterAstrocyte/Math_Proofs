"""integrals.py: the completions on a line from their integral formula, compared with the random walk of walk.py.  One outer scalar of size s.
Every field D has an exact completion: G_D + sum_m c_m(D) G_(2s+m) solves the crossing equation (signs allowed).  c_m(D) = - int_0^oo K_D(x) q_m(1+x) dx,
K_D(x) = sin(pi(D-2s))/pi x^(D-2s) 2F1(D,D;2D;-x) + Gamma(2D)/Gamma(D)^2 (1+x)^(D-2s) 2F1(D,D;1;-x),  q_m(X) = (-1)^m a_m/X 3F2(-m,4s+m-1,1;2s,2s;1/X),
a_m = c_m(0) = the strengths of (z/(1-z))^(2s).  Returned: r[m,D] = a(D) c_m(D)/a_m, so that a field with p times the free strength a(D) adds p r[m,D] to R_m = (strength at 2s+m)/a_m, and the field 1 gives R_m = 1."""
import numpy as np, time
from flint import arb, ctx
ctx.dps=60
def nodes(n=160,h=None,tmax=4.3):
    """tanh-sinh on y in (0,1): y = 1/(1+x); returned x, y, 1-y, weight dy"""
    from flint import arb
    t=[arb(2*tmax*k)/(2*n)-arb(tmax) for k in range(2*n+1)]; h=arb(tmax)/n; o=[]
    for u in t:
        s=arb.pi()/2*u.sinh(); e=(2*s).exp(); y=e/(1+e); yc=1/(1+e); w=h*arb.pi()*u.cosh()*y*yc; o.append((yc/y,y,yc,w))
    return o
def lga(D,s):  # free strength a(D)
    D=arb(D); s=arb(s); return D.gamma()**2*(D+2*s-1).gamma()/((2*s).gamma()**2*(2*D-1).gamma()*(D-2*s+1).gamma())
def hm(M,s,y):
    """h_m(y), m = 0..M by direct sums (60 digits)"""
    s=arb(s); o=[]
    for m in range(M+1):
        t=arb(1); S=arb(1)
        for k in range(m):
            t=t*(-m+k)*(4*s+m-1+k)*(1+k)/((2*s+k)**2*(k+1))*y; S+=t
        o.append(S)
    return o
def table(s,Ds,M,N=None):
    N=N or nodes(); s=arb(s); H=[hm(M,s,y) for x,y,yc,w in N]; R=np.zeros((M+1,len(Ds)))
    for j,D in enumerate(Ds):
        D=arb(D); g=lga(D,s); si=(D-2*s).sin_pi()/arb.pi(); c=(2*D).gamma()/D.gamma()**2; a=D-2*s; V=[]
        for (x,y,yc,w) in N:
            K=si*x**a*(-x).hypgeom_2f1(D,D,2*D)+c*(1+x)**a*(-x).hypgeom_2f1(D,D,1); V.append(K*w/y*g)      # dx/X = dy/y
        for m in range(M+1):
            S=arb(0)
            for v,h in zip(V,H): S+=v*h[m]
            R[m,j]=float((-1)**(m+1)*S)
    return R
if __name__=='__main__':
    import walk; w=0
    for s,Ds in ((.5,(1.5,3.75,8.25)),(.8125,(2.75,4.5)),(.75,(2.4375,5.25))):
        t=time.time(); Ds=[arb(D) for D in Ds]; R=table(arb(s),Ds,12,nodes(100)); T=walk.table(s,[float(D) for D in Ds],12,extra=4000); d=np.abs(R-T).max(); w=max(w,d); print('s',s,'fields',[float(D) for D in Ds],'largest difference integral - walker %.1e'%d,'%.0fs'%(time.time()-t),flush=True)
    print('worst %.1e'%w)
