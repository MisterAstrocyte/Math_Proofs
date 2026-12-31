"""plane.py: the linearized crossing equation of <ssss> in the plane at the solutions of Theorem 13 (x = 3/4 is the magnet, s = 3x/2-1), derivatives at z = zb = 1/2.
Fields (h,hb), spin h-hb even, size h+hb.  x_i = dP_i/P_i, y_i = dDelta_i (dh = dhb = y/2).  High precision (python-flint), then an exact change of basis and ordinary numbers for the linear programs.
M_N(E) = smallest t such that some |x_i| <= t w_i, |y_i| <= t v_i repair the error E in the first N equations."""
import numpy as np, sys, time, json
from flint import arb, arb_mat, fmpq, ctx
ctx.prec=1000
fl=lambda x: float(x.mid())
hf=arb(1)/2
def poch(a,n):
    r=arb(1)
    for i in range(n): r*=a+i
    return r
class Chiral:
    """Taylor coefficients (order 0..L, times 2^-a) at z=1/2 of (1-z)^s k_h(z), k_h = z^h 2F1(h,h;2h;z), and derivatives in h"""
    def __init__(o,s,L): o.s,o.L=s,L; o.c={}; o.g=[arb(1)]; [o.g.append(-o.g[-1]*(s-n+1)/n) for n in range(1,L+1)]; o.f0=hf**s
    def raw(o,h):
        L=o.L
        if h.contains(0) and fl(abs(h))<1e-60: c=[arb(1)]+[arb(0)]*L
        else:
            F=arb(1)/2; F0=F.hypgeom_2f1(h,h,2*h); F1=F.hypgeom_2f1(h+1,h+1,2*h+1)*h/2          # F and F' at 1/2
            p=hf**h; g0=p*F0; g1=(h*2*p*F0+p*F1)
            # z^2(1-z) k'' - z^2 k' - h(h-1) k = 0, z = 1/2 + t;  coefficients c_n of t^n
            lam=h*(h-1); c=[g0,g1]; P=[arb(1)/8,arb(1)/4,-hf,-arb(1)]; Q=[arb(1)/4,arb(1),arb(1)]
            for n in range(L-1):
                S=-lam*c[n]
                for i in range(1,4):
                    if n-i>=0: S+=P[i]*(n-i+2)*(n-i+1)*c[n-i+2]
                for i in range(3):
                    if n-i>=0: S-=Q[i]*(n-i+1)*c[n-i+1]
                c.append(-S/(P[0]*(n+2)*(n+1)))
            c=[x*hf**n for n,x in enumerate(c)]
        return [o.f0*sum((c[i]*o.g[n-i] for i in range(n+1)),arb(0)) for n in range(L+1)]
    def __call__(o,h):
        """value, first, second derivative in h (central differences with step 2^-150)"""
        k=str(fmpq(0)) if h is None else h.str(40)
        if k not in o.c:
            e=arb(2)**(-120); a,b,m=o.raw(h+e),o.raw(h-e),o.raw(h); o.c[k]=(m,[(u-v)/(2*e) for u,v in zip(a,b)],[(u+v-2*w)/(e*e) for u,v,w in zip(a,b,m)])
        return o.c[k]
def pairs(L): return [(a,b) for t in range(1,L+1,2) for a in range(t,-1,-1) for b in (t-a,) if a>b]
def strengths(x,n1):
    """a_n, b_n (n <= n1) and C of Theorem 13"""
    a=[arb(1)]; b=[]; g=lambda u:u.gamma()
    for n in range(1,n1+1):
        N=n-1; S=arb(0)
        for k in range(N+1): S+=poch(arb(-N),k)*poch(hf-N,k)*poch(2-3*x/2,k)*poch(1-x/2,k)/(poch(arb(2),k)*poch(2-3*x/2-N,k)*poch(hf-x/2-N,k)*poch(arb(1),k))
        a.append(arb(4)**(-n)*(x/2)*(3*x/2-1)/(arb(3)/2-x)*g(n+hf)*g(arb(n))/g(2*n-hf)*poch(3*x/2-1,N)*poch(hf+x/2,N)/(poch(arb(1),N)*poch(arb(5)/2-x,N))*S)
    for n in range(n1+1):
        S=arb(0)
        for k in range(n+1): S+=poch(arb(-n),k)*poch(2-x-n,k)*poch((1-x)/2,k)*poch(1-x/2,k)/(poch(x+hf,k)*poch(2-3*x/2-n,k)**2*poch(arb(1),k))
        b.append(arb(4)**(-n)/(poch(arb(1),n)*poch(2*x-arb(3)/2+n,n))*poch(3*x/2-1,n)**2*S)
    C=-g(2-2*x)**2*g(3*x-1)*g(x)/(g(2*x)**2*g(1-x)*g(2-3*x)); return a,b,C
class Plane:
    def __init__(o,x,L,Dmax):
        """all fields with size <= Dmax: list (h,hb,P,family,n,m)"""
        o.x=x; o.s=3*x/2-1; o.L=L; o.ch=Chiral(o.s,L); o.pr=pairs(L); n1=int(Dmax/2)+1; o.a,o.b,o.C=strengths(x,n1); o.F=[]
        for fam,(c,h0) in enumerate(((o.a,arb(0)),(o.b,2*x-1))):
            for n in range(n1+1):
                for m in range(n+1):
                    h,k=h0+2*n,h0+2*m
                    if fl(h+k)>Dmax+1e-9 or (fam==0 and n==0): continue
                    P=c[n]*c[m]*(o.C if fam else 1)*(1 if n==m else 2)
                    if abs(fl(P))<1e-300 or (fl(x)==.75 and fam and (n==1 or m==1)): continue
                    o.F.append((h,k,P,fam,n,m))
    def vec(o,h,k,der=0):
        """equations for the symmetrized field (h,hb): F_ab = (t_a t'_b + t_b t'_a)/2; der = 0,1,2 derivatives in the size at fixed spin"""
        u,v=o.ch(h),o.ch(k); r=[]
        for a,b in o.pr:
            f=lambda i,j:(u[i][a]*v[j][b]+u[i][b]*v[j][a])/2
            r.append(f(0,0) if der==0 else (f(1,0)+f(0,1))/2 if der==1 else (f(2,0)+2*f(1,1)+f(0,2))/4)
        return r
    def unit(o): return o.vec(arb(0),arb(0))
def orthonormal(A):
    """A: arb_mat N x n.  U with U A = orthonormal rows"""
    G=A*A.transpose(); N=G.nrows(); L=arb_mat(N,N)
    for i in range(N):
        for j in range(i+1):
            s=G[i,j]-sum((L[i,k]*L[j,k] for k in range(j)),arb(0))
            if i==j: assert s>0,('precision',i); L[i,i]=s.sqrt()
            else: L[i,j]=s/L[j,j]
    return L.solve(arb_mat(N,N,[1 if i==j else 0 for i in range(N) for j in range(N)]))
def tofloat(M): return np.array([[fl(M[i,j]) for j in range(M.ncols())] for i in range(M.nrows())])
if __name__=='__main__':
    t0=time.time(); L=9
    for xx in (fmpq(3,4),fmpq(4,5)):
        P=Plane(arb(xx),L,44.); r=[u+sum((f[2]*w for f,w in zip(P.F,col)),arb(0)) for u,col in zip(P.unit(),zip(*[P.vec(f[0],f[1]) for f in P.F]))]
        print('x',xx,'fields',len(P.F),'sum of all fields in the equations (must be 0):',max(abs(fl(v)) for v in r),'unit',max(abs(fl(v)) for v in P.unit()),'%.1fs'%(time.time()-t0))
        print('  a_n',[round(fl(v),8) for v in P.a[:4]],'b_n',[round(fl(v),8) for v in P.b[:4]],'C',fl(P.C))
        from math import lgamma,exp
        s=fl(P.s); A=lambda h:exp(2*lgamma(h)+lgamma(h+s-1+0 if h+s>1 else h+s)-(0 if h+s>1 else np.log(abs(h+s-1)))-2*lgamma(s)-lgamma(2*h-1)-lgamma(h-s+1)) if h>.5 else np.nan
        print('  ratio to the free chiral strength: a',[round(fl(P.a[n])/A(2*n),5) for n in (1,2,3,5,8,15,20)],' sqrt(C) b',[round(fl(P.b[n]*P.C.sqrt())/A(2*fl(P.x)-1+2*n),5) for n in (1,2,3,5,8,15,20)])
