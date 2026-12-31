
"""functionals of the analytic bootstrap on a line (Mazac, Paulos 2018, arXiv 1811.10646, equations 4.8 to 4.14), for any size D of the outer field, with high precision.
w = z(z-1), x = -1/(4w).  Seeds: beta_0 and alpha_0 of the fermionic basis.  All others: seeds with shifted D times rational functions."""
from flint import arb, acb, arb_mat, ctx
import math
half=arb(1)/2
class F32:
    """regularized 3F2(a1,a2,a3;b1,b2;x)/(Gamma(b1)Gamma(b2)) for real x < 1: power series near 0, Taylor steps of its differential equation elsewhere"""
    def __init__(s,a,b):
        s.a=[arb(x) for x in a]; s.b=[arb(x) for x in b]; a1,a2,a3=s.a; b1,b2=s.b; e1=a1+a2+a3; e2=a1*a2+a1*a3+a2*a3; s.e3=a1*a2*a3
        s.p3=[arb(0),arb(0),arb(1),arb(-1)]; s.p2=[arb(0),b1+b2+1,-(e1+3)]; s.p1=[b1*b2,-(1+e1+e2)]; s.g=1/(b1.gamma()*b2.gamma()); s.c0=[arb(1)]; s.cen={}
        n=0; tol=arb(2)**(-ctx.prec-10)
        while n<2*ctx.prec+50: c=s.c0[-1]*(a1+n)*(a2+n)*(a3+n)/((b1+n)*(b2+n)*(n+1)); s.c0.append(c); n+=1
    def taylor(s,x0,y):
        """Taylor coefficients at x0 from value and two derivatives y"""
        def sh(p):
            q=[arb(v) for v in p]; n=len(q)
            for i in range(n):
                for j in range(n-2,i-1,-1): q[j]=q[j]+x0*q[j+1]
            return q
        P3,P2,P1=sh(s.p3),sh(s.p2),sh(s.p1); P0=-s.e3; c=[y[0],y[1],y[2]/2]; N=int(.8*ctx.prec)+20; mid=lambda v:arb(v.mid())
        for n in range(N):
            r=P0*c[n]
            for j in range(1,4):
                if n-j+3>=3 or n-j+3>=0:
                    k=n-j+3
                    if k>=3 and k<len(c): r+=P3[j]*k*(k-1)*(k-2)*c[k]
            for j in range(0,3):
                k=n-j+2
                if 2<=k<len(c): r+=P2[j]*k*(k-1)*c[k]
            for j in range(0,2):
                k=n-j+1
                if 1<=k<len(c): r+=P1[j]*k*c[k]
            c.append(mid(-r/(P3[0]*(n+3)*(n+2)*(n+1))))
        return c
    @staticmethod
    def horner(c,h):
        v=arb(0)
        for a in reversed(c): v=v*h+a
        return v
    @staticmethod
    def d2(c,h):
        v=d=e=arb(0)
        for a in reversed(c): e=e*h+d; d=d*h+v; v=v*h+a
        return [v,d,2*e]
    def center(s,k):
        """centres: k<0 : x = -0.4*1.5^(-k-1) ... ; k>0 : 1-x = 0.6*0.6^(k-1)"""
        if k in s.cen: return s.cen[k]
        x0=-(arb(2)/5)*(arb(3)/2)**(-k-1) if k<0 else 1-(arb(3)/5)**k
        if k in (-1,1): y=s.d2(s.c0,x0)
        else: px,pc=s.center(k+1 if k<0 else k-1); y=s.d2(pc,x0-px)
        y=[arb(v.mid()) for v in y]; s.cen[k]=(x0,s.taylor(x0,y)); return s.cen[k]
    def __call__(s,x):
        x=arb(x); f=float(x.mid())
        if abs(f)<=.42: v=s.horner(s.c0,x)
        elif f<0: k=-max(1,int(round(math.log(-f/.4)/math.log(1.5)))+1); x0,c=s.center(k); v=s.horner(c,x-x0)
        else: k=max(1,int(round(math.log(1-f)/math.log(.6)))); x0,c=s.center(k); v=s.horner(c,x-x0)
        return v*s.g
class Seed:
    """kernels f(z) of beta_0 and alpha_0 (fermionic) for the size D, as functions of w (real) ; the factors (2z-1)/w^(3/2) are put in by the caller"""
    def __init__(s,D):
        D=arb(D); s.D=D; s.k=(4*D+4).gamma()/(arb(2)**(8*D+5)*(D+1).gamma()**2)
        h=half; s.b=[F32((-h,3*h,2*D+3*h),(D+1,D+2)),F32((h,5*h,2*D+5*h),(D+2,D+3))]; s.a=[F32((-h,-h,2*D+3*h),(D+2,D+2)),F32((h,h,2*D+5*h),(D+3,D+3)),F32((3*h,3*h,2*D+7*h),(D+4,D+4))]
    def beta(s,w):
        x=-1/(4*w); return -s.k*(s.b[0](x)+arb(9)/(16*w)*s.b[1](x))                                  # times (2z-1)/w^(3/2)
    def alpha(s,w):
        x=-1/(4*w); D=s.D; return s.k*2*(w-2)*(s.a[0](x)+(2*D+3)*(2*D+5)/(16*w)*s.a[1](x)-3*(4*D+5)/(256*w*w)*s.a[2](x))   # times 1/((2z-1) w^(3/2))

def ts_nodes(h,T):
    """double exponential nodes: list of t"""
    n=int(round(T/float(h))); return [arb(j)*h for j in range(-n,n+1)]
class Line:
    """integration points and all kernels of one type on them.  typ: '-B','-F','+B','+F' ; D = size of the outer field on the line"""
    def __init__(s,D,h=arb(1)/10,T=4.0,ng=44):
        s.D=arb(D); pi=arb.pi(); D=s.D
        s.y=[];s.wy=[]
        for r in range(ng): x,wg=arb.legendre_p_root(ng,r,weight=True); s.y.append((1+x)/2); s.wy.append(wg/2)      # 0 < y < 1
        for t in ts_nodes(h,T):                                                                                      # y > 1 : y = 1/u, u in (0,1)
            u=(pi/2*t.sinh()); q=1/(1+(2*u).exp()); s.y.append(1/q); s.wy.append(h*pi/2*t.cosh()*2*q*(1-q)/(q*q))
        s.o=[];s.wo=[]                                            # o = 1-z on (0,1/2)
        for t in ts_nodes(h,T): u=(pi/2*t.sinh()); q=1/(1+(2*u).exp()); s.o.append(q/2); s.wo.append(h*pi/2*t.cosh()*2*q*(1-q)/2)      # o=q/2, q=1/(1+e^{2u})
        s.seed={}; s.ry=[]; s.py=[]; i_=acb(0,1)
        for y in s.y:
            z=acb(half,y); s.ry.append(z/(1+(1-z).sqrt())**2); s.py.append(z**(-2*D))
        s.ro=[((1-o)/(1+o.sqrt())**2,o/(1+(1-o).sqrt())**2,(1-o)**(-2*D),o**(-2*D)) for o in s.o]; s.gm={}
    def seeds(s,i):
        """seed kernels for D' = D + 1/2 + i on both contours, factors included"""
        if i in s.seed: return s.seed[i]
        S=Seed(s.D+half+i); V=[]; O=[]
        for y in s.y:
            w=-(arb(1)/4+y*y); a=(-w)**(3*half); V.append((S.beta(w)*(-2*y)/a,S.alpha(w)/(2*y*a)))
        for o in s.o:
            z=1-o; w=z/(o*o); a=w**(3*half); q=2/o-1; O.append((S.beta(w)*q/a,S.alpha(w)/(q*a)))
        s.seed[i]=(V,O); return s.seed[i]
    def kernel(s,typ,k,p,which):
        """f (or its imaginary part) on the vertical line and g on (1/2,1) for f = [A] (1+w)^p / Q^k * seed(D'); returns the two lists times the weights"""
        plus=typ[0]=='+'; i=(3*k-2*p-(3 if plus else 0)-1); assert i%2==0,(typ,k,p); i//=2; assert i>=0; V,O=s.seeds(i); D=s.D; sg={'-B':1,'-F':-1,'+B':-1,'+F':1}[typ]; a=[]; b=[]
        for y,wt,v in zip(s.y,s.wy,V):
            w=-(arb(1)/4+y*y); f=v[which]*(1+w)**p/(-w)**k
            if plus: f*=2*y*(w-2)
            a.append(-f*wt)
        for o,wt,v in zip(s.o,s.wo,O):
            z=1-o; w=z/(o*o); f=v[which]*(1+w)**p/(-w)**k
            if plus: f*=(2/o-1)*(w-2)
            b.append(sg*o**(2*D-2)*f*wt)
        return a,b

    def powers(s):
        """tables that do not depend on the size of the block: 2F1(1/2,D;D+1/2;u), u = rho^2, as a power series in u (small u) or in 1-u with logarithms (u near 1)"""
        if hasattr(s,'PW'): return s.PW
        from flint import acb_mat
        K=int(ctx.prec/ .62)+10; s.K=K; near=[];far=[]; al=[acb(r) for r in s.ry]+[acb(a[0]) for a in s.ro]+[acb(a[1]) for a in s.ro]; s.rho=al; s.l4=[(4*r).log() for r in al]
        ony=[acb(half,y) for y in s.y]; om=[1-r*r for r in al]
        # 1-rho^2 without loss of digits:  rho = (1-q)/(1+q), q = sqrt(1-z)  ->  1-rho^2 = 4q/(1+q)^2
        qs=[(1-z).sqrt() for z in ony]+[acb(o.sqrt()) for o in s.o]+[acb((1-o).sqrt()) for o in s.o]; om=[4*q/(1+q)**2 for q in qs]
        for j,(r,v) in enumerate(zip(al,om)): (near if float(abs(v).mid())<.62 else far).append(j)
        s.near,s.far=near,far; s.om=om
        def pw(x): 
            r=[acb(1)]
            for _ in range(K-1): r.append(r[-1]*x)
            return r
        s.Un=acb_mat([pw(om[j]) for j in near]); s.Uf=acb_mat([pw(al[j]*al[j]) for j in far]); s.lom=[om[j].log() for j in near]; s.PW=1; return 1
    def values(s,Ds):
        """matrix (points) x (sizes) of (4 rho)^D 2F1(1/2,D;D+1/2;rho^2); None = the field 1"""
        from flint import acb_mat
        s.powers(); K=s.K; Cf=[];Ca=[];Cb=[]; mid=lambda v:arb(v.mid())
        for D in Ds:
            D=arb(1) if D is None else arb(D); c=arb(1); cf=[c]; a=arb(1); g=mid((D+half).gamma()/(half.gamma()*D.gamma())); p1=arb(1).digamma(); ph=half.digamma(); pD=D.digamma(); ca=[];cb=[]
            for k in range(K):
                ca.append(mid(g*a*(2*p1-ph-pD))); cb.append(mid(-g*a)); a=mid(a*(half+k)*(D+k)/((k+1)**2)); p1=p1+arb(1)/(k+1); ph=ph+1/(half+k); pD=pD+1/(D+k)
                c=mid(c*(half+k)*(D+k)/((D+half+k)*(k+1))); cf.append(c)
            Cf.append(cf[:K]); Ca.append(ca); Cb.append(cb)
        T=lambda C: acb_mat([[C[j][k] for j in range(len(Ds))] for k in range(K)])
        F=s.Uf*T(Cf); A=s.Un*T(Ca); B=s.Un*T(Cb); n=len(s.rho); out=[[None]*len(Ds) for _ in range(n)]
        for a,j in enumerate(s.far):
            for d in range(len(Ds)): out[j][d]=F[a,d]
        for a,j in enumerate(s.near):
            for d in range(len(Ds)): out[j][d]=A[a,d]+B[a,d]*s.lom[a]
        for j in range(n):
            for d,D in enumerate(Ds): out[j][d]=acb(1) if D is None else out[j][d]*(s.l4[j]*arb(D)).exp()
        return out
    def actions(s,plus,ker,Ds):
        """matrix (functionals) x (sizes)"""
        v=s.values(Ds); ny=len(s.y); no=len(s.o); m=len(Ds); X=[]
        for j in range(ny): X.append([(lambda q:arb((q.real if plus else q.imag).mid()))(v[j][d]*s.py[j]) for d in range(m)])
        for j in range(no): r=s.ro[j]; X.append([arb((v[ny+j][d].real*r[2]+(1 if plus else -1)*v[ny+no+j][d].real*r[3]).mid()) for d in range(m)])
        return arb_mat([[arb(x.mid()) for x in a+b] for a,b in ker])*arb_mat(X)


def lists(M,Mp):
    B=[('-B',1,1,0),('-B',1,1,1),('-B',1,0,1)]+[('-B',2*m-1,2*m-1,w) for m in range(2,M) for w in (0,1)]
    F=[('+F',2*m,2*m-2,w) for m in range(1,Mp) for w in (0,1)]
    return B,F
class Dual:
    """the dual basis: alpha_n(D_m)=delta, alpha_n'(D_m)=0, beta_n(D_m)=0, beta_n'(D_m)=delta (n < M).
    minus type, bosonic zeros 2D+2n: beta_0 is missing and the slope at n=0 is free.  plus type, fermionic zeros 2D+1+2n: the levels 1..Mp-1 come from the kernels, level 0 from two values of the function near the middle point"""
    def __init__(s,D,M,Mp=13,h=arb(1)/16,T=4.5,ng=70):
        s.D=arb(D); s.M=M; s.L=Line(D,h,T,ng); B,F=lists(M,Mp); s.K={}; s.C={}; s.names={}; s.pts=[half,arb('0.64')]
        s.K['-B']=[s.L.kernel(*x) for x in B]; s.K['+F']=[s.L.kernel(*x) for x in F]; mid=lambda v:arb(v.mid()); e=arb(10)**-15
        for typ,off,N in (('-B',0,M),('+F',1,Mp)):
            xs=[2*s.D+2*n+off+u*e for n in range(N) for u in (0,1,-1)]; A=s.raw(typ,xs); n_=A.nrows(); val=lambda i,n:mid(A[i,3*n]); der=lambda i,n:mid((A[i,3*n+1]-A[i,3*n+2])/(2*e)); n0=1 if typ=='-B' else 0
            R=[[val(i,n) for n in range(N)]+[der(i,n) for n in range(n0,N)] for i in range(n_)]; nm=[('a',n) for n in range(N)]+[('b',n) for n in range(n0,N)]
            C=arb_mat(R).inv(); keep=[q for q,(a,n) in enumerate(nm) if n<M]; s.C[typ]=arb_mat([[mid(C[i,j]) for j in range(n_)] for i in keep]); s.names[typ]=[nm[q] for q in keep]
    def raw(s,typ,Ds):
        A=s.L.actions(typ[0]=='+',s.K[typ],Ds)
        if typ!='+F': return A
        T=[]
        for x in s.pts:
            def f(D,x=x):
                if D is None: return x**(-2*s.D)+(1-x)**(-2*s.D)
                D=arb(D); G=lambda q:q**D*q.hypgeom_2f1(D,D,2*D); return x**(-2*s.D)*G(x)+(1-x)**(-2*s.D)*G(1-x)
            T.append([arb(f(D).mid()) for D in Ds])
        return arb_mat([[A[i,j] for j in range(A.ncols())] for i in range(A.nrows())]+T)
    def act(s,typ,Ds): return s.C[typ]*s.raw(typ,Ds)

from flint import arb_series, arb_poly
def asym_coeffs(Q,typ,J):
    """coefficients c_ij of g_i(z) z^(2-2D) = xi^t sum_j c_ij xi^j, xi=(1-z)/z, t = 2D (minus type) or 2D+1 (plus type)"""
    cap=ctx.cap; ctx.cap=J+80; X=arb_series([0,1]); one=arb_series([1]); D=Q.D; plus=typ=='+F'; B,F=lists(Q.M,len(Q.K['+F'])//2+1); ls=F if plus else B; sg={'-B':1,'+F':1}[typ]
    x=-(X*X)/(4*(1+X)); pw={}
    def f32(F):              # power series of the regularized 3F2 at x(xi)
        c=[a*F.g for a in F.c0[:J//2+45]]; v=arb_series([0])
        for a in reversed(c): v=v*x+a
        return v
    iw=X*X/(1+X)             # 1/w
    out=[]; sd={}
    def pin(b,e): return (b.log()*e).exp()
    r32=pin(1+X,-3*half)
    for (tp,k,p,wh) in ls:
        i=(3*k-2*p-(3 if plus else 0)-1)//2
        if i not in sd: sd[i]=Seed(D+half+i)
        S=sd[i]; Dp=S.D
        if wh==0: s0=-S.k*(f32(S.b[0])+arb(9)/16*iw*f32(S.b[1]))*(2+X)*r32; base=2             # xi^2
        else: s0=2*S.k*(f32(S.a[0])+(2*Dp+3)*(2*Dp+5)/16*iw*f32(S.a[1])-3*(4*Dp+5)/256*iw*iw*f32(S.a[2]))*(1-2*iw)*(1+X)/(2+X)*r32; base=2     # w-2 = w(1-2/w), w = (1+xi)/xi^2, xi^4 -> xi^2
        # (1+w)^p/(-w)^k = (-1)^k (1+1/w)^p w^(p-k) = (-1)^k (1+1/w)^p (xi^2/(1+xi))^(k-p)
        s0=s0*(1+iw)**p*pin(1+X,arb(-(k-p)))*(-1)**k; base+=2*(k-p)
        if plus: s0=s0*(2+X)*(1-2*iw)*(1+X); base-=3                                            # A = (2y-1)(w-2) = (2+xi)/xi * (1+xi)/xi^2 * (1-2/w)
        # (1-z)^(2D-2) z^(2-2D) = (xi/(1+xi))^(2D-2) (1+xi)^(2D-2) = xi^(2D-2)
        base-=2; e=base-(1 if plus else 0); assert e>=0,(tp,k,p,wh,base); c=[arb(0)]*e+[s0[j] for j in range(J)]; out.append([sg*v for v in c[:J]])
    if plus: out+=[[arb(0)]*J]*len(Q.pts)
    ctx.cap=cap; return Q.C[typ]*arb_mat(out)
def asym_I(Q,typ,co,h):
    """I_i(h) Gamma(h)^2/Gamma(2h) from the asymptotic series"""
    t=2*Q.D+(1 if typ=='+F' else 0); h=arb(h); J=co.ncols(); r=[]
    for j in range(J): r.append((t+j+1).gamma()**2*((h-t-j-1).lgamma()-(h+t+j+1).lgamma()).exp())
    return [sum((co[i,j]*r[j] for j in range(J)),arb(0)) for i in range(co.nrows())]

import numpy as np
class Table:
    """omega_i(h) = I~_i(h) * S(h) * N(h), N(h) = Gamma(2h+1)/Gamma(h+1)^2 * (h+1)^(1-pw) ; I~ smooth, stored as Chebyshev pieces in x = 1/(h+1)"""
    CUT=(0.,1/61.,1/25.,1/11.,1/5.,1/2.,1.0000001)
    def __init__(s,Q,typ,n=46,J=56):
        s.D=float(Q.D.mid()); s.typ=typ; s.M=Q.M; s.names=Q.names[typ]; s.off=1 if typ=='+F' else 0; s.pw=4*s.D+2+2*s.off; s.co=asym_coeffs(Q,typ,J); D=Q.D; off=s.off; s.hn=[2*s.D+2*k+off for k in range(Q.M)]; hn=[2*D+2*k+off for k in range(Q.M)]
        th=[(2*j+1)*np.pi/(2*n) for j in range(n)]; s.c=[]; pw=4*D+2+2*off; pi=arb.pi()
        for a,b in zip(s.CUT,s.CUT[1:]):
            xs=[(a+b)/2+(b-a)/2*np.cos(t) for t in th]; hs=[arb(1)/arb(x)-1 for x in xs]; big=float(hs[0])>=60 and a==0.
            V=np.zeros((len(s.names),n))
            if big:
                for j,h in enumerate(hs):
                    I=asym_I(Q,typ,s.co,h); f=(h+1)**(pw-1)*h/2
                    for q in hn: f*=((h-q)/(h+q+1))**2
                    V[:,j]=[float((v*f).mid()) for v in I]
            else:
                A=Q.act(typ,hs)
                for j,h in enumerate(hs):
                    f=(h+1)**(pw-1)*(h+1).gamma()**2/(2*h+1).gamma()/(2*(pi*(h-2*D-off)/2).sin()**2)
                    for q in hn: f*=((h-q)/(h+q+1))**2
                    V[:,j]=[float((A[i,j]*f).mid()) for i in range(A.nrows())]
            T=np.cos(np.outer(np.arange(n),th)); c=2/n*V@T.T; c[:,0]/=2; s.c.append(c)
    def smooth(s,h):
        """I~ for an array of h >= 0: matrix functionals x points"""
        h=np.asarray(h,float); x=1/(h+1); o=np.empty((len(s.names),h.size)); k=np.clip(np.searchsorted(s.CUT,x,side='right')-1,0,len(s.CUT)-2)
        for q in range(len(s.CUT)-1):
            I=np.where(k==q)[0]
            if not I.size: continue
            a,b=s.CUT[q],s.CUT[q+1]; t=(2*x[I]-a-b)/(b-a); c=s.c[q]; b1=np.zeros((c.shape[0],I.size)); b2=np.zeros_like(b1)
            for m in range(c.shape[1]-1,0,-1): b1,b2=2*t*b1-b2+c[:,m:m+1],b1
            o[:,I]=t*b1-b2+c[:,:1]
        return o
    def S(s,h):
        """2 sin^2(pi (h-2D-off)/2) prod ((h+q+1)/(h-q))^2, smooth also at the zeros"""
        h=np.asarray(h,float); u=(h-2*s.D-s.off)/2; k=np.clip(np.rint(u),0,s.M-1); d=u-k; r=2*(np.pi*np.sinc(d)/2)**2                     # sin^2(pi u) = (pi d sinc d)^2 ; divided by (h-q)^2=(2d)^2
        q0=2*s.D+s.off+2*k; r=r*(h+q0+1)**2
        for j,q in enumerate(s.hn): m=(k!=j); r=np.where(m,r*((h+q+1)/np.where(m,h-q,1.))**2,r)
        return r
