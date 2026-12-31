"""strip.py: the fourth family at P_s (e_2=e_3=street, e_4=8/3) for whole INTERVALS of s, ball arithmetic, first order Taylor form in s.
For every s in the interval: a_n^(4) > 0 for all n >= 1.    usage: strip.prove(s_center, r) """
import os as _os, sys as _sys; _sys.path.insert(0,_os.path.dirname(_os.path.abspath(__file__)))   # the modules lie next to this file
import street4 as Q
from street4 import *
class Du:
    __slots__=('v','d')
    def __init__(o,v,d=None): o.v=v if isinstance(v,arb) else arb(v); o.d=arb(0) if d is None else d
    def __add__(a,b): return Du(a.v+b.v,a.d+b.d) if isinstance(b,Du) else Du(a.v+b,a.d)
    __radd__=__add__
    def __neg__(a): return Du(-a.v,-a.d)
    def __sub__(a,b): return Du(a.v-b.v,a.d-b.d) if isinstance(b,Du) else Du(a.v-b,a.d)
    def __rsub__(a,b): return Du(b-a.v,-a.d)
    def __mul__(a,b): return Du(a.v*b.v,a.v*b.d+a.d*b.v) if isinstance(b,Du) else Du(a.v*b,a.d*b)
    __rmul__=__mul__
    def __truediv__(a,b):
        if isinstance(b,Du): q=a.v/b.v; return Du(q,(a.d-q*b.d)/b.v)
        return Du(a.v/b,a.d/b)
    def __rtruediv__(a,b): q=b/a.v; return Du(q,-q*a.d/a.v)
    def __pow__(a,n):
        r=Du(arb(1))
        for _ in range(n): r=r*a
        return r
    def log(a): return Du(a.v.log(),a.d/a.v)
    def exp(a): e=a.v.exp(); return Du(e,e*a.d)
class P4(Point):
    """as Point(conf=True) but with h_4 = 4/3 exactly"""
    def __init__(o,s,N=80):
        h=(4*s+1)/3; o.s=s; o.N=N; o.conf=True; o.h=[arb(0),h,h,arb(4)/3]; H=o.h
        al=[(x-s)/2 for x in H]; be=[s/6+arb(j)/3 for j in range(4)]; Q0,q,Q2=middle(al,be); x=-be[0]; q[0]=-(q[4]*x*x*x*x+q[3]*x*x*x+q[2]*x*x+q[1]*x)
        P=arb(1)
        for a in al: P=P*(al[0]+1-a)
        c1=-ev(q,al[0])/P; f1=s+arb(27)/4*c1; A=[x/2 for x in H]; Bn=[x-s for x in H]; R0,r,R2=middle(A,Bn); P0=arb(1)
        for a in A: P0=P0*(1-a)
        r[0]=4*f1*P0; o.R=(R0,r,R2); o.f=[o.series(H[0]/2,False),None,None,o.series(H[3]/2,False)]; o.f[1],o.g=o.series(H[1]/2,True)
def rows0(o,J=4):
    """as street4.taylor, without the remainder"""
    H=arb(1)/2; mul=lambda a,b:[sum((a[i]*b[k-i] for i in range(k+1)),arb(0)) for k in range(J)]
    def pw(a,p):
        r=[(a[0].log()*p).exp()]
        for k in range(1,J): r.append(sum(((p*j-(k-j))*a[j]*r[k-j] for j in range(1,k+1)),arb(0))/(k*a[0]))
        return r
    def lg(a):
        r=[a[0].log()]
        for k in range(1,J): r.append((a[k]-sum((j*r[j]*a[k-j] for j in range(1,k)),arb(0))/k)/a[0])
        return r
    z=[H,arb(1),arb(0),arb(0)]; om=[H,arb(-1),arb(0),arb(0)]; y=mul(mul(z,z),pw(om,arb(-1))); zs=pw(z,-o.s); L=lg(y)
    if not hasattr(rows0,'yp'):
        Y=[[arb(1),arb(0),arb(0),arb(0)]]
        for m in range(o.N): Y.append(mul(Y[-1],y))
        rows0.yp=Y
    ser=lambda F:[sum((F[m]*rows0.yp[m][k] for m in range(o.N+1)),arb(0)) for k in range(J)]
    R=[]
    for i in range(4):
        if i==2: S=ser(o.f[1]); G=ser(o.g); LS=mul([x/2 for x in L],S); R.append(mul(mul([a+b for a,b in zip(G,LS)],pw(y,o.h[1]/2)),zs))
        else: R.append(mul(mul(ser(o.f[i]),pw(y,o.h[i]/2)),zs))
    return R
LAM=arb(100)
def tail_s(od,N):
    """tails of the derivatives in s: returns K0 with |f_m|<=K0 RHO^-m, |df/ds|,|g|<=100 K0 RHO^-m, |dg/ds|<=10^4 K0 RHO^-m for m > N, or None.  The coefficients of the recursion are taken with their
    derivatives in s, uniformly in 1/m in [0,1/(N+1)]"""
    R0,r,R2=od.R; e=arb(0).union(arb(1)/(N+1)); A=[x/2 for x in od.h]; rho=Q.RHO; V=lambda t: t if isinstance(t,Du) else Du(t)
    pol=lambda q,Y: sum((V(q[k])*Y**k*e**(4-k) for k in range(5)),Du(arb(0))); dpol=lambda q,Y: sum((k*V(q[k])*Y**(k-1)*e**(5-k) for k in range(1,5)),Du(arb(0)))
    for ka,dual in ((Du(arb(0)),False),(V(A[1]),True),(Du(arb(2)/3),False)):
        X=1+ka*e; D=Du(arb(1)); dl=Du(arb(0))
        for a in A: D=D*(X-V(a)*e); dl=dl+1/(X-V(a)*e)
        if not D.v>0: return None
        X1=1+(ka-1)*e; X2=1+(ka-2)*e; U=pol(r,X1)/D/4; W=pol(R2,X2)/D/16; dU=dpol(r,X1)/D/4; dW=dpol(R2,X2)/D/16; m=U*dl*e; n=W*dl*e
        a1=abs(U.v)+abs(U.d)/LAM; b1=abs(W.v)+abs(W.d)/LAM
        if dual: a1+=(abs(dU.v)+abs(m.v))/LAM+(abs(dU.d)+abs(m.d))/LAM**2; b1+=(abs(dW.v)+abs(n.v))/LAM+(abs(dW.d)+abs(n.d))/LAM**2
        if not a1*rho+b1*rho**2<1: return None
    k=arb(0)
    for m in (N-1,N):
        for F,w in ((od.f[0],1),(od.f[1],1),(od.f[3],1),(od.g,LAM)):
            x=F[m]; x=x if isinstance(x,Du) else Du(x); k=k.max(abs(x.v)/w*rho**m).max(abs(x.d)/(w*LAM)*rho**m)
    return arb(k.abs_upper())
def prove(sc,r,nb=2,x0='0.002',parts=(90,60),full=False):
    sc=arb(sc); s=sc+arb(0,r); I=arb(0,r); N=80; h=(4*s+1)/3
    ob=P4(s,N); 
    if not bound_tail(ob,[arb(0),h/2,arb(2)/3],False) or not bound_tail(ob,[h/2],True): return False,'tail'
    k=arb(0)
    for F in (ob.f[0],ob.f[1],ob.g,ob.f[3]):
        for m in (N-1,N): k=k.max(abs(F[m])*Q.RHO**m)
    ob.K=arb(k.abs_upper()); rr=arb(1)/20; q=((arb(1)/2+rr)**2/(arb(1)/2-rr))/Q.RHO; T=[arb(0,float((ob.K*q**(N+1)/(1-q)/rr**k*20).abs_upper())) for k in range(4)]     # factor 20: bounded factors y^(h/2), z^-s, log
    def err(y): qq=arb((y/Q.RHO).abs_upper()); return arb(0,float((ob.K*qq**(N+1)/(1-qq)).abs_upper()))
    ob.err=err
    oc=P4(sc,N); od=P4(Du(s,arb(1)),N)
    dv=lambda x: x.d if isinstance(x,Du) else arb(0)
    E0=rows0(oc); E1=[[dv(x) for x in row] for row in rows0(od)]
    K0=tail_s(od,N)
    if K0 is None: return False,'tail_s'
    Ts=[arb(0,float((K0*LAM**2*100*q**(N+1)/(1-q)/rr**k).abs_upper())) for k in range(4)]; E1=[[x+Ts[m] for m,x in enumerate(row_)] for row_ in E1]      # derivative of the rest of the series
    E=[[E0[i][m]+I*E1[i][m]+T[m] for m in range(4)] for i in range(4)]; sg=[1,-1,1,-1]
    MT=arb_mat(E).transpose(); C0=arb_mat([[x+t for x,t in zip(row,T)] for row in E0]).transpose().solve(arb_mat([[sg[m]*(E0[i][m]+T[m]) for i in range(4)] for m in range(4)])).transpose()
    try: C=MT.solve(arb_mat([[sg[m]*E[i][m] for i in range(4)] for m in range(4)])).transpose()
    except ZeroDivisionError: return False,'solve'
    for it in range(6):
        W=arb_mat([[sg[m]*E1[i][m]-sum((C[i,k]*E1[k][m] for k in range(4)),arb(0)) for i in range(4)] for m in range(4)]); C1=MT.solve(W).transpose()       # C' = (D'-C E')E^-1
        new=arb_mat([[C0[i,j]+I*C1[i,j] for j in range(4)] for i in range(4)]); C=arb_mat([[C[i,j].intersection(new[i,j]) for j in range(4)] for i in range(4)])
    pi=arb.pi(); S=[(pi*(x-s)).sin()**2 for x in ob.h]; b2=pi*(2*pi*(h-s)).sin()
    row=[C[3,0]*S[0],C[3,1]*S[1]+C[3,2]*b2,C[3,2]*S[1],C[3,3]*S[3]]; zrow=[sum((row[j]*C[j,k] for j in range(4)),arb(0)) for k in range(4)]
    # a_1..a_nb : linear in f_m with constant coefficients (kappa = 2/3)
    ka=arb(2)/3; A=[]
    for n in range(1,nb+1):
        co=[arb(4)**(-(n-m))*poch(ka+m,n-m)**2/(fac(n-m)*poch(2*ka+n+m-arb(1)/2,n-m)) for m in range(n+1)]
        A.append(sum((co[m]*(oc.f[3][m]+I*dv(od.f[3][m])) for m in range(n+1)),arb(0)))
    if not all(a>0 for a in A): return False,'a_n '+' '.join(a.str(4) for a in A)
    x0=arb(x0); hh=ob.h[1]; y=x0*x0/(1-x0); u=arb(0).union(arb(y.abs_upper())); ser=lambda F: sum((F[m]*u**m for m in range(1,N+1)),F[0])+ob.err(u)
    L=abs(y.log())/2; Y=(hh/2*y.log()).exp(); low=row[0]*ser(ob.f[0]); up=abs(row[1])*Y*abs(ser(ob.f[1]))+abs(row[2])*Y*(abs(ser(ob.g))+L*abs(ser(ob.f[1])))+abs(row[3])*(arb(2)/3*y.log()).exp()*abs(ser(ob.f[3]))
    if not low-up>0: return False,'x0 '+(low-up).str(4)
    b=arb(4)/3+2*nb; c=A[-1]*pi**2*(2*b).gamma()*(2*b-1).gamma()/(2*b.gamma()**4); E_=arb(0); nz,nx=parts
    def add(zl,zr,v):
        if v<0: return arb(0)
        return arb(v.abs_upper())*kb(b,zr)/zl**2*(zr-zl)
    z1=arb('0.02'); y1=z1*z1/(1-z1); u=arb(0).union(arb(y1.abs_upper())); Y=(hh/2*y1.log()).exp(); Lz=abs(y1.log())/2
    M=abs(zrow[0])*abs(ser(ob.f[0]))+abs(zrow[1])*Y*abs(ser(ob.f[1]))+abs(zrow[2])*Y*(abs(ser(ob.g))+Lz*abs(ser(ob.f[1])))+abs(zrow[3])*(arb(2)/3*y1.log()).exp()*abs(ser(ob.f[3])); E_+=arb(M.abs_upper())*kb(b,z1)/z1
    zs=[z1+(arb(1)/2-z1)*k/nz for k in range(nz+1)]
    for k in range(nz): zz=zs[k].union(zs[k+1]); E_+=add(zs[k],zs[k+1],sum((zrow[j]*ob.fun(j,zz) for j in range(4)),arb(0)))
    lx=(arb(1)/(2*x0)).log(); xs=[x0*(lx*k/nx).exp() for k in range(nx)]+[arb(1)/2]
    for k in range(nx): xx=xs[k].union(xs[k+1]); E_+=add(1-xs[k+1],1-xs[k],sum((row[j]*ob.fun(j,xx) for j in range(4)),arb(0))*(((1-xx)/xx).log()*s).exp())
    msg='c %s E %s'%(c.str(4),E_.str(4))
    if full: msg+=' C4 '+' '.join(C[3,j].str(4) for j in range(4))+' low-up '+(low-up).str(3)+' a '+' '.join(a.str(3) for a in A)
    return bool(c-E_>0),msg
