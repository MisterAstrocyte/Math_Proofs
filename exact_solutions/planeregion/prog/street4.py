"""street4.py: the fourth family at the point P_s: order 4 equation with e_2 = e_3 = street = (8s+2)/3, h = (4s+1)/3 (double), h_4 = 4/3.  Ball arithmetic (python-flint).
Basis near z=0: F_1, F_2 (street functions), V = d/dh of the series at the double exponent, F_4.   All series in y = z^2/(1-z), radius 4.
Proves for an interval of s:  a_n^(4) > 0 for all n >= 1."""
from flint import arb, fmpq, ctx, arb_mat
import sys, time
ctx.prec=160
def esym(v):
    p=[arb(1)]
    for x in v: p=[(p[i] if i<len(p) else arb(0))+(x*p[i-1] if i>0 else arb(0)) for i in range(len(p)+1)]
    return p
def middle(al,be):
    """coefficients q3,q2,q1 of the middle polynomial -2 th^4+q3 th^3+q2 th^2+q1 th+q0 (exponents 0,1/2,1,3/2 at the point 1, no logarithm)"""
    n=4; ea=esym(al); eb=esym(be); Q0=[(-1)**(n-m)*ea[n-m] for m in range(n+1)]; Q2=[eb[n-m] for m in range(n+1)]
    q=[None]*5; q[4]=arb(-2); q[3]=-(Q0[3]+Q2[3]); q[2]=arb(3)/4-Q0[2]-Q2[2]; B=Q2[3]; R2p=q[2]+2*Q2[2]
    w=arb(3)/4-3*B/4+R2p/2; q[1]=w-Q0[1]-Q2[1]; return Q0,q,Q2
def ev(Q,x):
    r=arb(0)
    for c in reversed(Q): r=r*x+c
    return r
def dev(Q,x):
    r=arb(0)
    for m in range(len(Q)-1,0,-1): r=r*x+m*Q[m]
    return r
class Point:
    def __init__(o,s,h2,h3,N=80,conf=False):
        o.s=s; h4=2+8*s/3-h2-h3; o.h=[arb(0),h2,h3,h4]; o.N=N; o.conf=conf; h=o.h
        # t-equation: gives the accessory number through c_1 of the first function
        al=[(x-s)/2 for x in h]; be=[s/6+arb(j)/3 for j in range(4)]; Q0,q,Q2=middle(al,be); x=-be[0]; q[0]=-(q[4]*x**4+q[3]*x**3+q[2]*x**2+q[1]*x)
        P=arb(1)
        for a in al: P*=al[0]+1-a
        c1=-ev(q,al[0])/P; f1=s+arb(27)/4*c1
        # y-equation in the variable -y/4: roots h_i/2 and -(h_j-s)
        A=[x/2 for x in h]; Bn=[x-s for x in h]; R0,r,R2=middle(A,Bn); P0=arb(1)
        for a in A: P0*=1-a
        # f_1 y = f_1 (-4)(-y/4): coefficient in -y/4 is -4 f1 = -r(0)/R0(1)
        r[0]=4*f1*P0; o.R=(R0,r,R2); o.f=[]; o.g=None
        for i in range(4):
            if conf and i==2: continue
            o.f.append(o.series(h[i]/2,False))
        if conf:
            f,g=o.series(h[1]/2,True); o.f.insert(2,None); o.g=g      # d/dh = (1/2) d/dkappa
    def series(o,ka,der):
        R0,r,R2=o.R; A=[x/2 for x in o.h]; f=[arb(1)]; g=[arb(0)]
        for m in range(1,o.N+1):
            x=ka+m; D=arb(1)
            for a in A: D*=x-a
            U=ev(r,x-1); num=U*f[m-1]; W=None
            if m>1: W=ev(R2,x-2); num+=W*f[m-2]
            v=-num/D
            if der:
                dD=arb(0)
                for i in range(4):
                    t=arb(1)
                    for j in range(4):
                        if j!=i: t*=x-A[j]
                    dD+=t
                dn=dev(r,x-1)*f[m-1]+U*g[m-1]
                if m>1: dn+=dev(R2,x-2)*f[m-2]+W*g[m-2]
                g.append(-(dn+v*dD)/D)
            f.append(v)
        c=arb(1); F=[];G=[]
        for m in range(o.N+1): F.append(f[m]*c); G.append(g[m]*c/2 if der else arb(0)); c=c*arb(-1)/4      # back to powers of y; d/dh
        return (F,G) if der else F
    def tail(o,F,y):
        # rest of the series: |f_m| <= bound (1/3)^m  is checked from the last terms (ratio of the terms -> 1/4); proved in proveratio
        return arb(0)
    def fun(o,i,z):
        """value of the i-th basis function at z (ball inside (0,1/2])"""
        y=z*z/(1-z); L=y.log(); s=arb(0)
        if o.conf and i==2:
            F=o.f[1]; t=arb(0)
            for m in range(o.N,-1,-1): s=s*y+F[m]; t=t*y+o.g[m]
            e=o.err(y); return (o.h[1]/2*L).exp()*(t+L/2*s+e*(1+abs(L)))
        F=o.f[i]
        for m in range(o.N,-1,-1): s=s*y+F[m]
        return (o.h[i]/2*L).exp()*(s+o.err(y))
    def err(o,y):
        # |f_m|,|g_m| <= K 2^(-m) for m > N, so the rest is at most K (y/2)^(N+1)/(1-y/2)
        q=arb((y/2).abs_upper()); return arb(0,float((o.K*q**(o.N+1)/(1-q)).abs_upper())) if hasattr(o,'K') else arb(0)
RHO=arb(7)/5
def bound_tail(o,kas,dual):
    """checks for all m > N: |f_m| <= K RHO^(-m) (and the same for g); sets o.K.  In powers of y; the recursion is
    f_m = (1/4) r(x-1)/R0(x) f_(m-1) - (1/16) R2(x-2)/R0(x) f_(m-2),  x = kappa+m."""
    R0,r,R2=o.R; e=arb(0).union(arb(1)/(o.N+1)); A=[x/2 for x in o.h]; ok=True
    for ka in kas:
        # all polynomials divided by m^4, eps = 1/m
        X=1+ka*e; D=arb(1); dl=arb(0)
        for a in A: D*=X-a*e; dl+=1/(X-a*e)
        if not D>0: return False
        X1=1+(ka-1)*e; X2=1+(ka-2)*e
        pol=lambda Q,Y: sum((Q[k]*Y**k*e**(4-k) for k in range(5)),arb(0)); dpol=lambda Q,Y: sum((k*Q[k]*Y**(k-1)*e**(5-k) for k in range(1,5)),arb(0))
        U=abs(pol(r,X1)/D)/4; W=abs(pol(R2,X2)/D)/16; tot=U*RHO+W*RHO**2
        if dual:
            dU=abs(dpol(r,X1)/D)/4+U*e*abs(dl); dW=abs(dpol(R2,X2)/D)/16+W*e*abs(dl); tot+=(dU+dW*RHO)*RHO        # each derivative brings a factor <= 1 (dpol is divided by m^4 only, e inside)
        ok=ok and bool(tot<1)
    return ok
def taylor(o,J=4):
    """rows: Taylor coefficients (orders 0..3) of z^(-s) x basis function at z = 1/2"""
    H=arb(1)/2
    mul=lambda a,b:[sum((a[i]*b[k-i] for i in range(k+1)),arb(0)) for k in range(J)]
    def pw(a,p):
        r=[(a[0].log()*p).exp()]
        for k in range(1,J): r.append(sum(((p*j-(k-j))*a[j]*r[k-j] for j in range(1,k+1)),arb(0))/(k*a[0]))
        return r
    def lg(a):
        r=[a[0].log()]
        for k in range(1,J): r.append((a[k]-sum((j*r[j]*a[k-j] for j in range(1,k)),arb(0))/k)/a[0])
        return r
    z=[H,arb(1),arb(0),arb(0)][:J]; om=[H,arb(-1),arb(0),arb(0)][:J]; y=mul(mul(z,z),pw(om,arb(-1))); zs=pw(z,-o.s); L=lg(y)
    rr=arb(1)/20; yy=(H+rr)**2/(H-rr); q=yy/RHO; T=[arb(0,float((o.K*q**(o.N+1)/(1-q)/rr**k).abs_upper())) for k in range(J)]
    def ser(F):
        P=[arb(0)]*J
        for m in range(o.N,-1,-1): P=mul(P,y); P[0]=P[0]+F[m]
        return [a+b for a,b in zip(P,T)]
    rows=[]
    for i in range(4):
        if o.conf and i==2:
            S=ser(o.f[1]); G=ser(o.g); LS=mul([x/2 for x in L],S); q=[a+b for a,b in zip(G,LS)]; rows.append(mul(mul(q,pw(y,o.h[1]/2)),zs))
        else: rows.append(mul(mul(ser(o.f[i]),pw(y,o.h[i]/2)),zs))
    return rows
def poch(x,n):
    r=arb(1)
    for k in range(n): r*=x+k
    return r
def fac(n):
    r=1
    for k in range(2,n+1): r*=k
    return r
def an(o,i,n):
    ka=o.h[i]/2; F=o.f[i]
    return sum((F[m]*arb(4)**(-(n-m))*poch(ka+m,n-m)**2/(fac(n-m)*poch(2*ka+n+m-arb(1)/2,n-m)) for m in range(n+1)),arb(0))
def kb(b,z): return (b*z.log()).exp()*z.hypgeom_2f1(b,b,2*b)
def setup(s,N=80):
    h=(4*s+1)/3; o=Point(s,h,h,N=N,conf=True); k=arb(0)
    if not bound_tail(o,[arb(0),h/2,arb(2)/3],False) or not bound_tail(o,[h/2],True): return None
    for F in (o.f[0],o.f[1],o.g,o.f[3]):
        for m in (N-1,N): k=k.max(abs(F[m])*RHO**m)
    o.K=arb(k.abs_upper())
    def err(y): q=arb((y/RHO).abs_upper()); return arb(0,float((o.K*q**(o.N+1)/(1-q)).abs_upper()))
    o.err=err
    E=arb_mat([[x for x in r] for r in taylor(o)]); D=arb_mat([[(-1)**m*E[i,m] for m in range(4)] for i in range(4)]); C=E.transpose().solve(D.transpose()).transpose(); o.C=C
    pi=arb.pi(); S=[(pi*(x-s)).sin()**2 for x in o.h]; o.S=S; b2=pi*(2*pi*(h-s)).sin()
    row=[C[3,0]*S[0],C[3,1]*S[1]+C[3,2]*b2,C[3,2]*S[1],C[3,3]*S[3]]; o.row=row
    o.zrow=[sum((row[j]*C[j,k] for j in range(4)),arb(0)) for k in range(4)]; return o
def prove_family4(s,x0=None,nb=2,parts=(260,120),verbose=False):
    """True if a_n^(4) > 0 is proved for all n >= 1 at P_s (s a ball).
    n < nb: directly.  n >= nb: Phi_4 > 0 for 0 < x=1-z <= x0, and the part of int z^-2 k_b Phi_4 with Phi_4 > 0, z < 1-x0, is smaller than the whole integral at b = h_4+2 nb."""
    o=setup(s)
    if o is None: return False,'setup'
    A=[an(o,3,n) for n in range(1,nb+1)]
    if not all(a>0 for a in A): return False,'a_n'
    row=o.row; h=o.h[1]
    if x0 is None: x0=arb('0.008')
    # positivity near z=1: lower bound of the first term, upper bounds of the others (x^h |log x| grows for x < exp(-1/h))
    if not x0<(-1/h).exp(): return False,'x0'
    y=x0*x0/(1-x0); u=arb(0).union(arb(y.abs_upper())); ser=lambda F: sum((F[m]*u**m for m in range(1,o.N+1)),F[0])+o.err(u)
    L=abs(y.log())/2; Y=(h/2*y.log()).exp()
    low=row[0]*ser(o.f[0]); up=abs(row[1])*Y*abs(ser(o.f[1]))+abs(row[2])*Y*(abs(ser(o.g))+L*abs(ser(o.f[1])))+abs(row[3])*(arb(2)/3*y.log()).exp()*abs(ser(o.f[3]))
    if not low-up>0: return False,'x0 not positive '+(low-up).str(4)
    b=o.h[3]+2*nb; pi=arb.pi(); c=A[-1]*pi**2*(2*b).gamma()*(2*b-1).gamma()/(2*b.gamma()**4)
    # upper bound of the positive part on (0,1-x0)
    E=arb(0); nz,nx=parts
    def add(zl,zr,v):
        nonlocal E
        v=arb(v.abs_upper()) if not v<0 else arb(0)
        if v>0 or not v==0: E+=v*kb(b,zr)/zl**2*(zr-zl)
    # z in (0,.02]: |Phi_4| <= sum |zrow_k| |F_k| with F_k <= bound at .02, times int z^(b-2)
    z1=arb('0.02'); y1=z1*z1/(1-z1); u=arb(0).union(arb(y1.abs_upper())); Y=(h/2*y1.log()).exp(); Lz=abs(y1.log())/2
    M=abs(o.zrow[0])*abs(ser(o.f[0]))+abs(o.zrow[1])*Y*abs(ser(o.f[1]))+abs(o.zrow[2])*Y*(abs(ser(o.g))+Lz*abs(ser(o.f[1])))+abs(o.zrow[3])*(arb(2)/3*y1.log()).exp()*abs(ser(o.f[3]))
    E+=arb(M.abs_upper())*kb(b,z1)/z1**2*z1          # k_b(z) z^-2 grows for b>2
    zs=[z1+(arb(1)/2-z1)*k/nz for k in range(nz+1)]
    for k in range(nz):
        zz=zs[k].union(zs[k+1]); v=sum((o.zrow[j]*o.fun(j,zz) for j in range(4)),arb(0)); add(zs[k],zs[k+1],v)
    lx=(arb(1)/(2*x0)).log(); xs=[x0*(lx*k/nx).exp() for k in range(nx)]+[arb(1)/2]
    for k in range(nx):
        xx=xs[k].union(xs[k+1]); v=sum((row[j]*o.fun(j,xx) for j in range(4)),arb(0))
        g=((1-xs[k])/xs[k])  # (z/x)^s: evaluated on the piece
        w=(((1-xx)/xx).log()*o.s).exp(); add(1-xs[k+1],1-xs[k],v*w)
    if verbose: print('   c(b)=',c.str(6),' positive part left of 1-x0 <=',E.str(6),' low-up',(low-up).str(4),' a:',[a.str(5) for a in A])
    return bool(c-E>0),'c-E '+(c-E).str(4)
