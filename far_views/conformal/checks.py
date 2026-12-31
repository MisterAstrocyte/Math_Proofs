# Checks for Section 3 and Appendix B of "The critical Ising magnet seen from far away" (ordinary numbers; the proofs do not use them).  python3 checks.py   (about 10 seconds, one thread; numpy, scipy, mpmath)
import os
os.environ["OMP_NUM_THREADS"]="1"; os.environ["OPENBLAS_NUM_THREADS"]="1"
import itertools, json, sys
import numpy as np, mpmath as mp
out={}
def say(k,v): out[k]=v; print(k,":",v)
rng=np.random.default_rng(1)

# 1. truncated inequality 2(<AB>-<A><B>) <= sum_{A1,B1 odd} <A1 B1><A1^c B1^c>, and Gaussian domination
def ferro(N,nA,nB,trials):
    conf=np.array(list(itertools.product([-1,1],repeat=N)),dtype=float); r=[1e9]*3
    for _ in range(trials):
        J=np.triu(rng.exponential(1.0,(N,N))*(rng.random((N,N))<rng.uniform(0.2,1)),1)*rng.uniform(0.05,1.5)
        w=np.exp(np.einsum('ci,ij,cj->c',conf,J,conf)); w/=w.sum()
        m=lambda idx: float((w*np.prod(conf[:,list(idx)],axis=1)).sum()) if len(idx) else 1.0
        A=list(range(nA)); B=list(range(nA,nA+nB)); lhs=2*(m(A+B)-m(A)*m(B)); rhs=0
        for ka in range(1,nA+1,2):
            for A1 in itertools.combinations(A,ka):
                for kb in range(1,nB+1,2):
                    for B1 in itertools.combinations(B,kb):
                        rhs+=m(list(A1)+list(B1))*m([a for a in A if a not in A1]+[b for b in B if b not in B1])
        S=[[m([i,j]) for j in range(N)] for i in range(N)]
        def wick(l): return 1.0 if not l else sum(S[l[0]][l[k]]*wick(l[1:k]+l[k+1:]) for k in range(1,len(l)))
        r=[min(r[0],rhs-lhs),min(r[1],lhs),min(r[2],wick(A+B)-m(A+B))]
    return r
for c in [(8,2,2,300),(9,2,4,200),(9,4,4,100)]: say("1 ferromagnets N,|A|,|B|,number=%s: smallest rhs-lhs, truncated function, Wick-<AB>"%(c,),ferro(*c))

# sphere quadrature
nt,nph=80,160; z,wz=np.polynomial.legendre.leggauss(nt); ph=2*np.pi*np.arange(nph)/nph
Zq,Pq=np.meshgrid(z,ph,indexing='ij'); Nn=np.stack([np.sqrt(1-Zq**2)*np.cos(Pq),np.sqrt(1-Zq**2)*np.sin(Pq),Zq],-1); Wq=np.repeat(wz[:,None],nph,1)*2*np.pi/nph
def flux(T,center,eps,v): y=center+eps*Nn; return float(eps**2*np.sum(Wq*np.einsum('...m,...mn,...n->...',Nn,T(y),v(y))))
I=np.eye(3); c0=1/(4*np.pi)
def g0(x): return c0/np.linalg.norm(x,axis=-1)
def g1(x): r=np.linalg.norm(x,axis=-1)[...,None]; return -c0*x/r**3
def g2(x): r=np.linalg.norm(x,axis=-1)[...,None,None]; return c0*(3*x[...,:,None]*x[...,None,:]/r**5-I/r**3)
def g3(x):
    r=np.linalg.norm(x,axis=-1)[...,None,None,None]; xxx=x[...,:,None,None]*x[...,None,:,None]*x[...,None,None,:]
    dx=np.einsum('ij,...k->...ijk',I,x)+np.einsum('ik,...j->...ijk',I,x)+np.einsum('jk,...i->...ijk',I,x); return c0*(-15*xxx/r**7+3*dx/r**5)
x1=np.array([0.3,-0.2,0.5]); x2=np.array([1.4,0.7,-0.6]); a=np.array([0.3,1.1,-0.7]); b=np.array([0.2,-0.9,0.4])
om=np.array([[0,1.,-.5],[-1,0,.3],[.5,-.3,0]]); k=lambda u:2*(u@b)[...,None]*u-(u**2).sum(-1)[...,None]*b

# 2. free field, trace-free T
def Tphi(y,improved=True):
    A,B=y-x1,y-x2; p,q=g1(A),g1(B); s=np.einsum('...i,...i',p,q)[...,None,None]
    pq=p[...,:,None]*q[...,None,:]; pq=pq+np.swapaxes(pq,-1,-2); t=pq-I*s
    if improved: t=t-0.25*(g2(A)*g0(B)[...,None,None]+g2(B)*g0(A)[...,None,None]+pq-2*I*s)
    return t
S=float(g0(x1-x2)); dS=g1(x1-x2)
say("2 free field: translation flux, -a.dS2",[flux(Tphi,x1,.4,lambda y:0*y+a),float(-a@dS)])
say("2 free field: linear dilation term / S2 (expected -1/2), radius 0.4 and 0.9",[flux(Tphi,x1,.4,lambda y:y-x1)/S,flux(Tphi,x1,.9,lambda y:y-x1)/S])
say("2 free field: rotation term, quadratic term",[flux(Tphi,x1,.4,lambda y:(y-x1)@om.T),flux(Tphi,x1,.4,lambda y:k(y-x1))])
say("2 free field: flux of K at radius 5, 20, 80",[flux(Tphi,0*x1,R,k) for R in (5.,20.,80.)])
say("2 canonical T: largest trace on a sphere, dilation term/S2 at radius 0.4 and 0.9",[float(np.abs(np.einsum('...ii',Tphi(x1+.7*Nn,False))).max())]+[flux(lambda y:Tphi(y,False),x1,e,lambda y:y-x1)/S for e in (.4,.9)])

# 3. log-periodic example
s=mp.mpf('0.75'); q=2; w=2*mp.pi/mp.log(q); G0=mp.gamma(2*s-1); G1=mp.gamma(2*s-1+1j*w)
Sl=lambda r: mp.mpf(r)**(-2*s)*(G0+mp.re(G1*mp.mpf(r)**(-1j*w)))
num=lambda r: mp.quad(lambda t: mp.e**(t*(2*s-1))*(1+mp.cos(w*t))*mp.e**(-mp.e**t*r),mp.linspace(-60,8,69))/r
say("3 log-periodic S: formula, integral at r=0.7",[mp.nstr(Sl(.7),15),mp.nstr(num(.7),15)])
say("3 S(2r)/S(r) 2^{2s} - 1 at r=1,1.2,1.5",[mp.nstr(Sl(2*r)/Sl(r)*2**(2*s)-1,5) for r in (1,1.2,1.5)])
say("3 S(1.5r)/S(r) 1.5^{2s} - 1 at r=1,1.2,1.5",[mp.nstr(Sl(1.5*r)/Sl(r)*mp.mpf(1.5)**(2*s)-1,5) for r in (1,1.2,1.5)])

# 4. three points in (d phi)^2 ; M = -dd(1/(4 pi r))
M=lambda x: -g2(x)
S2f=lambda x: 2*np.trace(M(x)@M(x)); S3f=lambda p,q,r: 8*np.trace(M(p-q)@M(q-r)@M(r-p))
rat=lambda p,q,r: float(S3f(p,q,r)/np.sqrt(S2f(p-q)*S2f(q-r)*S2f(r-p))); o=np.zeros(3); e1,e2=I[0],I[1]
say("4 S3/sqrt(S2S2S2): line, equilateral, right isosceles",[rat(o,e1,2.7*e1),rat(o,e1,.5*e1+np.sqrt(.75)*e2),rat(o,e1,e2)])
say("4 S2 r^6 (4 pi)^2 (expected 12)",float(S2f(np.array([.3,1.2,-.5]))*np.linalg.norm([.3,1.2,-.5])**6*(4*np.pi)**2))

# 5. largest wiggle W
for ss in ('0.518','0.6','0.75','1.0'):
    t=mp.mpf(ss); row=[]
    for qq in (2,3,5,10,100):
        ww=2*mp.pi/mp.log(qq); row.append(mp.nstr(2*sum(abs(mp.gamma(2*t-1+1j*n*ww)) for n in range(1,40))/mp.gamma(2*t-1),4))
    say("5 W for s=%s, q=2,3,5,10,100"%ss,row)

# 6. sigma0=(d phi)^2 with the trace-free T
S2s=lambda p,q: float(2*np.einsum('ab,ab',M(p-q),M(p-q)))
def Ts(y):
    A,B=y-x1,y-x2; m=M(x1-x2); A1,A2=-g2(A),-g2(B); B1,B2=-g1(A),-g1(B); C1,C2=-g3(A),-g3(B)
    hh=np.einsum('...ma,ab,...nb->...mn',A1,m,A2); hh=hh+np.swapaxes(hh,-1,-2)
    gt=np.einsum('...a,ab,...mnb->...mn',B1,m,C2)+np.einsum('...b,ab,...mna->...mn',B2,m,C1); tr=np.einsum('...ra,ab,...rb->...',A1,m,A2)
    return 4*(0.75*hh-0.25*gt-0.5*I*tr[...,None,None])
h=1e-4; grad1=np.array([(S2s(x1+h*e,x2)-S2s(x1-h*e,x2))/(2*h) for e in I]); SS=S2s(x1,x2)
F=lambda p,q: 2*np.sum(g1(p-q)**2)
K1=flux(Ts,x1,.4,lambda y:k(y-x1)); K1b=flux(Ts,x1,.8,lambda y:k(y-x1)); K2=flux(Ts,x2,.4,lambda y:k(y-x2))
say("6 (d phi)^2: largest trace on a sphere",float(np.abs(np.einsum('...ii',Ts(x1+.5*Nn))).max()))
say("6 translation flux, -a.dS2",[flux(Ts,x1,.4,lambda y:0*y+a),float(-a@grad1)])
say("6 linear dilation term / S2 (expected -3), rotation term / S2",[flux(Ts,x1,.4,lambda y:y-x1)/SS,flux(Ts,x1,.4,lambda y:(y-x1)@om.T)/SS])
say("6 quadratic term at radius 0.4, 0.8, and its ratio to b.d<phi^2 sigma0> (expected -1)",[K1,K1b,float(K1/((F(x1+h*b,x2)-F(x1-h*b,x2))/(2*h)))])
say("6 flux of K at radius 10, 40",[flux(Ts,0*x1,R,k) for R in (10.,40.)])
say("6 sum of all terms of the conformal identity (expected 0)",float(-(k(x1)@grad1-k(x2)@grad1)-3*(2*b@x1+2*b@x2)*SS+K1+K2))

# 7. couplings of the log-periodic Gaussian ferromagnet
n=48; kk=2*np.pi*np.arange(n)/n; e=2-2*np.cos(kk); E=(e[:,None,None]+e[None,:,None]+e[None,None,:]).astype(complex)
for (ss,qq,ep) in [(0.6,20,0.9),(0.75,20,1.0),(1.0,5,1.0),(0.518,100,1.0)]:
    ww=2*np.pi/np.log(qq); f=lambda al,zz: zz**(al/2-1)*np.pi/(2*np.sin(np.pi*al/2))
    Z=E.copy(); Z[0,0,0]=1; g=(f(2*ss-1+0j,Z)+ep/2*(f(2*ss-1+1j*ww,Z)+f(2*ss-1-1j*ww,Z))).real; inv=1/g; inv[0,0,0]=0
    J=-np.fft.ifftn(inv).real; d=-J[0,0,0]; J[0,0,0]=np.inf; mn=J.min(); J[0,0,0]=0
    say("7 couplings (s,q,eps)=%s: smallest J(x), J(1,0,0), sum of J / diagonal"%((ss,qq,ep),),[float(mn),float(J[1,0,0]),float(J.sum()/d)])

# 8. flow of boosted double cones
eta=np.diag([1.,-1,-1]); dot=lambda p,q:p@eta@q; mx=0
for _ in range(200):
    v=rng.normal(size=2); v*=rng.uniform(0,.9)/np.linalg.norm(v); bb=np.linalg.norm(v); ga=1/np.sqrt(1-bb*bb)
    B=np.eye(3); B[0,0]=ga; B[0,1:]=B[1:,0]=ga*v; B[1:,1:]+=(ga-1)*np.outer(v,v)/bb**2; ee=B@np.array([1.,0,0]); r=rng.uniform(.3,3); x=rng.normal(size=3); y=np.linalg.inv(B)@(x-r*ee)
    f=B@(np.pi/r*np.array([r*r-y@y,-2*y[0]*y[1],-2*y[0]*y[2]])); mx=max(mx,np.abs(f-(2*np.pi*x-np.pi/r*(2*dot(ee,x)*x-dot(x,x)*ee))).max()/(1+np.abs(f).max()))
say("8 flow of 200 boosted double cones: largest relative difference",float(mx))
# 9. Cauchy's formula 1/(z g(z)) = int nu(dt)/(z+t), nu(dt) = Im(1/g(-t+i0)) dt/(pi t), for the log-periodic g with s=0.75, q=5, kappa=0.5
s9=mp.mpf('0.75'); w9=2*mp.pi/mp.log(5); kap=mp.mpf('0.5')
f9=lambda al,lz: mp.e**((al/2-1)*lz)*mp.pi/(2*mp.sin(mp.pi*al/2))          # int m^{al-1}/(z+m^2) dm with log z = lz
g9=lambda lz: f9(2*s9-1,lz)+kap/2*(f9(2*s9-1+1j*w9,lz)+f9(2*s9-1-1j*w9,lz))
dens=lambda u: mp.im(1/g9(u+1j*mp.pi))/mp.pi                               # t = e^u
say("9 density of nu, scaled: smallest value over two periods (must be > 0)",float(min(dens(2*mp.log(5)*n/100)/mp.e**(2*mp.log(5)*n/100*(3-2*s9)/2) for n in range(100))))
say("9 Cauchy's formula at z=0.3, 2.7, 1+2i: relative error",[float(abs(mp.quad(lambda u: dens(u)/(zz+mp.e**u),mp.linspace(-90,90,91))*zz*g9(mp.log(zz))-1)) for zz in (mp.mpf('0.3'),mp.mpf('2.7'),mp.mpc(1,2))])

# 10. lemma on vector fields: a, c for a random mixture of masses with spin 1 and spin 0 parts; formulas for T', L' and decrease of r^3 (a-c)
from scipy.integrate import quad
ms=rng.uniform(.3,3,6); w1=rng.random(6); w0=rng.random(6)
def a_(r): x=ms*r; e_=np.exp(-x); return float(np.sum(w1*e_*(x*x+x+1)/(ms**2*r**3)+w0*e_*(1+x)/r**3))
def c_(r):                                     # from -(a+c) = longitudinal norm
    x=ms*r; e_=np.exp(-x); lon=float(np.sum(w1*2*(1+x)*e_/(ms**2*r**3)+w0*(x*x+2*x+2)*e_/r**3)); return -lon-a_(r)
Q=lambda f,r: quad(f,r,r+5,epsabs=1e-13,epsrel=1e-12,limit=200)[0]+quad(f,r+5,r+150,epsabs=1e-13,epsrel=1e-12,limit=400)[0]
TT=lambda r: 2*np.pi*Q(lambda p:(2*a_(p)+c_(p)*(1-r*r/p/p))*p,r); LL=lambda r: -2*np.pi*Q(lambda p:(a_(p)+c_(p)*r*r/p/p)*p,r); JJ=lambda r: Q(lambda p:c_(p)/p,r)
r0=1.3; hh=1e-3; d4=lambda f: (8*(f(r0+hh)-f(r0-hh))-(f(r0+2*hh)-f(r0-2*hh)))/(12*hh)
say("10 T' numerically and -4 pi r (a+J)",[float(d4(TT)),float(-4*np.pi*r0*(a_(r0)+JJ(r0)))])
say("10 L' numerically and 2 pi r (a+c-2J)",[float(d4(LL)),float(2*np.pi*r0*(a_(r0)+c_(r0)-2*JJ(r0)))])
grid=np.linspace(.05,12,400); vals=np.array([r**3*(a_(r)-c_(r)) for r in grid]); say("10 largest increase of r^3 N between neighbours on a grid (must be <= 0)",float(np.diff(vals).max()))
json.dump(out,open(os.path.join(os.path.dirname(os.path.abspath(sys.argv[0])),"checks.json"),"w"),indent=1)
