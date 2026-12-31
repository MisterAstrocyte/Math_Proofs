#!/usr/bin/env python3
"""Coupled layers: repeats the numbers of RESULT.md.  Needs numpy only.  About two minutes, one core."""
import os, sys, time
import numpy as np
from decimal import Decimal as Dm, getcontext
here=os.path.dirname(os.path.abspath(__file__)); data=os.path.join(here,'data') if os.path.isdir(os.path.join(here,'data')) else here
t0=time.time(); say=lambda *a: print(*a, flush=True)

# ---------- 1. exact correlations of the plane (determinants + Perk's quadratic recursion), decimal arithmetic ----------
def dexp(x): return x.exp()
def hyper(K):
    e=(2*K).exp(); return (e-1/e)/2,(e+1/e)/2            # sinh 2K, cosh 2K
def agm(a,b):
    eps=Dm(10)**(-getcontext().prec+5)
    while abs(a-b)>eps: a,b=(a+b)/2,(a*b).sqrt()
    return a
def energy(K):                                            # <s0 s1> on the square lattice (Onsager); 2/pi*K(k)=1/agm(1,k')
    sh,ch=hyper(K); k=2*sh/ch**2; kk=2*(sh/ch)**2-1
    return (ch/sh)*(1+kk/agm(Dm(1),(1-k*k).sqrt()))/2
def diag(K,N):
    s2=hyper(K)[0]**2; high=s2<1; k=s2 if high else 1/s2; half=Dm(1)/2
    b=[Dm(1)]; c=[Dm(1)]; n=1; tol=Dm(10)**(-getcontext().prec-3)
    while k**n>tol or n<N+5: b.append(b[-1]*k*(n-1-half)/n); c.append(c[-1]*k*(n-1+half)/n); n+=1
    L=len(b)
    a={m:(sum(b[j+m]*c[j] for j in range(L-m)) if m>=0 else sum(b[j]*c[j-m] for j in range(L+m))) for m in range(-N-2,N+3)}
    f=(lambda m:a[m+1]) if high else (lambda m:a[m])
    out=[Dm(1),abs(f(0))]; x=[1/f(0)]; y=[1/f(0)]; O=Dm(0)
    for n in range(1,N):                                  # Trench's recursion for the leading minors
        ex=sum(f(n-j)*x[j] for j in range(n)); ey=sum(f(-1-j)*y[j] for j in range(n)); den=1-ex*ey
        x,y=[((x[j] if j<n else O)-ex*(y[j-1] if j else O))/den for j in range(n+1)],[((y[j-1] if j else O)-ey*(x[j] if j<n else O))/den for j in range(n+1)]
        out.append(abs(out[-1]/x[0]))
    return out
def table(K,N):
    sh,ch=hyper(K); s2=sh**2; Kd=-((ch-1)/sh).ln()/2      # dual coupling: exp(-2Kd)=tanh K
    D=diag(K,N+1); E=diag(Kd,N+1); C={}; F={}
    for n in range(N+2): C[n,n]=D[n]; F[n,n]=E[n]
    x=C[0,1]=energy(K); F[0,1]=energy(Kd); tiny=Dm(10)**-12
    for n in range(1,N+1):
        A=(s2*D[n]**2+E[n]**2)/F[n-1,n]; B=s2*C[n-1,n]/F[n-1,n]
        c0=s2*D[n]*D[n+1]-E[n]*E[n+1]+A*A; c1=-2*A*B; c2=B*B-s2; r=abs(c1*c1-4*c0*c2).sqrt()
        good=[q for q in ((-c1+r)/(2*c2),(-c1-r)/(2*c2)) if D[n+1]<=q*(1+tiny) and q<=D[n]*(1+tiny) and 0<A-B*q<=1]
        x=min(good,key=lambda q:abs(q-(D[n]*D[n+1]).sqrt())); C[n,n+1]=x; F[n,n+1]=A-B*x
    g=lambda T,m,n:T[min(abs(m),abs(n)),max(abs(m),abs(n))]
    for d in range(1,N):
        for m in range(0,N-d):
            n=m+d; c=C[m,n]; f=F[m,n]
            F[m,n+1]=(s2*(c*c-g(C,m-1,n)*g(C,m+1,n))+f*f)/g(F,m,n-1)
            C[m,n+1]=(c*c+(f*f-g(F,m-1,n)*g(F,m+1,n))/s2)/g(C,m,n-1)
    return C
memo={}
def plane(K,cut=15):
    """matrix G[m,n] of the plane, chi, second-moment length xi"""
    if K in memo: return memo[K]
    xi=1/(np.log(1/np.tanh(K))-2*K); N=int(min(max(12,cut*xi),190)); getcontext().prec=60+3*N
    C=table(Dm(repr(K)),N+2); G=np.array([[float(C[min(m,n),max(m,n)]) for n in range(N)] for m in range(N)])
    r=np.arange(N); u=np.where(r==0,1,2); M=u[:,None]*u[None,:]; chi=(M*G).sum()
    memo[K]=(G,M,chi,np.sqrt((M*G*(r[:,None]**2+r[None,:]**2)).sum()/chi/4)); return memo[K]
say('1. plane: chi(0.1) =',round(float(plane(0.1)[2]),12),' series to order 13:',round(sum(c*np.tanh(.1)**i for i,c in enumerate([1,4,12,36,100,276,740,1972,5172,13492,34876,89764,229628,585508])),12))
G=plane(0.3)[0]
say('   G(0,1), G(1,1), G(0,2), G(1,2) at K=0.3 :',np.round([G[0,1],G[1,1],G[0,2],G[1,2]],10))

# ---------- 2. the two fences ----------
xg,wg=np.polynomial.legendre.leggauss(240); v=(xg+1)/2; p=np.pi*v**3; wp=3*v**2*wg/2
E1=4*np.sin(p/2)**2; E=E1[:,None]+E1[None,:]; W=wp[:,None]*wp[None,:]
say('2. Watson constant from the same quadrature:',round(float((W/np.sqrt(E*(E+4))).sum()),9),'(0.252731010)')
th=(np.arange(4096)+.5)*np.pi/4096
def heat(s,N): return np.array([(np.exp(-4*s*np.sin(th/2)**2)*np.cos(x*th)).mean() for x in range(N)])
def lower(K): return np.arctanh(1/(2*plane(K)[2]-1))
def upper(K,grid=70):
    G,M,chi,xi=plane(K); t=np.tanh(K); a=t+1/t-2*G[0,1]; best=(9.,0.)
    for s in np.r_[0,np.geomspace(.05,3*max(xi,1)**2,grid)]:
        h=heat(s,len(G)) if s else (np.arange(len(G))==0)*1.; L=(M*G*h[:,None]*h[None,:]).sum(); Ws=W*np.exp(-s*E)
        f=lambda q:(Ws/np.sqrt(E/a*(E/a+2*np.sinh(2*q)))).sum()-L
        if f(best[0])>0: continue
        lo,hi=1e-9,best[0]
        for _ in range(45):
            mid=np.sqrt(lo*hi); lo,hi=(mid,hi) if f(mid)>0 else (lo,mid)
        best=(hi,s)
    return best
say('   K      chi_2        xi_2    lower limit   upper limit   ratio   s of the best test   2*lower*chi  2*upper*chi')
for K in (0.15,0.20,0.25,0.30,0.35,0.40,0.42):
    G,M,chi,xi=plane(K); l=lower(K); u,s=upper(K)
    say(f'   {K:.2f}  {chi:11.6f} {xi:8.4f}   {l:.6f}      {u:.6f}     {u/l:.3f}   {s:8.3f}             {2*l*chi:.4f}      {2*u*chi:.4f}')
def root(f,a,b,n=26):
    for _ in range(n):
        c=round((a+b)/2,10); a,b=(c,b) if (f(a)>0)==(f(c)>0) else (a,c)
    return a,b
if len(sys.argv)>1 and sys.argv[1]=='curve':             # python3 check.py curve : the two curves of the figure
    with open(os.path.join(data,'curve.txt'),'w') as f:
        for K in (.15,.16,.17,.18,.19,.20,.21,.22,.23,.24,.25,.26,.27,.28,.29,.30,.31,.32,.33,.34,.35,.36,.37,.38,.39,.40,.41,.42):
            f.write(f'{K:.2f} {plane(K)[2]:.8f} {lower(K):.8f} {upper(K)[0]:.8f}\n')
    sys.exit()
a,b=root(lambda K:lower(K)-K,.19,.23); say('   equal couplings: disorder proved for K <=',round(a,6))
a,b=root(lambda K:upper(K,2)[0]-K,.22,.26); say('   equal couplings: order proved for K >=',round(b,6))

# ---------- 3. films ----------
def rho(N,chi):
    M=np.zeros((2*N-2,)*2)
    for n in range(N-1):
        if n<N-2: M[n,n+1]=chi
        if n>0: M[N-1+n,N-2+n]=chi
        M[n,N-1+n]=M[N-1+n,n]=chi-1
    return abs(np.linalg.eigvals(M)).max()
Tc={2:3.2076,4:3.8701,6:4.1179,8:4.2409,10:4.3117}
say('3. films of N layers, equal couplings: no order for K below ...  (measured 1/Tc, Laosiritaworn et al. 2003)')
for N in (2,3,4,5,6,8,10):
    a,b=root(lambda K:rho(N,plane(K)[2])*np.tanh(K)-1,.19,.34,20); say(f'   N={N:2d}  {a:.6f}   ',round(1/Tc[N],5) if N in Tc else '')

# ---------- 4. exact tests of every inequality on the 4 x 4 x infinity column (transfer matrix, 65536 states) ----------
n=16; idx=np.arange(2**n); S=np.array([1-2*((idx>>i)&1) for i in range(n)],float); st=lambda x,y:(x%4)*4+y%4
EN=sum(S[st(x,y)]*(S[st(x+1,y)]+S[st(x,y+1)]) for x in range(4) for y in range(4))
def V(v,q):
    a,b=np.exp(q),np.exp(-q)
    for i in range(n): v=v.reshape(-1,2,2**i); v=np.stack((a*v[:,0]+b*v[:,1],b*v[:,0]+a*v[:,1]),axis=1)
    return v.reshape(-1)
def column(K,q):
    D=np.exp(K*(EN-32)/2); T=lambda v:D*V(D*v,q); v=D/np.linalg.norm(D)
    for it in range(3000):
        w=T(v); lam=np.linalg.norm(w); w/=lam; d=abs(w-v).max(); v=w
        if d<1e-15: break
    u=S[0]*v; out=[]
    while len(out)<300:
        out.append(np.array([(u*S[i]*v).sum() for i in range(n)]))
        if len(out)>1 and out[-1].max()<1e-13: break
        u=T(u)/lam
    return np.array(out).T
tot=lambda G:G[:,0].sum()+2*G[:,1:].sum()
xs=[(x,y) for x in range(4) for y in range(4)]; w=dict(ir=9,tree=9,leb=9,leave=9,fence=9)
for K,q in ((.05,.30),(.12,.12),(.18,.20),(.22,.05),(.26,.02),(.30,.008)):
    G=column(K,q); m=G.shape[1]; t,tp=np.tanh(K),np.tanh(q); D=np.exp(K*(EN-32)); G1=np.array([(D*S[0]*S[i]).sum() for i in range(n)])/D.sum()
    a=t+1/t-2*G[1,0]; ap=tp+1/tp-2*G[0,1]
    for kx,ky in xs:
        H=np.array([np.cos(np.pi/2*(kx*x+ky*y)) for x,y in xs])@G
        for z in np.linspace(0,np.pi,9):
            if kx==ky==0 and z==0: continue
            gh=H[0]+2*(H[1:]*np.cos(z*np.arange(1,m))).sum(); e=4*np.sin(np.pi*kx/4)**2+4*np.sin(np.pi*ky/4)**2
            w['ir']=min(w['ir'],1/(e/a+4*np.sin(z/2)**2/ap)/gh)
    h=1e-4*q; d=(tot(column(K,q+h))-tot(column(K,q-h)))/(2*h); chi=tot(G); B=2*(G[:,:-1]*G[:,1:]).sum()
    if B<1: w['tree']=min(w['tree'],d/(2*chi**2*(1-B)))
    w['leb']=min(w['leb'],2*chi**2/d)
    for k in range(1,min(6,m-1)):
        for i,(x,y) in enumerate(xs):
            w['leave']=min(w['leave'],tp*sum(G1[j]*(G[st(x-X,y-Y),k-1]+G[st(x-X,y-Y),k+1]) for j,(X,Y) in enumerate(xs))/G[i,k])
    c=G1.sum(); r=tp*(2*c-1)
    if r<1: w['fence']=min(w['fence'],c*(1+2*tp*c/(1-r))/chi)
say('4. smallest (right side)/(left side); every number has to be >= 1:')
say('   infrared bound %.6f | dchi/dK\' >= 2chi^2(1-B) %.6f | dchi/dK\' <= 2chi^2 %.6f | leaving a layer %.6f | chi <= chi_1(1+2t\'chi_1/(1-(2chi_1-1)t\')) %.6f'%tuple(w[k] for k in ('ir','tree','leb','leave','fence')))

# ---------- 5. exponents ----------
nu,ga=0.629971,1.237075; say('5. d=3: 2(gamma-nu) = %.4f <= phi <= gamma = %.4f ; width 2nu-gamma = eta*nu = %.4f'%(2*(ga-nu),ga,2*nu-ga))
from math import gamma as Gm
for d in (2,3,4,5): k=Gm((d-1)/2)/(2**.5*Gm(d/2)); say(f'   constant (27 d/8) kappa_d^2 for d={d}: {27*d/8*k*k:.3f} ; cube version 4 d^4/(d-1)^2 = {4*d**4/(d-1)**2:.1f}')

# ---------- 6. size of delta(K') in the proof of the sharp law, d >= 5 (s = 1) ----------
def i0e(z):                                               # exp(-z) I_0(z)
    return np.array([(np.exp(-2*x*np.sin(th/2)**2)).mean() if x<2000 else (1+1/(8*x)+9/(128*x*x))/np.sqrt(2*np.pi*x) for x in np.atleast_1d(z)])
u=np.linspace(np.log(1e-6),np.log(1e9),3001); ss=np.exp(u); base=i0e(2*ss)
for d,Kc in ((5,0.1139),(6,0.0923),(7,0.0777)):
    t=np.tanh(Kc); A=1/t-t; f=ss*ss*base**d; B0=A*A*((f[1:]+f[:-1])/2*np.diff(u)).sum()          # int 1/E^2 = int s p_s(0)^d ds
    S=2*np.pi**(d/2)/Gm(d/2)/(2*np.pi)**d; dl=lambda k:4*np.sqrt(A*A*S*(k*A)**((d-4)/2)*(1/(d-4)+1/(8-d))*B0)
    say(f"6. d={d}: B0={B0:.4f}; leading form of delta(K') for small K':  "+'  '.join(f'{k:g}: {dl(k):.3f}' for k in (1e-3,1e-4,1e-5,1e-6)))

# ---------- 7. simulated critical points (Wolff clusters, crossing of <m^4>/<m^2>^2 for two sizes) ----------
rows=[list(map(float,l.split()[:8])) for fn in ('mc.txt','mc2.txt') for l in open(os.path.join(data,fn))]
for K in (0.30,0.35,0.40):
    best=[]
    for rs in (rows[:24],rows[24:]):
        d={}
        for r in rs:
            if abs(r[0]-K)<1e-9: d.setdefault(r[1],{})[int(r[2])]=(r[6],r[7])
        q=sorted((k,max(v),v) for k,v in d.items() if len(v)==2); D=[(k,v[L][0]-v[L//2][0],np.hypot(v[L][1],v[L//2][1])) for k,L,v in q]
        for (k1,d1,e1),(k2,d2,e2) in zip(D,D[1:]):
            if d1>0>=d2: x=k1+(k2-k1)*d1/(d1-d2); best.append((x,(k2-k1)*np.hypot(e1*d2,e2*d1)/(d1-d2)**2))
    chi=plane(K)[2]; say(f"7. K={K:.2f}: crossings K'_c = "+', '.join(f'{x:.5f}({1e5*e:.0f})' for x,e in best)+f"   limits {lower(K):.5f} ... {upper(K)[0]:.5f}   2 K'_c chi_2 = {2*best[-1][0]*chi:.3f}")
say('time',round(time.time()-t0),'s')
