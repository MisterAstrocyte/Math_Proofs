"""Repeats the numbers of the paper "The scaling functions of the Ising magnet" and tests its inequalities.
   use: python3 check.py            (needs numpy; about one minute)
   Stored results: tubes.txt (from tube.c), c_*.txt, d_*.txt, t_12.txt (from cube.c). Made with Claude, an AI model by Anthropic."""
import json, math, os, sys
import numpy as np
here=os.path.dirname(os.path.abspath(__file__)); R={}
# ---------------------------------------------------------------- the functions of the paper
def lcosh(r): r=np.abs(np.asarray(r,float)); return r+np.log1p(np.exp(-2*r))-math.log(2)
def smu(mu): return 1/6 if mu<1e-3 else .25*(1/(mu*math.tanh(mu))-(1/math.sinh(mu)**2 if mu<300 else 0))      # sum of u_j^2
def s3mu(mu): j=np.arange(1,200001)-.5; g=mu/math.tanh(mu); return float(((g/(mu*mu+(math.pi*j)**2))**3).sum())
def bisect(f,a,b,n=200):
    fa=f(a)
    for _ in range(n):
        c=(a+b)/2; fc=f(c)
        if (fc>0)==(fa>0): a,fa=c,fc
        else: b=c
        if abs(b-a)<1e-15*abs(b): break
    return (a+b)/2
def mu_of(q): s=(3-q)/12; return 0. if s>=1/6 else bisect(lambda m: smu(m)-s,1e-3,1e6)
def family(mu,t):
    t=np.asarray(t,float)
    if mu<1e-3: return lcosh(t)
    return lcosh(np.sqrt(mu*mu+mu/math.tanh(mu)*t*t))-lcosh(mu)
def low_prob(q,t): return np.log1p((np.cosh(math.sqrt(q)*np.asarray(t,float))-1)/q)
def low_circ(q,t): s=(3-q)/12; t=np.asarray(t,float); return np.log1p(2*s*t*t)/(4*s) if s>1e-12 else t*t/2
def low4(q,t): return np.maximum(low_prob(q,t),low_circ(q,t))
def up4(q,t): s=(3-q)/12; w=math.sqrt(s); t=np.asarray(t,float); return np.log1p(w*t*t)+(.5-w)*t*t
def up6(q,r,t): s=(3-q)/12; s3=(r-15*q+30)/240; t=np.asarray(t,float); return (.5-s*s/s3)*t*t+s**3/s3**2*np.log1p(s3/s*t*t)
def low6(q,r,t):
    t=np.asarray(t,float); d=q-1
    if d<1e-9: return lcosh(t)
    b=(r-q)/d; c=(r-q*q)/d; e=math.sqrt(max(b*b/4-c,0)); x1,x2=b/2-e,b/2+e; p1=(x2-1)/(x2-x1); return np.log(p1*np.cosh(math.sqrt(max(x1,0))*t)+(1-p1)*np.cosh(math.sqrt(x2)*t))
# ---------------------------------------------------------------- 1. Theorem 3 on random networks
rng=np.random.default_rng(6); nnet=600; worst=[9e9]*5; err=0
for k in range(nnet):
    n=int(rng.integers(2,9)); s=1-2*((np.arange(1<<n)[:,None]>>np.arange(n))&1); J=np.triu(rng.random((n,n))*(rng.random((n,n))<rng.random()),1)*rng.choice([.1,.5,1,2]); E=np.einsum('ki,ij,kj->k',s,J,s); p=np.exp(E-E.max()); p/=p.sum(); S=s.sum(1).astype(float)
    A2=(p*S**2).sum(); A4=(p*S**4).sum(); V=(4*A2+3*A2**2-A4)/6; w=math.sqrt(V/2); q=A4/A2
    # formula (zeros): the numbers w_j from the polynomial in t = tanh h
    if n<=7:
        c=np.zeros(n+1)
        for pi,Si in zip(p,S.astype(int)): c+=pi*np.poly1d(np.polymul(np.poly1d([1,1])**((n+Si)//2),np.poly1d([-1,1])**((n-Si)//2))).coeffs
        z=np.roots(np.trim_zeros(np.where(abs(c)<1e-13*abs(c).max(),0,c),'f')); wj=np.concatenate([1+1/z.imag**2,np.ones(n-len(z))]) if len(z) else np.ones(n)
        if len(z)==0 or abs(z.real).max()<1e-6: err=max(err,abs(wj.sum()/A2-1),abs((wj**2).sum()/V-1))
    for h in (.05,.3,1.,3.):
        f=(p*np.exp(h*S)).sum(); X=math.sinh(h)**2; lo=1+A2**2/A4*(math.cosh(h*math.sqrt(q))-1); vals=[lo/math.cosh(h*math.sqrt(A2)),f/lo,f/math.exp(A2**2/(2*V)*math.log1p(V/A2*X)),(math.log1p(w*X)+(A2/2-w)*X)-math.log(f),h*h*A2/2-math.log(f)]
        vals=[math.log(v) if i<3 else v for i,v in enumerate(vals)]; worst=[min(a,b) for a,b in zip(worst,vals)]
print('1. %d random networks, fields 0.05 to 3: smallest differences of the logarithms (never below zero up to rounding):'%nnet,' '.join('%.1e'%v for v in worst)); assert min(worst)>-1e-9
print('   sums of w_j and w_j^2 against the moments: largest relative error %.1e'%err); R['NNET']=nnet
# ---------------------------------------------------------------- 2. exact tubes
rows=[l.split() for l in open(here+'/tubes.txt')]; tab={}
for r in rows: tab.setdefault((int(r[0]),float(r[1])),[]).append([float(v) for v in r[2:]])
print('2. exact tubes in a field: energy, magnetization, correlation length divided by the law, for x = 0.25 0.5 1 2 4'); TT=[]
for (L,K),a in sorted(tab.items(),key=lambda x:(-x[0][0],-x[0][1])):
    A=L*L; z=[r for r in a if r[0]==0][0]; aL=z[1]-z[2]; b=z[6]; out=[]
    for r in a:
        if r[0]==0: continue
        x=r[0]*A*b/aL; g=math.sqrt(1+4*x*x); out.append((x,(r[1]-z[1])/(aL*(g-1)/2),r[5]/b/(2*x/g),aL*g/(r[1]-r[2])))
    print('   %dx%d K=%.3f a_L=%.5f b=%.4f '%(L,L,K,aL,b),' '.join('x=%.2f: %.4f %.4f %.4f'%o for o in out)); TT.append((L,K,aL,{round(o[0],2):o[1:] for o in out}))
R['TUBES']=TT
# ---------------------------------------------------------------- 3. exact zeros of rings
def tmat(L,K):
    A=L*L; N=1<<A; s=1-2*((np.arange(N)[:,None]>>np.arange(A))&1); S=s.sum(1); idx=np.arange(A).reshape(L,L); H=sum((s[:,idx]*s[:,np.roll(idx,1,ax)]).sum((1,2)) for ax in (0,1)).astype(float)
    return np.exp(.5*K*(H[:,None]+H[None,:])+K*(s@s.T).astype(float)),S.astype(float)
def trpow(X,M):
    r=None; Y=X
    while M:
        if M&1: r=Y if r is None else r@Y
        M>>=1
        if M: Y=Y@Y
    return np.trace(r)
print('3. first three zeros h = i theta of rings with 3x3xM atoms, divided by the law; quotient of the differences of the squares'); ze=0; ra=[]
for K in (.28,.32):
    Tm,S=tmat(3,K); w,v=np.linalg.eigh(Tm); a=math.log(w[-1]/w[-2]); b=abs(v[:,-1]@(S/9*v[:,-2])); X=Tm/w[-1]
    for M in (12,40,120):
        F=lambda th: trpow(np.exp(.5j*th*S)[:,None]*X*np.exp(.5j*th*S)[None,:],M).real
        th=[]; rel=[]
        for j in (1,2,3):
            g=math.sqrt(a*a/4+(math.pi*(j-.5)/M)**2)/(b*9); lo,hi=g*.98,g*1.02; fl,fh=F(lo),F(hi); assert fl*fh<0
            for _ in range(7):                                     # false position with bisection
                c=hi-fh*(hi-lo)/(fh-fl); fc=F(c)
                if (fc>0)==(fl>0): lo,fl=c,fc
                else: hi,fh=c,fc
            z=lo if abs(fl)<abs(fh) else hi; th.append(z); rel.append(z/g)
        q=(th[2]**2-th[0]**2)/(th[1]**2-th[0]**2); ze=max(ze,max(abs(x-1) for x in rel)); ra.append(q); print('   K=%.2f M=%3d mu=%.3f: '%(K,M,M*a/2),' '.join('%.4f'%x for x in rel),'  quotient %.4f'%q)
R['ZEROERR'],R['RATLO'],R['RATHI']=ze,min(ra),max(ra)
# ---------------------------------------------------------------- 4. simulated cubes
NT=24; tg=.25*np.arange(1,NT+1); T=np.arange(1,7.); q0,r0=1.6036,3.1053
def curve(M,t):   # ln f at t from the means of prod cosh(t n / s): interpolation of ln f / t^2 in t^2 through the six nearest points; the value at zero is 1/2
    x=tg*math.sqrt(M[5]); y=np.concatenate([[.5],np.log(M[10:10+NT])/x**2]); x=np.concatenate([[0],x*x]); out=[]
    for v in np.atleast_1d(np.asarray(t,float))**2:
        k=np.sort(np.argsort(abs(x-v))[:6]); out.append(v*sum(y[i]*np.prod([(v-x[j])/(x[i]-x[j]) for j in k if j!=i]) for i in k))
    return np.array(out)
def row(M): m=M[5]; return np.concatenate([[M[6]/m**2,M[7]/m**3],curve(M,T)])
def analyse(A,fix=None):
    w=A[:,4]/A[:,4].sum(); full=row((A*w[:,None]).sum(0)); n=len(A); d=[]
    for i in range(n): v=np.delete(w,i); d.append(row((np.delete(A,i,0)*(v/v.sum())[:,None]).sum(0))-full)
    d=np.array(d); g=((1/w-1)/n)[:,None]; er=np.sqrt((g*d*d).sum(0))
    if fix is None: return full,er
    sl=(g*d[:,:1]*d).sum(0)/(g[:,0]*d[:,0]**2).sum(); e=d-d[:,:1]*sl; return full,er,full+sl*(fix-full[0]),np.sqrt((g*e*e).sum(0))
print('4. critical cubes, coupling 0.221654626: q, r, and ln f(t) for t = 1..6, moved along the fluctuations to q = 1.6036'); C={}
for L in (8,12,16,24,32):
    A=np.vstack([np.loadtxt(here+'/%s_%02d.txt'%(c,L),ndmin=2) for c in 'cd' if os.path.exists(here+'/%s_%02d.txt'%(c,L))]); f,e,F,E=analyse(A,q0); C[L]=(f,e,F,E,A[:,4].sum())
    print('   L=%2d sweeps %d: q=%.4f(%.4f) r=%.4f(%.4f); at q=1.6036: r=%.4f(%.4f) ln f ='%(L,A[:,4].sum(),f[0],e[0],f[1],e[1],F[1],E[1]),' '.join('%.4f(%.4f)'%(a,b) for a,b in zip(F[2:],E[2:])))
rowsT=[('proven lower limit, $q$ only',low4(q0,T)),('proven lower limit, $q$ and $r$',np.maximum(low6(q0,r0,T),low4(q0,T))),('simulation, $32^3$ atoms',C[32][2][2:]),('proven upper limit, $q$ and $r$',up6(q0,r0,T)),('proven upper limit, $q$ only',up4(q0,T)),('cold family with the same $q$',family(mu_of(q0),T))]
for n,v in rowsT: print('   %-34s'%n,' '.join('%.4f'%x for x in v))
assert np.all(rowsT[1][1]<rowsT[2][1]+3*C[32][3][2:]) and np.all(rowsT[2][1]-3*C[32][3][2:]<rowsT[3][1])      # inside the window
R['CRIT']=[(n,[float(x) for x in v]) for n,v in rowsT]; R['SIMERR']=[float(x) for x in C[32][3][2:]]; R['CUBES']={L:[float(C[L][0][0]),float(C[L][1][0]),float(C[L][2][1]),float(C[L][3][1]),float(C[L][2][4]),float(C[L][3][4])] for L in C}
muc=mu_of(q0); sc=(3-q0)/12; rf=240*s3mu(muc)+15*q0-30; print('   member of the cold family with q = 1.6036: mu = %.4f, r = %.4f (critical cube: 3.1053(5))'%(muc,rf)); R['MUC'],R['RFAM']=muc,rf
print('   half width of the window with q and r, relative to ln f:',' '.join('%.2f%%'%(50*(b-a)/((a+b)/2)) for a,b in zip(rowsT[1][1],rowsT[3][1]))); R['HALF']=[float((b-a)/(a+b)) for a,b in zip(rowsT[1][1],rowsT[3][1])]
print('5. cubes with 12^3 atoms at 19 couplings: K, q, ln f(3), limits from q'); A=np.loadtxt(here+'/t_12.txt'); ok=True; pts=[]
for K in np.unique(A[:,2]):
    f,e=analyse(A[A[:,2]==K]); lo,hi=float(low4(f[0],3)),float(up4(f[0],3)); good=lo<f[4]+2*e[4] and f[4]-2*e[4]<hi; ok&=good; pts.append((float(K),float(f[0]),float(f[4]))); print('   %.4f  %.4f(%.4f)  %.4f(%.4f)  %.4f  %.4f  family %.4f  %s'%(K,f[0],e[0],f[4],e[4],lo,hi,float(family(mu_of(f[0]),3)),'inside' if good else 'OUTSIDE'))
assert ok
x=np.linspace(-6,6,200001); p=np.exp(-x**4); p/=p.sum(); m2,m4,m6=[(p*x**k).sum() for k in (2,4,6)]; q,r=m4/m2**2,m6/m2**3; f=np.array([math.log((p*np.exp(t*x/math.sqrt(m2))).sum()) for t in T])
print('6. mean-field magnet at its critical point: q=%.4f r=%.4f ln f ='%(q,r),' '.join('%.4f'%v for v in f)); assert np.all(np.maximum(low6(q,r,T),low4(q,T))<f+1e-9) and np.all(f<up6(q,r,T)+1e-9)
if len(sys.argv)>1: json.dump(R,open(sys.argv[1],'w'),indent=1)
