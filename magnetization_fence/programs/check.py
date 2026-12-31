"""Checks for the paper "A closed fence for the magnetization of the Ising magnet in space". Needs numpy only and the files in data/.
Every test prints the smallest difference of the two sides; a negative one beyond rounding would be a counterexample.   python3 check.py > check_out.txt"""
import numpy as np, itertools, json, os, sys, glob
HERE=os.path.dirname(os.path.abspath(__file__)); D=os.path.join(HERE,'data'); sys.path.insert(0,HERE)
rng=np.random.default_rng(20261228)
def head(s): print('\n== '+s,flush=True)
def spins(n): return 1-2.0*((np.arange(2**n)[:,None]>>np.arange(n))&1)

head('1. finite form of the differential inequality (Proposition 2): <s0>\' >= sum_S p(S) sum_{x in S, y not in S} K_xy\' <s0 sx>_S / <s_y>')
def Zf(n,B,H,V):  # partition function of the sites V, fields H
    V=list(V); ix={v:i for i,v in enumerate(V)}
    if not V: return 1.0,None,None
    sp=spins(len(V)); e=sum((k*sp[:,ix[a]]*sp[:,ix[b]] for a,b,k in B if a in ix and b in ix),np.zeros(2**len(V)))
    e=e+sp@np.array([H[v] for v in V]); w=np.exp(e); return w.sum(),w,sp
worst=1e9
for tr in range(60):
    n=int(rng.integers(3,7)); B=[(a,b,float(rng.uniform(0,1.2))) for a in range(n) for b in range(a+1,n) if rng.random()<.7]; H=rng.uniform(.02,1,n)*rng.choice([.2,1.])
    Z,w,sp=Zf(n,B,H,range(n)); m=(w@sp)/Z; e=sum((sp[:,a]*sp[:,b] for a,b,_ in B),np.zeros(2**n)); lhs=(w*sp[:,0]*e).sum()/Z-m[0]*(w*e).sum()/Z
    Z0={S:Zf(n,B,np.zeros(n),[v for v in range(n) if S>>v&1]) for S in range(2**n)}; ZH={S:Zf(n,B,H,[v for v in range(n) if S>>v&1])[0] for S in range(2**n)}
    V={}   # V[R]: two sourceless currents on R, every site of R connected with the ghost
    for R in sorted(range(2**n),key=lambda r:bin(r).count('1')):
        s=ZH[R]**2; T=R
        while T: s-=Z0[T][0]**2*V[R&~T]; T=(T-1)&R
        V[R]=s
    full=2**n-1; rhs=0; tot=0
    for S in range(1,2**n,2):
        p=Z0[S][0]**2*V[full&~S]/Z**2; tot+=p; Vs=[v for v in range(n) if S>>v&1]; zz,ww,ss=Z0[S]
        for a,b,_ in B:
            for x,y in ((a,b),(b,a)):
                if (S>>x&1) and not (S>>y&1): rhs+=p*(ww*ss[:,Vs.index(0)]*ss[:,Vs.index(x)]).sum()/zz/m[y]
    assert abs(tot-(1-m[0]**2))<1e-8; worst=min(worst,lhs-rhs)
print('60 random networks, 3 to 6 sites: sum of p(S) = 1-<s0>^2 holds; smallest (left - right) = %.3e'%worst)

head('2. exits psi_S at K_c = 0.221654626 for all connected sets with up to 6 sites')
import psi
t=np.tanh(0.221654626); level={psi.canon([(0,0,0)])}; tot=0
for n in range(1,7):
    v=sorted(psi.psi(S,t) for S in level); tot+=len(v); print(' %d sites: %4d sets, psi from %.5f to %.5f'%(n,len(v),v[0],v[-1]))
    if n<6: level={psi.canon(list(S)+[psi.add(x,d)]) for S in level for x in S for d in psi.D if psi.add(x,d) not in S}
g=0.3302022; print(' bound of Lemma 4 with the measured K_c and energy g=0.3302: a = %.4f'%((1-t*g)/(t*(1-t))))

head('3. the constant a')
C0=0.25273100985866; al=2*C0-1/6
def amin(t): gb=((t+1/t)*al-1)/(1+2*al); return (1-t*gb)/(t*(1-t))
ts=np.tanh(np.linspace(.21717,.2293910295,4001)); A=amin(ts)
print(' over 0.21717<K_c<0.2293911: a >= %.5f (at the upper end), values %.5f .. %.5f, decreasing: %s'%(A.min(),A[0],A[-1],bool((np.diff(A)<0).all())))
print(' at the measured K_c: %.4f without the measured energy'%amin(t))
t2=np.sqrt(2)-1; a2=(1-t2/np.sqrt(2))/(t2*(1-t2)); Kc2=np.arctanh(t2)
K=np.linspace(Kc2+1e-6,3,20000); M2=np.maximum(0,1-np.sinh(2*K)**-4.)**.25
print(' square lattice: a = %.5f; smallest exact M^2 - (1-exp(-2a(K-K_c))) for K<=3: %.2e'%(a2,(M2-1+np.exp(-2*a2*(K-Kc2))).min()))
print('  the slope -d ln(1-M^2)/dK on the square lattice is at least %.4f (4d = 8)'%np.min(-np.gradient(np.log(1-M2[1:]),K[1:])))

head('4. finite-data fence (Theorem 5) on the periodic square 4 x 4 (d=2), exact')
n=16; s=np.arange(2**n); sp=spins(n).astype(np.int8); idx=lambda x,y:(x%4)+4*(y%4); bd=[(idx(x,y),idx(x+1,y)) for x in range(4) for y in range(4)]+[(idx(x,y),idx(x,y+1)) for x in range(4) for y in range(4)]
e=sum(sp[:,a].astype(int)*sp[:,b] for a,b in bd); worst=1e9
P=[(2*np.pi*i/4,2*np.pi*j/4) for i in range(4) for j in range(4)]
for K in (.1,.3,.44,.6,1.):
    w=np.exp(K*(e-32.)); Z=w.sum(); G=np.array([(w*sp[:,0]*sp[:,j]).sum()/Z for j in range(16)]); q=G.mean(); T=np.tanh(K); Ak=T+1/T-2*G[1]
    for tr in range(4000):
        W=rng.random(16)*(rng.random(16)<.4); W[0]=0; W=(W+W[[idx(-x,-y) for y in range(4) for x in range(4)]])/2; W[0]=1-W.sum()
        I=0
        for p in P[1:]:
            h=sum(W[idx(x,y)]*np.cos(p[0]*x+p[1]*y) for x in range(4) for y in range(4)); I+=max(h,0)/(4-2*np.cos(p[0])-2*np.cos(p[1]))/16
        worst=min(worst,q-(W@G-Ak*I))
print(' 5 temperatures x 4000 random weights: smallest <m^2> - bound = %.4e'%worst)

head('5. tile bound for the magnetization (Theorem 6) on the periodic square 4 x 4 with tiles 2 x 2, exact')
worst=1e9
for K in (.1,.2,.3,.44,.7):
    for H in (.001,.05,.4):
        w=np.exp(K*(e-32.)+H*(sp.sum(1,dtype=int)-16.)); M=(w*sp[:,0]).sum()/w.sum(); m=1.0; ss=spins(4); eb=ss[:,0]*ss[:,1]+ss[:,2]*ss[:,3]+ss[:,0]*ss[:,2]+ss[:,1]*ss[:,3]
        for k in range(200): ww=np.exp(K*eb+(H+2*K*m)*ss.sum(1)); m=(ww*ss[:,0]).sum()/ww.sum(); worst=min(worst,m-M)
print(' smallest (tile value - exact magnetization) over all steps = %.3e'%worst)

head('6. double covers: <s_a s_b>_G <= sum over the two lifts of b (Lemma 9), exact random networks')
def corr(n,B):
    sp=spins(n); e=sum((k*sp[:,a]*sp[:,b] for a,b,k in B),np.zeros(2**n)); w=np.exp(e-e.max()); return (sp*w[:,None]).T@sp/w.sum()
lo=hi=9
for tr in range(1500):
    n=int(rng.integers(2,6)); B=[];Bc=[]
    for a in range(n):
        for b in range(a,n):
            if rng.random()<.8:
                k=float(rng.choice([.1,.5,1.,3.]))*rng.random(); B.append((a,b,k)); Bc+=[(a,b,k),(a+n,b+n,k)] if rng.random()<.5 else [(a,b+n,k),(a+n,b,k)]
    G=corr(n,B);Hh=corr(2*n,Bc); lo=min(lo,(Hh[:n,:n]+Hh[:n,n:]-G).min()); hi=min(hi,(G-abs(Hh[:n,:n]-Hh[:n,n:])).min())
print(' 1500 networks: smallest (sum over lifts - base) = %.1e, smallest (base - |difference of the lifts|) = %.1e'%(lo,hi))

head('7. decay limits on the square lattice against the exact rate ln coth K - 2K')
def T2(f,L,v,per):
    for i in range(L): g=f.reshape(-1,2,1<<i); f=np.stack((g[:,0]+v*g[:,1],v*g[:,0]+g[:,1]),1).reshape(-1)
    return f
def mper(K,L):
    s=np.arange(1<<L); u=sum(((s>>i)^(s>>((i+1)%L)))&1 for i in range(L)); v=np.exp(-2*K); h=v**(u/2.)
    M=np.array([h*T2(h*np.eye(1<<L)[i],L,v,1) for i in range(1<<L)]); l=np.sort(np.linalg.eigvalsh(M))[::-1]; return np.log(l[0]/l[1])
def kap2(K,L):
    S=corr(L*L,[(x+L*y,x+1+L*y,K) for x in range(L-1) for y in range(L)]+[(x+L*y,x+L*y+L,K) for x in range(L) for y in range(L-1)]); t=np.tanh(K); B=[]
    for y in range(L):
        for x in range(L):
            for ax in (0,1):
                for d in (1,-1):
                    q=[x,y]; q[ax]+=d
                    if not 0<=q[ax]<L: r=[q[0]%L,q[1]%L]; B.append(((x,y),ax,d,tuple(r)))
    ix=lambda p:p[0]+L*p[1]; M=np.array([[t*S[ix(b[3]),ix(c[0])]*(not(c[0]==b[3] and c[1]==b[1] and c[2]==-b[2])) for c in B] for b in B]); di=np.array([[c[0][0]-b[3][0]+(c[2] if c[1]==0 else 0) for c in B] for b in B])
    rho=lambda k:max(abs(np.linalg.eigvals(M*np.exp(k*di))))
    if rho(0)>=1: return float('nan')
    lo,hi=0,5
    for _ in range(40):
        m=(lo+hi)/2
        if rho(m)<1: lo=m
        else: hi=m
    return lo
for K in (.1,.2,.3,.35): print('  K=%.2f  tiles 1,2,3: %s   exact %.5f   periodic bars 3,5,7: %s'%(K,' '.join('%.5f'%kap2(K,L) for L in (1,2,3)),np.log(1/np.tanh(K))-2*K,' '.join('%.5f'%mper(K,L) for L in (3,5,7))))

head('7b. closed formulas of Theorem 8(c) in space')
import hot
def m2f(K):
    Ks=-.5*np.log(np.tanh(K)); q=lambda f:np.arccosh(np.cosh(2*Ks)*np.cosh(4*K)-np.sinh(2*Ks)*np.sinh(4*K)*np.cos(f)); return q(np.pi/4)+q(3*np.pi/4)-q(np.pi/2)-.5*q(np.pi)+.5*(2*Ks-4*K)
def m2m(K):  # 16 x 16 matrix, ring of four atoms with couplings 2K; even and odd part
    sp=spins(4); H=np.exp(K*(sp[:,0]*sp[:,1]+sp[:,1]*sp[:,3]+sp[:,3]*sp[:,2]+sp[:,2]*sp[:,0])); T=np.exp(K*(sp@sp.T)); M=H[:,None]*T*H[None,:]; l,V=np.linalg.eigh(M); mg=sp.sum(1); c=(V[:,-1]*mg)@V; j=[i for i in range(16) if abs(c[i])>1e-9]; return np.log(l[-1]/l[max(j)])
k1=lambda K:np.arccosh((1-4*np.tanh(K)+5*np.tanh(K)**2)/(2*np.tanh(K)))
for K in (.05,.1,.15,.18,.2): print('  K=%.2f  k_1 %.6f  m_2 formula %.8f  matrix %.8f'%(K,k1(K),m2f(K),m2m(K)))
print('  a at K_c <= 0.230706 (sum rules only): %.4f'%amin(np.tanh(.25*np.log(1+6*C0))))
# walks without turning back: sum over the plane against the closed formula
t=.1; N=41; f=np.zeros((6,N,N,N)); c=N//2; tot=np.zeros(N); tot[c]=1
sh=[(ax,d) for ax in range(3) for d in (1,-1)]
for i,(ax,d) in enumerate(sh): p=[c,c,c]; p[ax]+=d; f[(i,)+tuple(p)]=t
for n in range(18):
    tot+=f.sum((0,2,3)); s_=f.sum(0); f=np.stack([t*np.roll(s_-f[i^1],d,ax) for i,(ax,d) in enumerate(sh)])
kk=np.arccosh((1-4*t+5*t*t)/(2*t)); print('  t=0.1, planes n=0..4: walks',' '.join('%.7f'%x for x in tot[c:c+5]),' formula',' '.join('%.7f'%((1-t*t)/(2*t*np.sinh(kk))*np.exp(-kk*n)) for n in range(5)))

head('8. the table for the magnetization')
import lower
def TB(K): x=1-0.221654626/K; return x**0.32694109*(1.6919045-0.34357731*x**0.50842026-0.42572366*x)
a=float(A.min()); Kq=0.2293910295; up={}
for l in open(D+'/tile4.txt'):
    r=l.split()
    if r[2:5]==['1','1','1']: up['%.3f'%float(r[0])]=float(r[5])
for f in glob.glob(D+'/tile5_*.txt'):
    for l in open(f):
        if l.startswith('site 2 2 2'): k='%.3f'%float(f.split('_')[-1][:-4]); up[k]=min(up[k],float(l.split()[4]))
best=[]   # (K, lower bound of M^2)
wts={}
for f in glob.glob(D+'/weights_*.json'): wts.update(json.load(open(f)))
rows=['0.220','0.222','0.225','0.230','0.240','0.250','0.260','0.280','0.300','0.320','0.350','0.400','0.450','0.500']
a0=float(amin(np.tanh(.25*np.log(1+6*C0)))); k0=.25*np.log(1+6*C0)
print('   K     formula with Qiu   finite data   lower fence   Duminil-Copin+Tassion   plane   upper fence   measured   formula alone')
prev=(Kq,0.0)
for k in rows:
    K=float(k); f1=max(0,1-np.exp(-2*a*(K-Kq))) if K>Kq else 0; f2=0
    if '%.2f'%K in wts and K>=.28:
        W={tuple(map(int,x.split())):c for x,c in wts['%.2f'%K]['w'].items()}; f2=lower.value('%.2f'%K,W,lower.load('%.2f'%K))[0]-2e-6
    f3=1-(1-prev[1])*np.exp(-2*a*(K-prev[0])) if K>Kq else 0; b=max(f1,f2,f3)
    if K>Kq: prev=(K,b)
    s=np.sinh(2*K); pl=(1-s**-4)**.125 if s>1 else 0; dct=max(0,1-(Kq/K)**2)**.5
    print('  %s   %.4f          %s        %.4f       %.4f       %.4f   %.4f     %s'%(k,np.floor(1e4*f1**.5)/1e4,'%.4f'%(np.floor(1e4*f2**.5)/1e4) if f2 else '  -   ',np.floor(1e4*b**.5)/1e4,dct,pl,np.ceil(1e4*up[k])/1e4,('%.4f'%TB(K) if .2217<K<=.30 else '-')+'     %.4f'%(np.floor(1e4*max(0,1-np.exp(-2*a0*(K-k0)))**.5)/1e4)))

head('9. the table for the decay rate on the hot side')
for l in open(D+'/tiles_hot.txt'): print('  tile ',l.strip())
for l in open(D+'/per.txt'): r=l.split(); print('  bar   K %s L %s  m_L %s'%(r[1],r[3],r[5]))
