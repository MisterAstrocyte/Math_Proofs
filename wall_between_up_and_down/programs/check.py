# Checks and numbers for the paper "The wall in an Ising magnet with strong vertical bonds becomes as wide as one likes" (V. Dang, 28 December 2026).
# python3 check.py   needs numpy, runs a few seconds, writes limits.txt (the numbers of the figure). Exact enumeration of small magnets, double precision.
import numpy as np, itertools, math, time
from numpy.polynomial.legendre import leggauss
rng=np.random.default_rng(28122026); T0=time.time()
def P(*a): print(*a,flush=True)
binom=math.comb
# ---------- magnet of n columns, heights 1-H..H, minus below, plus above ----------
def column_states(H):
    N=2*H; return np.array([[1. if (s>>i)&1 else -1. for i in range(N)] for s in range(1<<N)])
def pad(st,R): return np.hstack([-np.ones((len(st),R)),st,np.ones((len(st),R))])
def pair_energy(st,J):   # sum over z,z' of J(|z-z'|) sigma(z) sigma'(z'), fixed outside spins included
    R=len(J)-1; a=pad(st,R+1); M=a.shape[1]; E=np.zeros((len(st),)*2)
    for k in range(-R,R+1):
        i0=max(0,-k); i1=min(M,M-k); E+=J[abs(k)]*(a[:,i0:i1]@a[:,i0+k:i1+k].T)
    return E
def vertical(st):
    a=pad(st,1); return (a[:,1:]*a[:,:-1]).sum(1)
def joint(n,lat,Es,w1):   # full table of weights over n columns
    let='abcdefgh'; ops=[];sub=[]
    for x in range(n): ops.append(w1*np.exp(lat[x])); sub.append(let[x])
    for (x,y),E in Es.items(): ops.append(np.exp(E)); sub.append(let[x]+let[y])
    return np.einsum(','.join(sub)+'->'+let[:n],*ops,optimize='greedy')
P('1. Wall against the height model: exact enumeration')
worst=1e9; wT=1e9; wG=1e9; cnt=0
for t in range(150):
    H,n=[(1,2),(1,3),(1,4),(2,2),(2,3),(3,2)][rng.integers(6)]; N=2*H
    st=column_states(H); Kz=rng.choice([.3,.6,1.,1.5,2.2]); q=math.exp(-4*Kz)
    R=int(rng.integers(0,3)); J=rng.exponential(rng.choice([.1,.4,1.]),R+1)*(rng.random(R+1)<.8)   # any couplings J(k)>=0
    walls=(2*H+1-vertical(st))/2; k=(walls-1)/2; h=H-(st>0).sum(1).astype(int)
    pe=pair_energy(st,J); pe=pe-pe.max(); Es={}
    for x in range(n):
        for y in range(x):
            if rng.random()<.8 or n==2: Es[(y,x)]=rng.uniform(.2,1)*pe
    if not Es: continue
    outer=np.array([[-1.]*H+[1.]*H]); a=pair_energy(np.vstack([outer,st]),J)[0,1:]; a=a-a.max()
    lat=[a*rng.uniform(0,1)*(rng.random()<.5) for _ in range(n)]
    W=joint(n,lat,Es,q**k); sel=np.ix_(*[np.where(k==0)[0]]*n); Z=W.sum(); Z0=W[sel].sum()
    d=n*H*H*q; worst=min(worst,Z0/Z-math.exp(-d))
    G=np.zeros((N+1,)*n); np.add.at(G,tuple(np.meshgrid(*[h+H]*n,indexing='ij')),W)
    G0=np.zeros_like(G); np.add.at(G0,tuple(np.meshgrid(*[h[k==0]+H]*n,indexing='ij')),W[sel])
    tv=.5*np.abs(G/Z-G0/Z0).sum(); wT=min(wT,1-math.exp(-d)-tv)
    c=np.array([sum(binom(N-m,j)*binom(m,j)*q**j for j in range(H+1)) for m in range(N,-1,-1)])  # index h+H, m=H-h plus spins
    bound=np.ones(())
    for _ in range(n): bound=np.multiply.outer(bound,c)
    r=G/G0; wG=min(wG,(bound/r-1).min(),(r-1).min()); cnt+=1
P('   magnets',cnt,' min[P(no bubbles)-exp(-delta)] = %.2e'%worst,' min[1-exp(-delta)-TV] = %.2e'%wT,' min slack of 1<=G<=prod sum C C q^k = %.2e'%wG)
slack=1e9
for t in range(40):      # sorting: for every single distance k the sorted pair has the largest energy among all pairs with the same column moments
    J=np.zeros(4); J[rng.integers(0,4)]=1.; H=3; st=column_states(H); k=((7-vertical(st))/2-1)/2; h=H-(st>0).sum(1).astype(int); E=pair_energy(st,J)
    i0={int(h[i]):i for i in range(len(st)) if k[i]==0}; ii=np.array([i0[int(a)] for a in h]); slack=min(slack,(E[np.ix_(ii,ii)]-E).min())
P('   sorting never lowers the energy sum, one distance k at a time: min gain %.1e'%slack)
P('2. Dictionary: step energy U(n)=2 sum_k J(k)(|n-k|-|k|), second difference 4J(n)')
J=np.array([1.,.7,.7,.2,.05]); U=lambda n:2*sum(J[abs(k)]*(abs(n-k)-abs(k)) for k in range(-4,5))
P('   max error',max(abs(U(n+1)-2*U(n)+U(n-1)-4*(J[abs(n)] if abs(n)<5 else 0)) for n in range(-9,10)),' constant J up to R=6: U(n)/(2J) =',[int(sum(abs(n-k)-abs(k) for k in range(-6,7))) for n in range(0,7)])
P('3. Mean spins fall when the box grows (heights, and more columns)')
mn=1e9
for t in range(120):
    n=int(rng.integers(2,4)); H0=int(rng.integers(1,3)); Kz=rng.exponential(.7); Kc=np.triu(rng.exponential(.5,(n,n)),1); b=rng.exponential(.4,n)
    def means(H,fix=None):
        st=column_states(H); Es={(x,y):Kc[x,y]*(st@st.T-2*H) for x in range(n) for y in range(x+1,n)}; ref=np.array([-1.]*H+[1.]*H)
        lat=[b[x]*(st@ref-2*H) for x in range(n)]
        if fix is not None: lat[fix]=np.where((st==ref).all(1),0,-np.inf)
        W=joint(n,lat,Es,np.exp(Kz*(vertical(st)-2*H-1))); W/=W.sum(); return [W.sum(tuple(i for i in range(n) if i!=x))@st[:,H:] for x in range(n)]
    A=means(H0); B=means(H0+1); C=means(H0,fix=n-1)
    for x in range(n): mn=min(mn,(A[x]-B[x][:H0]).min(),(C[x]-A[x]).min())
P('   smallest drop %.2e'%mn)
P('4. Height at one atom: log-concave law and p0 <= (1+2 Var)^(-1/2)')
w1=1e9;w2=1e9
for t in range(60):
    n=int(rng.integers(2,5)); M=7; hs=np.arange(-M,M+1); beta=rng.choice([.3,.7,1.4]); Kc=np.triu(rng.random((n,n))<.7,1)*beta; b=(rng.random(n)<.5)*beta; b[0]=beta
    Es={(x,y):-Kc[x,y]*np.abs(hs[:,None]-hs[None]) for x in range(n) for y in range(x+1,n)}
    W=joint(n,[-b[x]*abs(hs) for x in range(n)],Es,np.ones(2*M+1)); p=W.sum(tuple(range(n-1))); p/=p.sum()
    w1=min(w1,(p[1:-1]**2/(p[2:]*p[:-2])).min()-1); w2=min(w2,(1+2*(p@hs**2))**-.5-p[M])
P('   min p_k^2/(p_k-1 p_k+1)-1 = %.2e   min slack = %.2e'%(w1,w2))
P('5. An Ising column = one uniform step times an independent bubble chain')
x_,w_=leggauss(60); th=(x_+1)/2; wt=w_/2; e=0; mz=1
for n in (2,3,5,8,10):
    for q in (.02,.3,.8):
        r=(1-q)/(1+q); S=1<<n; pc=np.array([bin(s).count('1') for s in range(S)]); odd=np.where(pc%2==1,q**pc,0.); odd/=odd.sum(); z=np.zeros(S)
        for tt,ww in zip(th,wt):
            a=r**(1-tt); bb=r**tt; rho=min(a/bb,bb/a); z+=ww*max(a,bb)**n*((1+rho)/2)**(n-pc)*((1-rho)/2)**pc*(1+(-1.)**pc)
        z/=z.sum(); conv=sum(z[np.arange(S)^(1<<p)] for p in range(n))/n; e=max(e,abs(conv-odd).max()); mz=min(mz,z.min())
P('   largest error %.1e, smallest probability of the bubble chain %.1e'%(e,mz))
P('6. Mean spins of the upper layers when Kz grows, random bonds: these tests find no violation, but there are some, see counterexample.py; the conjecture is only about equal bonds')
def conj(cases,trials,seed):
    r=np.random.default_rng(seed); low=1; c=0
    for t in range(trials):
        H,n=cases[r.integers(len(cases))]; N=2*H; S=1<<(n*N); s=np.arange(S); sp=np.array([1.-2*((s>>i)&1) for i in range(n*N)]).reshape(n,N,S)
        sc=r.choice([.1,.3,1.,2.5]); b=r.exponential(.3,n)*(r.random(n)<.6)*r.choice([.1,1.]); ref=np.array([-1.]*H+[1.]*H); E=sum(b[x]*(ref@sp[x]) for x in range(n))
        for x in range(n):
            for y in range(x):
                if r.random()<.8: E=E+r.exponential(sc)*(sp[x]*sp[y]).sum(0)
        base=np.exp(E-E.max()); ds=[(sp[x][1:]<sp[x][:-1]).sum(0) for x in range(n)]; rel=r.random(n)**2+.02; up=sp[:,H:,:].reshape(n*H,S); prev=None
        for eps in [1,.8,.5,.3,.15,.05,.01,.001,0]:
            w=base.copy()
            for x in range(n): w=w*np.power(float(eps),ds[x]*(rel[x] if eps>0 else 1))
            w/=w.sum(); m=up@w
            if prev is not None: low=min(low,(m-prev).min())
            prev=m
        c+=1
    return c,low
P('   networks, smallest increase:',conj([(1,2),(1,3),(1,4),(1,5),(2,2),(2,3),(3,2),(4,1),(5,1)],700,5))
P('6b. Covariance of a spin above the wall with the terms f_j, strengths kappa_j of the f_j chosen freely')
def finer(order,trials,seed):
    r=np.random.default_rng(seed); low=1
    for t in range(trials):
        H,n=[(1,2),(1,3),(2,1),(2,2),(3,1),(3,2),(4,1)][r.integers(7)]; N=2*H; S=1<<(n*N); s=np.arange(S); sp=np.array([1.-2*((s>>i)&1) for i in range(n*N)]).reshape(n,N,S)
        sc=r.choice([.2,.6,1.5]); ks=np.sort(r.exponential(sc,(n,H))*(r.random((n,H))<.7),1); ks=ks if order=='rising' else ks[:,::-1]; b=r.exponential(.3,n)*(r.random(n)<.6); ref=np.array([-1.]*H+[1.]*H); E=np.zeros(S); F=[]
        for x in range(n):
            E+=b[x]*(ref@sp[x]); u=[sp[x][H-1+z] for z in range(1,H+1)]+[np.ones(S)]; d=[sp[x][H-z] for z in range(1,H+1)]+[-np.ones(S)]   # u[j-1]=s(j), d[j-1]=s(1-j)
            for j in range(H): f=.5*(u[j+1]*u[j]+u[j]*d[j]+d[j]*d[j+1]-u[j+1]*d[j+1]); F.append(f); E+=ks[x,j]*f
            for y in range(x):
                if r.random()<.8: E+=r.exponential(sc)*(sp[x]*sp[y]).sum(0)
        w=np.exp(E-E.max()); w/=w.sum(); up=sp[:,H:,:].reshape(n*H,S); m=up@w; F=np.array(F); low=min(low,((up*w)@F.T-np.outer(m,F@w)).min())
    return low
P('   strengths rising outwards: smallest covariance %.1e   (600 magnets)'%finer('rising',600,7)); P('   strengths falling outwards: smallest covariance %.1e   - a counterexample, so the order matters'%finer('falling',600,8))
P('7. The price of a wall: d/dK ln(Z++/Z+-) >= 2A min(m+)^2, and products of seams')
g1=1e9; g2=1e9; g3=0; c7=0
for t in range(60):
    H=1 if t%2 else 2; nx=int(rng.integers(1,4 if H==1 else 3)); ny=2 if H==1 else int(rng.integers(1,3)); n=nx*ny; K=rng.uniform(.05,1.); N=2*H
    if n*N>12: continue
    S=1<<(n*N); s=np.arange(S); sp=np.array([1.-2*((s>>i)&1) for i in range(n*N)]).reshape(nx,ny,N,S)
    full=np.ones((nx+2,ny+2,N+2,S)); full[1:-1,1:-1,1:-1]=sp
    ins=np.zeros((nx+2,ny+2,N+2),bool); ins[1:-1,1:-1,1:-1]=1
    mask=[ins[1:]|ins[:-1],ins[:,1:]|ins[:,:-1],ins[:,:,1:]|ins[:,:,:-1]]
    def stat(sign):
        f=full.copy(); low_=f[:,:,:H+1]; low_[~ins[:,:,:H+1]]*=sign
        return sum(b[m].sum(0) for b,m in zip([f[1:]*f[:-1],f[:,1:]*f[:,:-1],f[:,:,1:]*f[:,:,:-1]],mask))
    Ep=stat(1.); Em=stat(-1.); wp=np.exp(K*(Ep-Ep.max())); wm=np.exp(K*(Em-Ep.max())); Zp,Zm=wp.sum(),wm.sum()
    d=(wp@Ep)/Zp-(wm@Em)/Zm; mp=(sp@wp)/Zp; g1=min(g1,d-2*n*mp.min()**2)
    X=np.exp(-2*K*sp[:,:,H-1]*sp[:,:,H]).reshape(n,S); single=np.array([(wp@X[i])/Zp for i in range(n)]); allx=(wp@X.prod(0))/Zp
    g2=min(g2,allx/single.prod()-1); g3=max(g3,abs(allx*Zp/Zm-1)); c7+=1
P('   boxes',c7,' min slack of the derivative %.2e, min of product/(product of means)-1 %.2e, seam against turned half: relative error %.1e'%(g1,g2,g3))
def seam(K,L1,L2,T,H):   # mean of exp(-2K s s') over the seam bonds T between the layers 0 and 1, box L1 x L2 x 2H with + outside, brute force
    N=2*H; n=L1*L2*N; S=1<<n; s=np.arange(S); f=np.ones((L1+2,L2+2,N+2,S)); f[1:-1,1:-1,1:-1]=np.array([1.-2*((s>>i)&1) for i in range(n)]).reshape(L1,L2,N,S); E=np.zeros(S)
    E+=(f[1:,1:-1,1:-1]*f[:-1,1:-1,1:-1]).sum((0,1,2))+(f[1:-1,1:,1:-1]*f[1:-1,:-1,1:-1]).sum((0,1,2))+(f[1:-1,1:-1,1:]*f[1:-1,1:-1,:-1]).sum((0,1,2)); w=np.exp(K*(E-E.max()))
    return (w*np.exp(-2*K*sum(f[1+i,1+j,H]*f[1+i,1+j,H+1] for i,j in T))).sum()/w.sum()
P('   the mean over a fixed seam grows with the box:',all(seam(K,1,1,[(0,0)],1)<=seam(K,2,1,[(0,0)],1)<=seam(K,3,1,[(0,0)],1)<=seam(K,3,2,[(0,0)],1) and seam(K,2,1,[(0,0),(1,0)],1)<=seam(K,2,1,[(0,0),(1,0)],2)<=seam(K,2,1,[(0,0),(1,0)],3) for K in (.1,.3,.6)))
P('8. The limits with the constant a of the companion paper: 1-M^2 <= exp(-2a(K-Kc)). Plane, a = 2.91421, against Yang and Onsager')
low=lambda K,Kc,a:2*(K-Kc)-(1-math.exp(-2*a*(K-Kc)))/a if K>Kc else 0.
Kc2=.5*math.log(1+math.sqrt(2)); a2=(1-math.tanh(Kc2)/math.sqrt(2))/(math.tanh(Kc2)*(1-math.tanh(Kc2))); Ks=np.linspace(Kc2+1e-9,4,4000); m2=(1-np.sinh(2*Ks)**-4.)**.25
P('   a = %.5f, min(M^2 - limit) %.2e, min(exact surface tension 2K+ln tanh K - lower limit) %.2e'%(a2,(m2-1+np.exp(-2*a2*(Ks-Kc2))).min(),min(2*K+math.log(math.tanh(K))-low(K,Kc2,a2) for K in Ks)))
K0=0.2293911; a3=5.2809; planes=lambda K:max(0.,2*K+math.log(math.tanh(K))) if K>Kc2 else 0.
C0=0.2527310098; al=2*C0-1/6; av=lambda Kc:(lambda t:(1-t*((t+1/t)*al-1)/(1+2*al))/(t*(1-t)))(math.tanh(Kc))
P('   space: a(Kc) for Kc = 0.21717 and 0.2293911: %.5f %.5f, falling in between: %s'%(av(.21717),av(K0),all(av(x)>av(x+1e-4) for x in np.arange(.21717,.2292,1e-4))))
P('   the lower limit falls when Kc grows (a fixed):',all(low(K,x,a3)>low(K,x+1e-4,a3) for K in (.24,.3,.5,1.) for x in np.arange(.2172,.2292,1e-4)))
lo_,hi_=.45,.8
for _ in range(60):
    mid=(lo_+hi_)/2
    if planes(mid)<low(mid,K0,a3): lo_=mid
    else: hi_=mid
P('   the comparison with separate planes is better for K > %.4f'%hi_)
P('9. Base of 4 x 4 columns, exact transfer matrix (65536 states per layer), sides fixed like the outside')
n=16; S=1<<n; s=np.arange(S); inside=np.zeros(S); side=np.zeros(S)
for i in range(4):
    for j in range(4):
        a=1-2.*((s>>(4*i+j))&1); side+=a*((i in(0,3))+0.+(j in(0,3)))
        if i<3: inside+=a*(1-2.*((s>>(4*i+4+j))&1))
        if j<3: inside+=a*(1-2.*((s>>(4*i+j+1))&1))
def up(f,M):   # apply the 2x2 matrix M (index 0 = plus, 1 = minus; M[new][old]) to all 16 atoms
    f=f.reshape((2,)*n)
    for ax in range(n): f=np.moveaxis(np.tensordot(M,f,(1,ax)),0,ax)
    return f.reshape(S)
def wall(K,q,H,lat=1.,flip=True):   # vertical rule: 1, but q for minus above plus. Returns ln Z/16-type sums and the mean of the central spin in the layers 1..H
    M=np.array([[1.,1.],[q,1.]]); A=[];lz=0.
    f=np.zeros(S); f[-1]=1.   # all minus outside below
    for z in range(1-H,H+1):
        sgn=1. if z>=1 else -1.
        g=np.exp(K*(inside+lat*sgn*side)-K*40); f=up(f,M)*g; c=f.max(); f/=c; lz+=math.log(c)+K*40; A.append(f)
    b=np.zeros(S); b[0]=1.; res={}; Mt=M.T; b=up(b,Mt); Z=(A[-1]*b).sum(); lz+=math.log(Z)
    cen=1-2.*((s>>5)&1)
    for z in range(H,0,-1):
        w=A[z+H-1]*b; res[z]=float((w*cen).sum()/w.sum()); sgn=1.; b=up(b*np.exp(K*(inside+lat*side)-K*40),Mt); b/=b.max()
    return lz,[res[z] for z in range(1,H+1)]
P('   mean spin of a central atom in the layers 1,2,3 above the wall; H=5; last column: height model (Kz infinite)')
for K in (.0866,.2,.3,.44):
    row=[]
    for Kz in (.1,.25,.5,1.,2.,3.,99.): row.append(wall(K,math.exp(-4*Kz) if Kz<50 else 0.,5)[1])
    P('   K=%.4f'%K,' '.join('%.5f'%r[0] for r in row),'| layer 2:',' '.join('%.4f'%r[1] for r in row),'| increasing:',all(row[i+1][z]>=row[i][z]-1e-12 for i in range(6) for z in range(5)))
P('10. The price of a wall per atom, cubic lattice, K=Kz: proved limits  lower(K) <= tau(K) <= upper(K)')
def Zpp(K,H):   # all plus outside, ln Z in the convention of weights exp(K sigma sigma')
    M=np.array([[math.exp(K),math.exp(-K)],[math.exp(-K),math.exp(K)]]); out=[]
    for low_ in (1.,-1.):
        f=np.zeros(S); f[0 if low_>0 else -1]=1.; lz=0.
        for z in range(1-H,H+1):
            sg=low_ if z<=0 else 1.; f=up(f,M)*np.exp(K*(inside+sg*side)-K*40); c=f.max(); f/=c; lz+=math.log(c)+40*K
        out.append(lz+math.log(up(f,M)[0]))
    return out
def upper(K):
    a,b_=Zpp(K,6 if K<.3 else 4); return min((a-b_)/16,2*K)
P('   K       lower   (from the magnetization, from planes)   upper    lower without the preprint bound (Kc <= 0.230706, a = 5.2639)')
for K in (.24,.25,.275,.3,.35,.4,.4407,.5,.6,.8,1.):
    l1=low(K,K0,a3); l2=planes(K); P('   %.4f  %.5f  (%.5f, %.5f)   %.5f   %.5f'%(K,max(l1,l2),l1,l2,upper(K),max(l2,low(K,.230706,5.2639))))
g=open('limits.txt','w'); g.write('# K  lower_from_magnetization  lower_from_planes  upper (box 4x4)\n')
for K in np.round(np.arange(.205,.8001,.0085),4): g.write('%.4f %.6f %.6f %.6f\n'%(K,low(K,K0,a3),planes(K),upper(K)))
g.close()
P('time %.0f s'%(time.time()-T0))
