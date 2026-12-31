#!/usr/bin/env python3
"""Repeats the numbers of the paper "The free energy of the Ising magnet in space".   usage: python3 check.py      (one to two minutes)
Needs numpy and a C compiler (gcc), and the files tubes.py, tube.c, tube2.c and grid.txt in the same folder. Writes table.txt, the full table.
The limits themselves are made by make_table.py (about 30 minutes); here they are read from grid.txt, and four of them are calculated anew."""
import sys, itertools, math, json, random, time
from fractions import Fraction as Fr
import numpy as np, os
os.chdir(os.path.dirname(os.path.abspath(__file__)))
from tubes import *
KC=0.221654626; ok=True
def say(name,cond,*x):
    global ok; ok&=bool(cond); print(("PASS " if cond else "FAIL ")+name,*x,flush=True)

# ---------- 1. exact arithmetic on small boxes: steps, monotone, order free <= plus, width ----------
def Zex(free,plus,bonds,z,fronts=()):
    """sum over the spins of 'free' of z^(sum of s s' over bonds inside free u plus), plus spins +1, plus-plus bonds ignored; exact"""
    free=list(free); ix={c:i for i,c in enumerate(free)}; B=[];h=[0]*len(free)
    for a,b in bonds:
        if a in ix and b in ix: B.append((ix[a],ix[b]))
        elif a in ix and b in plus: h[ix[a]]+=1
        elif b in ix and a in plus: h[ix[b]]+=1
    hist={}
    for s in itertools.product((1,-1),repeat=len(free)):
        e=sum(s[i]*s[j] for i,j in B)+sum(x*y for x,y in zip(h,s)); hist[e]=hist.get(e,0)+1
    return sum(c*z**e for e,c in hist.items())
def nb3(c): return [(c[0]+1,c[1],c[2]),(c[0],c[1]+1,c[2]),(c[0],c[1],c[2]+1)]
def cube(lo,hi): return [c for c in itertools.product(range(lo,hi+1),repeat=3)]
R=cube(-3,4); bonds=[(c,d) for c in R for d in nb3(c)]
Hp=[c for c in R if c<(0,0,0)]; o=(0,0,0)
def bnd(S): S=set(S); return [b for b in bonds if b[0] in S or b[1] in S]
def ratio(S,plus,z):          # e^{L_S} (plus empty) or e^{U_S}
    B=bnd(set(S)|{o}); return Fr(Zex(list(S)+[o],plus,B,z))/Zex(S,plus,B,z)
chain=[[(-1,0,0),(0,-1,0),(0,0,-1)]]
for extra in [(-1,-1,0),(-1,0,-1),(0,-1,-1),(-1,1,0),(-1,0,1),(-1,-1,-1),(0,-1,1)]: chain.append(chain[-1]+[extra])
for z in (Fr(11,10),Fr(5,4),Fr(8,5)):
    L=[ratio(S,set(),z) for S in chain]; U=[ratio(S,set(Hp)-set(S),z) for S in chain]
    say("steps, z=e^K=%s"%z, all(a<=b for a,b in zip(L,L[1:])) and all(a>=b for a,b in zip(U,U[1:])) and L[-1]<=U[-1], "L %.6f..%.6f  U %.6f..%.6f"%tuple(math.log(x) for x in (L[0],L[-1],U[0],U[-1])))
    t=(z*z-1)/(z*z+1); ch=(z+1/z)/2
    S=chain[-1]; B=bnd(S); Z0=Zex(S,set(),B,z)
    # formula with the three correlations
    def corr(a,b):
        s=0; free=list(S); ix={c:i for i,c in enumerate(free)}; BB=[(ix[p],ix[q]) for p,q in B if p in ix and q in ix]
        for sg in itertools.product((1,-1),repeat=len(free)): s+=sg[ix[a]]*sg[ix[b]]*z**sum(sg[i]*sg[j] for i,j in BB)
        return s/Z0
    q=sum(corr(a,b) for a,b in itertools.combinations(chain[0],2))
    say("  formula 2 cosh^3 (1+t^2 q) exact", 2*ch**3*(1+t*t*q)==L[-1])
# random networks: Griffiths' inequality in the form that is used: the ratio Z(A+x)/Z(A) grows with A
random.seed(1); bad=0
for _ in range(60):
    n=7; pts=list(range(n)); E=[(i,j) for i in pts for j in range(i) if random.random()<.45]; z=Fr(random.randint(11,30),10)
    def Zn(A): A=set(A); return Zex(sorted(A),set(),[e for e in E if e[0] in A and e[1] in A],z)
    r=[Fr(Zn(set(range(1,k))|{0}))/Zn(range(1,k)) if k>1 else Fr(2) for k in range(1,n+1)]
    bad+=any(a>b for a,b in zip(r,r[1:]))
say("ratio grows with the network, 60 random networks, exact",bad==0)

# ---------- 2. the same theorem in the plane against Onsager ----------
def onsager(K):
    n=4000; p=(np.arange(n)+.5)*np.pi/n; k=2*np.sinh(2*K)/np.cosh(2*K)**2
    return math.log(2*np.cosh(2*K))+np.mean(np.log((1+np.sqrt(np.maximum(0,1-(k*np.sin(p))**2)))/2))/2
def line(m,plus): return "%d %d\n"%(m,m-1)+"".join("%d %d 1\n"%(i,i+1) for i in range(m-1))+" ".join(["1" if plus and i==0 else "0" for i in range(m)])+"\n"
for K in (0.3,0.5*math.log(1+math.sqrt(2)),0.6):
    r=[]
    for m in (4,8,12):
        a=run(line(m+1,0),K); b=run(line(m,0),K); c=run(line(m+1,1),K); d=run(line(m,1),K); r.append((a[0]-b[1],c[1]-d[0],2*K/(m+1)))
    f=onsager(K); say("plane K=%.4f"%K, all(x[0]<=f+1e-9 and f-1e-9<=x[1] for x in r), "Onsager %.8f"%f, "windows",["%.6f %.6f"%x[:2] for x in r])
    say("  width <= 2K/(m+1) in the plane",all(x[1]-x[0]<=x[2] for x in r))

# ---------- 3. table: windows, series, neighbour ----------
G={}
for l in open("grid.txt"):
    s,k,v=l.split()[:3]; G.setdefault(float(s),{}).setdefault(k,[]).append(float(v))
lo={K:max(g.get("free",[-9])+g.get("ray",[-9])) for K,g in G.items()}; hi={K:min(g["torus"]+g.get("plus",[9])) for K,g in G.items()}
Ks=sorted(G)
print("\n   K            lower         upper         width")
for K in Ks: print("  %-12.9g %.8f   %.8f   %.2e"%(K,lo[K]-1e-9,hi[K]+1e-9,hi[K]-lo[K]+2e-9))
say("windows not empty",all(lo[K]<=hi[K] for K in Ks))
HOT=[1,0,3,22,192,2046,24853,329334,4649601,68884356,1059830112,16809862992,273374177222,4539862959852,76744615270821,1317316023432372,22913901542478978,403242080061821802,7169757254509112094,
     128654570700129670404,2327634530912450464791,42424918919225263486322,778469235834728913157632,14371906938404203811137770]      # Arisue and Fujiwara; OEIS A001393
COLD=[1,0,0,1,0,3,-3,15,-30,101,-261,807,-2308,7065,-21171,65337,-200934,627249,-1962034,6192066,-19610346,62482527,-199807110,641837193,-2068695927,6691611633,-21710041944,70645706963,
      -230488840446,753903842400]                                                                                                 # OEIS A002891
cc=[Fr(0)]*24
for k in range(1,24): cc[k]=(Fr(k*HOT[k])-sum(j*cc[j]*HOT[k-j] for j in range(1,k)))/k
vc=math.tanh(KC); AMP=float(cc[23])*vc**46*23**2.89
def series(K):
    """not proved: the known terms, for K <= K_c continued with the exponent alpha = 0.11"""
    if K<=KC:
        t=math.tanh(K); return math.log(2)+3*math.log(math.cosh(K))+sum(float(cc[k])*t**(2*k) for k in range(24))+sum(AMP*k**-2.89*(t/vc)**(2*k) for k in range(24,20000))
    u=math.exp(-4*K); return 3*K+math.log(sum(a*u**k for k,a in enumerate(COLD)))
use=[K for K in Ks if K<=KC or K>=.35]
say("series inside the window at all %d grid points with K <= K_c or K >= 0.35 (at 0.35 up to its last term, 2e-6)"%len(use),all(lo[K]-1e-8<=series(K)<=hi[K]+1e-8 or K==.35 and abs(series(K)-hi[K])<2e-6 for K in use))
print("   series:",", ".join("%g: %.7f"%(K,series(K)) for K in (.1,.16,.18,.2,.21,KC,.35,.4)))
with open("table.txt","w") as f:
    f.write("# free energy per atom f(K) of the Ising magnet on the cubic lattice, limits with proof. free, plus: Theorem 4; ring, ray: Theorem 5 (a), (b)\n#  K             f at least    f at most     width     lower  upper\n")
    dn=lambda x,n: math.floor(x*10**n)/10**n; up_=lambda x,n: math.ceil(x*10**n)/10**n          # the printed limits are rounded outwards
    for K in Ks: f.write("%-13.9g  %.8f    %.8f    %.1e   %-5s  %s\n"%(K,dn(lo[K]-1e-9,8),up_(hi[K]+1e-9,8),hi[K]-lo[K]+2e-9,"free" if lo[K]==max(G[K].get("free",[-9])) else "ray","ring" if hi[K]==min(G[K]["torus"]) else "plus"))
def neighbour(K,n=96):
    T=math.tanh(K); g=4*math.sqrt(2)-5; r2=math.sqrt(2); c=np.cos((np.arange(n)+.5)*2*np.pi/n); a,b,d=np.meshgrid(c,c,c,indexing="ij")
    D=1+3*T**2+3*T**4+g*g*T**6-2*T*(1-2*T*T-g*T**4)*(a+b+d)+8*(r2-1)*T**4*(a*b+b*d+d*a)+8*(2-r2)*T**3*a*b*d
    return math.log(2)+3*math.log(math.cosh(K))+.5*np.mean(np.log(D))
fn=neighbour(KC); f0=math.log(2)+3*math.log(math.cosh(KC))
print("at K=0.221654626: neighbour %.6f, no loops %.6f, window [%.8f, %.8f]; share of the loops in the neighbour <= %.1f %%"%(fn,f0,lo[KC],hi[KC],100*(fn-f0)/(lo[KC]-f0)))
# between the grid points: f is convex
W=0; arg=0
for i in range(len(Ks)-1):
    a,b=Ks[i],Ks[i+1]; ua=(hi[b]-hi[a])/(b-a)                                             # upper limit: hi[a] + ua (K-a)
    L=[(lo[a],a,3*math.tanh(a)),(lo[b],b,3.)]                                             # lower lines: value, point, slope;  f' = 3 g with tanh K <= g <= 1
    for j in range(0,i): L.append((lo[a],a,(lo[a]-hi[Ks[j]])/(a-Ks[j])))
    for j in range(i+2,len(Ks)): L.append((lo[b],b,(hi[Ks[j]]-lo[b])/(Ks[j]-b)))
    P0=np.array([v-m*k for v,k,m in L]); P1=np.array([m for v,k,m in L]); X=[a,b]
    for x in range(len(L)):
        for y in range(x):
            if P1[x]!=P1[y]:
                z=(P0[y]-P0[x])/(P1[x]-P1[y])
                if a<z<b: X.append(z)
    X=np.array(X); w=hi[a]+ua*(X-a)-(P0[None,:]+P1[None,:]*X[:,None]).max(1)
    if w.max()>W: W,arg=w.max(),X[w.argmax()]
print("largest width between the grid points (Theorem 2): %.5f at K=%.4f"%(W,arg)); say("below 0.004",W<.004)
print("K <= %g: f - ln2 - 3 ln cosh K lies in [0, %.1e];  K >= %g: f - 3K lies in [0, %.1e]"%(Ks[0],hi[Ks[0]]-math.log(2)-3*math.log(math.cosh(Ks[0])),Ks[-1],hi[Ks[-1]]-3*Ks[-1]))
say("a fresh run gives the stored numbers", abs(step(W21,1,KC,1e-8)[1]-0.783256719)<2e-8 and abs(run(torus(4,4),KC)[1]/16-0.783813741)<1e-8)
P=json.loads([l.split(None,3)[3] for l in open("grid.txt") if l.startswith("0.25 ray")][0])
A=low(.25,3,3,6,P,1e-8); say("Rayleigh limit, small version K=0.25", A<=hi[.25], "%.7f"%A)
# the Rayleigh limit in the plane against Onsager:  F(m+1)-F(m) with changed last columns
for K in (.35,.44068679,.5):
    best=-9
    for Ks_ in (K*.8,K,K*1.2):
        for h in (0,.1,.3,.6):
            def F(m): return run2("%d %d\n"%(m,m-1)+"".join("%d %d %r\n"%(i,i+1,K) for i in range(m-1))+"".join("%r %r\n"%((Ks_,h) if i in(0,m-1) else (K,0.)) for i in range(m)),1e-10)
            best=max(best,F(8)[0]-F(7)[1])
    say("Rayleigh limit in the plane K=%.3f"%K,best<=onsager(K)+1e-9,"%.7f <= %.7f"%(best,onsager(K)))

# ---------- 4. two copies joined by two chains: identity and zeros ----------
def box(l): V=list(itertools.product(*map(range,l))); ix={v:i for i,v in enumerate(V)}; return V,[(ix[v],ix[w]) for v in V for w in nb3(v) if w in ix]
def brute(n,E,K,pair=None):
    c=np.arange(1<<n); s=[1-2*((c>>i)&1) for i in range(n)]; e=sum(s[i]*s[j] for i,j in E); w=np.exp(K*e)
    return (w if pair is None else w*s[pair[0]]*s[pair[1]]).sum()
V,E=box((2,2,2)); n=8
for K in (0.31+0.12j,-0.2+0.4j):
    for m1,m2 in ((3,3),(5,3)):
        # chains as extra atoms: too many for a direct sum over 16+6 atoms, so sum the chains by matrices
        M=np.array([[np.exp(K),np.exp(-K)],[np.exp(-K),np.exp(K)]]); C1=np.linalg.matrix_power(M,m1); C2=np.linalg.matrix_power(M,m2)
        c=np.arange(256); s=np.array([(c>>i)&1 for i in range(8)]); sp=1-2*s; w=np.exp(K*sum(sp[i]*sp[j] for i,j in E)); a,cc=1,7
        d=(w[:,None]*w[None,:]*C1[s[a][:,None],s[a][None,:]]*C2[s[cc][:,None],s[cc][None,:]]).sum()
        r=2**(m1+m2-2)*(np.cosh(K)**(m1+m2)*w.sum()**2+np.sinh(K)**(m1+m2)*(w*sp[a]*sp[cc]).sum()**2)
        say("glue identity K=%s chains %d,%d"%(K,m1,m2),abs(d-r)<1e-9*abs(d))
def layerZ(a,b,h,K,corners):
    """Z and Y (spins at two opposite top corners) of the free a x b x h box at complex K"""
    N=a*b; c=np.arange(1<<N); s=[1-2*((c>>i)&1).astype(float) for i in range(N)]
    e=sum(s[x*b+y]*s[(x+1)*b+y] for x in range(a-1) for y in range(b))+sum(s[x*b+y]*s[x*b+y+1] for x in range(a) for y in range(b-1))
    D=np.exp(K*e); v=D.copy()
    for _ in range(h-1):
        for i in range(N):
            v=v.reshape(-1,2,1<<i); p,q=np.exp(K),np.exp(-K); v=np.stack([p*v[:,0]+q*v[:,1],q*v[:,0]+p*v[:,1]],1)
        v=v.reshape(-1)*D
    return v.sum(),(v*s[0]*s[N-1]).sum()
def nearest(fun,guess):
    best=None
    for g in guess:
        a,b=g,g+0.003j; fa,fb=fun(a),fun(b)
        for _ in range(40):
            if fb==fa: break
            c=b-fb*(b-a)/(fb-fa); a,fa=b,fb; b=c; fb=fun(b)
            if abs(b-a)<1e-13 or abs(b)>3: break
        if abs(b-a)<1e-9 and (best is None or abs(b-KC)<abs(best-KC)): best=b
    return best
print("zero K0 nearest to K_c for the box m x m x m alone, and for two boxes joined by chains (3,3) and (5,3) at two opposite corners of the top layer")
dist=[]
for m in (2,3,4):
    gs=[x+1j*y for x in (.2,.3,.4) for y in (.1,.2,.3,.45)] if m<4 else [KC+(q-KC)*u for q in zold for u in (.45,.6,.75,.9)]+[.2+.1j,.3+.1j]
    def f0(K): Z,Y=layerZ(m,m,m,K,0); return Z/np.exp(3*m*m*(m-1)*K)
    def gl(k): 
        def f(K): Z,Y=layerZ(m,m,m,K,0); return (np.cosh(K)**k*Z*Z+np.sinh(K)**k*Y*Y)/np.exp(6*m*m*(m-1)*K)
        return f
    z=[nearest(f,gs) for f in (f0,gl(6),gl(8))]; zold=z; dist.append([abs(x-KC) for x in z]); print("  m=%d "%m,["%.4f%+.4fi dist %.4f"%(x.real,x.imag,abs(x-KC)) for x in z],flush=True)
say("the distance falls with the size",all(dist[i][j]>dist[i+1][j] for i in range(2) for j in range(3)))

# ---------- 5. constants of the explicit version ----------
Klo,Khi=math.atanh(.2),.2528; r=.02                      # classical bounds for K_c
ring_=r*np.exp(1j*np.linspace(0,2*np.pi,2001)); tmin=min(abs(np.tanh(k+ring_)).min() for k in np.linspace(Klo,Khi,60)); tmax=max(abs(np.tanh(k+ring_)).max() for k in np.linspace(Klo,Khi,60))
lnM=math.log(tmin**-8*(1+tmax**2)*math.exp(49)+tmin**-6); om=1-4/math.pi*math.atan(math.sqrt(.6))
print("|tanh K| on the disc between %.4f and %.4f, ln M = %.2f, harmonic measure %.5f"%(tmin,tmax,lnM,om))
say("constants 164 and 6.3",lnM<62.8 and (1-om)*62.8/(2*om)<164 and 1/om<6.3,"%.1f %.2f"%((1-om)*62.8/(2*om),1/om))
print("\nALL CHECKS PASSED" if ok else "\nSOMETHING FAILED")
