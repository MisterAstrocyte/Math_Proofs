"""The crystal on a thread.  Repeats the numbers of the paper, apart from the longest runs:  python3 check.py   (numpy; gcc; about one minute)"""
import os, sys, math, json, random, itertools, subprocess
HERE=os.path.dirname(os.path.abspath(__file__)); os.chdir(HERE); sys.path.insert(0,HERE)
from fractions import Fraction as Fr
import numpy as np
from slab import *
KC=0.221654626; SERIES=0.7778507; ok=True
def say(name,cond,*x):
    global ok; ok&=bool(cond); print(("ok   " if cond else "WRONG"),name,*x)

print("1. The program against the full matrix, built from its definition")
def full(p,q,r,K):
    N=1<<r; T=np.zeros((N,N))
    for s in range(N):
        sp=lambda d:1-2*((s>>(d-1))&1)
        for new in (0,1): T[((s<<1)|new)&(N-1),s]+=math.exp(K*(1-2*new)*(sp(p)+sp(q)+sp(r)))
    return math.log(max(abs(np.linalg.eigvals(T))))
D=[abs(upper(*a,KC)[1]-1e-8-full(*a,KC)) for a in ((1,2,3),(2,3,4),(3,5,7),(4,5,7),(1,3,9))]; say("largest difference for five small threads %.1e"%max(D),max(D)<4e-8)

print("2. Covers, counted exactly with fractions")
def Zex(V,E,H,x,y):
    """sum over all states; x = e^(2K), y = e^(2h): a bond gives x if its spins agree, a spin + gives y where H says so (common factors left out on both sides)"""
    Z=Fr(0)
    for s in itertools.product((0,1),repeat=V): Z+=x**sum(s[a]==s[b] for a,b in E)*y**sum(s[v] for v in H)
    return Z
def crystal(mods,steps,field):
    G=list(itertools.product(*map(range,mods))); ix={g:i for i,g in enumerate(G)}
    return len(G),[(ix[g],ix[tuple((a+b)%m for a,b,m in zip(g,s,mods))]) for g in G for s in steps],(range(len(G)) if field else [])
n=0; good=True; random.seed(1)
for x in (Fr(3,2),Fr(21,10),Fr(4)):
    y=Fr(5,4)
    big=Zex(*crystal((4,4),((1,0),(0,1)),0),x,y)                                   # box 4 x 4 over all closed threads with 4 and 2 atoms
    for N in (2,4):
        for p in itertools.product(range(N),repeat=2):
            if p[0]%2 or p[1]%2: good&=big<=Zex(*crystal((N,),((p[0],),(p[1],)),0),x,y)**(16//N); n+=1
    big=Zex(*crystal((2,2,2),((1,0,0),(0,1,0),(0,0,1)),1),x,y)                      # box 2 x 2 x 2, with fields
    for N in (2,4,8):
        for p in itertools.product(range(N),repeat=3):
            if N==2 and any(p): good&=big<=Zex(*crystal((2,),[(a,) for a in p],1),x,y)**4; n+=1
    for p in ((1,2,3),(1,3,4),(2,3,1),(1,1,2)):                                     # closed threads with 8 atoms over those with 4 and 2, with fields
        big=Zex(*crystal((8,),[(a,) for a in p],1),x,y)
        for N in (4,2): good&=big<=Zex(*crystal((N,),[(a%N,) for a in p],1),x,y)**(8//N); n+=1
say("Z(cover) <= Z^(2^k) in %d cases"%n,good)
k7=lambda K: math.log(2*math.exp(21*K)+14*math.exp(9*K)+42*math.exp(K)+70*math.exp(-3*K))/7
E=[(i,(i+d)%7) for i in range(7) for d in (1,2,3)]; b=sum(math.exp(KC*sum((1-2*s[a])*(1-2*s[c]) for a,c in E)) for s in itertools.product((0,1),repeat=7))
say("seven atoms, all joined: %.6f at the critical point"%k7(KC),abs(math.log(b)/7-k7(KC))<1e-12)
print("K7=%.4f"%k7(KC))

print("3. The plane: threads (p,q) at the critical point against Onsager's value")
def plane(p,q,K):
    N=1<<q; w=np.ones(N); ix=np.arange(N); ek,em=math.exp(K),math.exp(-K)
    for it in range(4000):
        old=w.copy()
        for j in range(q):
            s=ix[(ix>>j)&1==0]; f=np.exp(K*(1-2*((s>>((j-p)%q))&1))); u,d=w[s],w[s|1<<j]; w[s]=f*(ek*u+em*d); w[s|1<<j]=(em*u+ek*d)/f
        R=w/old; w/=w.max()
        if R.max()/R.min()-1<1e-12: break
    return math.log(R.max())/q
K2=.5*math.log(1+math.sqrt(2)); f2=.5*math.log(2)+2*.915965594177219015/math.pi; P=[(1,2),(1,3),(2,3),(3,4),(3,5),(4,5),(1,8),(5,8),(7,8),(7,12),(11,12),(5,13),(9,13),(12,13)]
V={a:plane(*a,K2) for a in P}; say("all %d values lie above %.10f"%(len(P),f2),all(v>f2 for v in V.values()))
for a in P: print("   PLANE %d %d %.7f %.5f"%(*a,V[a],(V[a]-f2)*(a[0]**2+a[1]**2)))
print("   pi/12 = %.6f"%(math.pi/12))

print("4. All threads up to r = 11 at the critical point")
def loops(p,q,r,R=16):
    L=[]
    for x in range(-R,R+1):
        for y in range(-R,R+1):
            if (p*x+q*y)%r==0 and (x or y): L.append((x*x+y*y+((p*x+q*y)//r)**2,x,y,-(p*x+q*y)//r))
    L.sort(); a=np.array(L[0][1:])
    for l in L[1:]:
        if np.any(np.cross(a,l[1:])): return a,np.array(l[1:])
def zeta(p,q,r,n=80):
    """sum of 1/|x|^3 over all closed loops x; the part outside a large ellipse as an integral"""
    a,b=loops(p,q,r); A=math.sqrt(p*p+q*q+r*r); i=np.arange(-n,n+1); I,J=np.meshgrid(i,i); s=(I*I*(a@a)+2*I*J*(a@b)+J*J*(b@b)).astype(float); s[n,n]=np.inf; c=.7*n*n*(a@a)
    return (s[s<=c]**-1.5).sum()+2*math.pi/A/math.sqrt(c)
def triples(r): return [(p,q,r) for q in range(2,r) for p in range(1,q) if math.gcd(math.gcd(p,q),r)==1]
best=[]; same=True; cnt=0
for r in range(3,12):
    T={a:upper(*a,KC,tol=1e-7)[1] for a in triples(r)}; cnt+=len(T); b=min(T,key=T.get); same&=b==min(T,key=lambda a:zeta(*a)); best.append(b)
print("   %d threads; best ones:"%cnt,", ".join(map(str,best))); say("the lattice sum puts the same thread first for each r",same)
S=json.load(open("shapes_raw.json")); X=[(int(p),int(q),int(r),lo,hi) for p,q,r,*_,lo,hi in S]+[(23,27,28,.7789890216,.7789890392),(25,30,31,.7788115098,.7788115291)]
json.dump([[p,q,r,round(hi+1e-8,9)] for p,q,r,lo,hi in X],open("shapes.json","w"))
rows={r:(p,q,r,upper(p,q,r,KC)[1]) for p,q,r in ((3,4,5),(5,7,8),(8,10,11),(12,15,16),(16,19,20))}; rows.update({r:(p,q,r,hi+1e-8) for p,q,r,lo,hi in X if r in (28,31)})
for r in sorted(rows):
    p,q,r,v=rows[r]; a,b=loops(p,q,r); print("   THREAD %d %d %d %.7f %d %d %.6f %.3f"%(p,q,r,math.ceil(v*1e7)/1e7,a@a,b@b,v-SERIES,(v-SERIES)*(p*p+q*q+r*r)**.75))
say("every thread lies above the value of the series",all(hi>SERIES for *_,hi in X)); print("   NSHAPES %d"%len(X))
A=np.array([math.sqrt(p*p+q*q+r*r) for p,q,r,*_ in X]); u=np.array([zeta(p,q,r) for p,q,r,*_ in X])*A**1.5; y=np.array([hi for *_,hi in X]); R=np.array([r for _,_,r,*_ in X])
print("   (value - series) x area^1.5: %.3f to %.3f"%(((y-SERIES)*A**1.5).min(),((y-SERIES)*A**1.5).max()))
for m in (8,10,12,14):
    s=R>=m
    for extra in (0,1):
        M=np.array([np.ones(s.sum()),A[s]**-1.5,(u[s]-9)*A[s]**-1.5,(u[s]-9)**2*A[s]**-1.5]+([A[s]**(-1.5-.415)] if extra else [])).T; c=np.linalg.lstsq(M,y[s],rcond=None)[0]; print("   FIT r>=%d %s f = %.6f"%(m,"with correction" if extra else "plain          ",c[0]))

print("5. The lower limit: the method in the plane, where f is known")
for K in (.4,K2,.48):
    b=-9
    for K1 in (K*.7,K*.9,K):
        for h1 in (0,.1,.2):
            for K22 in (K,K*1.3):
                for K3 in (K,K*.95):
                    F=lambda Kl,hl,Kp: site(len(Kl),[(i,Kl[i],hl[i],[(i-1,Kp[i-1])] if i else []) for i in range(len(Kl))],1e-10)
                    d,n=layers((K1,h1,K22,K3,0.),3,K); b=max(b,F(*n)[0]-F(*d)[1])
    th=np.linspace(0,math.pi,20001); c=math.cosh(2*K)/math.tanh(2*K); k=2*math.sinh(2*K)/math.cosh(2*K)**2; g=np.log((1+np.sqrt(np.maximum(0,1-k*k*np.sin(th)**2)))/2); ex=math.log(2*math.cosh(2*K))+((g[1:]+g[:-1])/2).sum()*(th[1]-th[0])/2/math.pi
    say("K=%.4f: %.6f below Onsager's %.6f"%(K,b,ex),b<=ex and ex-b<.02)

print("6. The windows")
D=json.load(open("limits.json")); old={}
for l in open("earlier_limits.txt"):
    if l[0]!="#": z=l.split(); old[float(z[0])]=(float(z[1]),float(z[2]))
lo,hi,src={},{},{}
for K,(a,b) in old.items(): lo[K],hi[K],src[K]=a,b,["earlier","earlier"]
for s,d in D.items():
    K=float(s); lo.setdefault(K,-9); hi.setdefault(K,9); src.setdefault(K,["earlier","earlier"])
    if d["lower"]>lo[K]: lo[K]=d["lower"]; src[K][0]="slabs"
    if d["upper"]<hi[K]: hi[K]=d["upper"]; src[K][1]="thread"
Ks=sorted(lo); say("%d temperatures, lower limit below upper limit"%len(Ks),all(lo[K]<hi[K] for K in Ks))
dn=lambda x,n: math.floor(x*10**n)/10**n; up_=lambda x,n: math.ceil(x*10**n)/10**n
with open("table.txt","w") as f:
    f.write("# free energy per atom f(K) of the Ising magnet on the cubic lattice, limits with proof, rounded outwards\n# slabs: formula (7) of the paper; thread: Theorem 1(a); earlier: from the paper 'The free energy of the Ising magnet in space'\n#  K             f at least    f at most     width     lower    upper\n")
    for K in Ks: f.write("%-13.9g  %.8f    %.8f    %.1e   %-7s  %s\n"%(K,dn(lo[K]-1e-9,8),up_(hi[K]+1e-9,8),hi[K]-lo[K]+2e-9,*src[K]))
d=D["0.25"]; a=lower(d["par"],d["edge"],3,2,(4,5),.25); say("small fresh lower limit at K=0.25: %.6f"%a,a<=hi[.25] and a>.8205)
b=upper(14,17,18,.25)[1]; say("small fresh upper limit at K=0.25: %.6f"%b,b>=lo[.25])
print("   critical point: %.8f <= f <= %.8f, width %.5f, before %.5f; share of the upper side %.0f %%"%(lo[KC],hi[KC],hi[KC]-lo[KC],old[KC][1]-old[KC][0],100*(hi[KC]-SERIES)/(hi[KC]-lo[KC])))
W=0
for i in range(len(Ks)-1):                                                         # between the grid points: f is convex, 3 tanh K <= f' <= 3
    a,b=Ks[i],Ks[i+1]; ua=(hi[b]-hi[a])/(b-a); L=[(lo[a],a,3*math.tanh(a)),(lo[b],b,3.)]
    L+=[(lo[a],a,(lo[a]-hi[k])/(a-k)) for k in Ks[:i]]+[(lo[b],b,(hi[k]-lo[b])/(k-b)) for k in Ks[i+2:]]
    P0=np.array([v-m*k for v,k,m in L]); P1=np.array([m for v,k,m in L]); Z=[a,b]
    for x in range(len(L)):
        for y_ in range(x):
            if P1[x]!=P1[y_]:
                z=(P0[y_]-P0[x])/(P1[x]-P1[y_])
                if a<z<b: Z.append(z)
    Z=np.array(Z); w=hi[a]+ua*(Z-a)-(P0[None,:]+P1[None,:]*Z[:,None]).max(1)
    if w.max()>W: W,arg=w.max(),Z[w.argmax()]
print("   ALL temperatures: width at most %.5f at K=%.4f"%(W,arg))
C0=0.252731009858663; t=math.tanh(KC)
def bits(lo_,hi_):
    """entropy at K = 0.221654626 from f - K f', f' = 3g: f' is bounded by convexity, and from above also by the infrared bound 2g <= t + 1/t - 1/C(0)"""
    T=[(0.,math.log(2),math.log(2))]+[(K,lo_[K],hi_[K]) for K in sorted(lo_)]; l,h=lo_[KC],hi_[KC]
    return max(max((K2_*l-KC*h2)/(K2_-KC) for K2_,l2,h2 in T if K2_>KC),l-1.5*KC*(t+1/t-1/C0))/math.log(2),min((KC*h1-K1*l)/(KC-K1) for K1,l1,h1 in T if K1<KC)/math.log(2)
T=[(0.,math.log(2),math.log(2))]+[(K,lo[K],hi[K]) for K in Ks]; l,h=lo[KC],hi[KC]
print("   BITS per atom at K=0.221654626: between %.4f and %.4f, before between %.4f and %.4f"%(*bits(lo,hi),*bits({K:v[0] for K,v in old.items()},{K:v[1] for K,v in old.items()})))
gl=max((l-h1)/(KC-K1) for K1,l1,h1 in T if K1<KC)/3; gu=min((h2-l)/(K2_-KC) for K2_,l2,h2 in T if K2_>KC)/3; print("   correlation of two neighbours there: between %.4f and %.4f"%(gl,gu))
f0=math.log(2)+3*math.log(math.cosh(KC)); print("   the solvable neighbour (0.776394) holds at most %.1f %% of the loops"%(100*(.776394-f0)/(l-f0)))
print("ALL CHECKS PASSED" if ok else "SOMETHING IS WRONG")
