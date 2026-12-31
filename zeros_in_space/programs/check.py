"""Repeats all numbers of RESULT.md (zeros of the three-dimensional Ising magnet). numpy only. Data: folder data/ (made with box.c, minimal.cpp, contours.cpp, cube4.c)."""
import sys, os, json, glob, math, itertools, random
from fractions import Fraction as Fr
import numpy as np
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE)
from moments import *
import lowT
KC=0.221654626; NM=13
def head(s): print('\n== '+s)

head('1. exact coefficients c_n from the counts in free boxes (finite lattice method, whole numbers)')
box={}
for f in glob.glob(HERE+'/data/box_*.txt'):
    L=open(f).read().split('\n'); a,b,c,n=map(int,L[0].split())
    box[(a,b,c)]=[{e:int(v) for e,v in enumerate(L[k+1].split()) if v!='0'} for k in range(n+1)]
def pm(p,q):
    r={}
    for i,a in p.items():
        for j,b in q.items(): r[i+j]=r.get(i+j,0)+a*b
    return r
def newton(P,top):                                  # ln P = sum p_n y^n/n
    p=[None]*(top+1)
    for n in range(1,top+1):
        r={e:n*v for e,v in P[n].items()}
        for k in range(1,n):
            for e,v in pm(p[k],P[n-k]).items(): r[e]=r.get(e,0)-v
        p[n]={e:v for e,v in r.items() if v}
    return p
pp={k:newton(v,NM) for k,v in box.items()}
minimal={}
for l in open(HERE+'/data/minimal.txt'):
    a,b,c,n=map(int,l.split()); minimal[(a,b,c)]=n
def W(t,n):
    r={}; co=(1,-2,1)
    for i,j,k in itertools.product(range(3),repeat=3):
        s=(t[0]-i,t[1]-j,t[2]-k)
        if min(s)<=0: continue
        for e,v in pp[tuple(sorted(s))][n].items(): r[e]=r.get(e,0)+co[i]*co[j]*co[k]*v
    return {e:v for e,v in r.items() if v}
P=[None]*(NM+1)
for n in range(1,NM+1):
    r={}
    for a in range(1,n+1):
        for b in range(a,n+1):
            for c in range(b,n+3-a-b):
                m=len(set(itertools.permutations((a,b,c))))
                if (a,b,c)==(5,5,5): w={e:13*minimal[(5,5,5)]*math.comb(12,e)*(-1)**(12-e) for e in range(13)}
                else: w=W((a,b,c),n)
                if a+b+c==n+2 and (a,b,c)!=(5,5,5):  # lowest order = minimal animals
                    assert w=={e:n*minimal[(a,b,c)]*math.comb(n-1,e)*(-1)**(n-1-e) for e in range(n)} if (a,b,c) in minimal else True
                for e,v in w.items(): r[e]=r.get(e,0)+m*v
    P[n]={3*n-e:-v for e,v in r.items() if v}
assert all({e:v for e,v in P[n].items() if v}==CN[n] for n in range(1,NM+1)) and all(sum(P[n].values())==(-1)**n for n in range(1,NM+1))
for n in range(1,NM+1): print('c_%d ='%n,' '.join('%+dx^%d'%(v,e) for e,v in sorted(CN[n].items())))
ms={}
for n in range(0,NM+1):
    for e,v in CN[n].items(): ms[e]=ms.get(e,0)+(2 if n else 1)*v
print('1+2 sum c_n, orders 0..18 (known low-temperature series of the magnetization):',[ms.get(e,0) for e in range(19)])

head('2. the same coefficients from closed boxes, by brute force; first difference at n = shortest side')
def torus_counts(L,top):
    N=L[0]*L[1]*L[2]; idx=lambda x,y,z:(x%L[0])+L[0]*((y%L[1])+L[1]*(z%L[2])); nb=[[] for _ in range(N)]
    for z in range(L[2]):
        for y in range(L[1]):
            for x in range(L[0]):
                for d in ((1,0,0),(0,1,0),(0,0,1)):
                    i,j=idx(x,y,z),idx(x+d[0],y+d[1],z+d[2]); nb[i].append(j); nb[j].append(i)
    M=np.zeros((N,N),dtype=np.int64)
    for i in range(N):
        for j in nb[i]: M[i,j]+=1
    out=[{0:1}]
    # sets that contain atom 0: a_k = N/k * (number of these)
    for k in range(1,top+1):
        r={}
        if k==1: r={0:1}
        elif k==2:
            for j in range(1,N): r[M[0,j]]=r.get(M[0,j],0)+1
        elif k==3:
            i,j=np.triu_indices(N,1); s=i>0; v=(M[0,i]+M[0,j]+M[i,j])[s]; r=dict(zip(*[q.tolist() for q in np.unique(v,return_counts=True)]))
        else:
            i,j=np.triu_indices(N,1); s=i>0; i,j=i[s],j[s]; b=M[0,i]+M[0,j]+M[i,j]
            for l in range(3,N):
                s=j<l; v=b[s]+M[0,l]+M[i[s],l]+M[j[s],l]
                for e,c in enumerate(np.bincount(v)): 
                    if c: r[e]=r.get(e,0)+int(c)
        out.append({int(e):int(Fr(N*c,k)) for e,c in r.items() if c})
    return N,out
for L,top in (((3,3,3),3),((3,4,5),3),((4,4,4),4),((4,5,6),4),((5,5,5),4)):
    N,a=torus_counts(L,top); p=newton(a,top); res=[]
    for n in range(1,top+1):
        c={3*n-e:Fr(-v,N) for e,v in p[n].items()}; res.append(c==CN[n])
    print('box',L,'c_n equal to the infinite magnet for n=1..%d:'%top,res)

head('3. mean of cos(theta) over all zeros is -(1/N) sum u^degree, for random networks')
random.seed(1); worst=0
for t in range(20):
    N=random.randint(3,9); u=random.uniform(.1,.95); E=[(i,j) for i in range(N) for j in range(i) if random.random()<.5]
    a=np.zeros(N+1)
    for s in range(1<<N): a[bin(s).count('1')]+=u**sum((s>>i^s>>j)&1 for i,j in E)
    z=np.roots(a[::-1]); deg=[sum(i in e for e in E) for i in range(N)]
    worst=max(worst,abs(np.mean(z).real+np.mean([u**d for d in deg])), abs(abs(z)-1).max()**2)
print('largest defect',worst)

head('4. signs: largest coupling K_n with c_n(K_n)=0, and number of sign changes for K>0')
from decimal import Decimal as D, getcontext
getcontext().prec=60
def cx(n,K): x=(D(-4)*D(repr(float(K)))).exp(); return sum(D(v)*x**e for e,v in CN[n].items())
Kn={}
for n in range(2,NM+1):
    g=[float(k) for k in np.arange(0.0005,0.6,0.0005)]; p=[cx(n,k)>0 for k in g]; i=[i for i in range(len(p)-1) if p[i]!=p[i+1]]
    a,b=g[i[-1]],g[i[-1]+1]
    for _ in range(50):
        m=(a+b)/2
        if cx(n,m)>0: a=m
        else: b=m
    Kn[n]=a; print('n=%d  sign changes %d  K_n=%.6f'%(n,len(i),a))
def sturm(p,lo,hi):
    # number of different zeros in (lo,hi], exact (Sturm); p = list of whole coefficients, lowest first
    def rem(a,b):
        a=a[:]
        while len(a)>=len(b):
            q=a[-1]/b[-1]
            for i in range(len(b)): a[len(a)-len(b)+i]-=q*b[i]
            a.pop()
            while a and a[-1]==0: a.pop()
        return a
    ch=[[Fr(v) for v in p],[Fr(i*v) for i,v in enumerate(p)][1:]]
    while True:
        r=rem(ch[-2],ch[-1])
        if not r: break
        m=abs(r[-1]); ch.append([-v/m for v in r])
    def var(x):
        sg=[v for v in (sum(c*x**i for i,c in enumerate(q)) for q in ch) if v!=0]; return sum((a>0)!=(b>0) for a,b in zip(sg,sg[1:]))
    return var(lo)-var(hi)
res=[];res2=[];x0=Fr(5382,10000)            # x0 > exp(-4*0.1549)=0.53816...
for n in range(2,NM+1):
    lo=min(CN[n]); p=[CN[n].get(e,0) for e in range(lo,3*n+1)]; res.append(sturm(p,Fr(0),Fr(1))); res2.append(sturm(p,Fr(0),x0))
print('exact (Sturm): zeros of c_n in 0<x<=1, n=2..13:',res,'  in 0<x<=0.5382, that is K>=0.1549:',res2)
print('c_n(K_c), n=1..13:',['%.5f'%v for v in c_values(KC)[1:]])

head('5. limits for the first zero / the edge, in degrees; from below Peters-Regts, from above the sums c_1..c_n')
print('K      below    above(n=3)  above(n=5)  above(n=9)  above(n=13)')
for K in (0.05,0.1,0.15,0.18,0.2,KC,0.25,0.3,0.5): 
    c=c_values(K); print('%.4f %8.3f '%(K,peters_regts(K)),'  '.join('%9.3f'%edge(c[:n+1])[0] for n in (3,5,9,13)))

head('6. window for the share F(alpha) of the zeros with |theta|<=alpha (n=13), and the simple width 2 rho/(n+1)')
def dual(c,t,upper):
    """the polynomial p of order N that proves the limit: p>=1 on [t,1], p>=0 on [-1,1] (upper) or p<=1, p<=0 below t (lower). Returns integral, worst violation"""
    N=len(c)-1
    for fixed in ([],[-1.0,1.0]) if N%2==0 else ([-1.0],[1.0]):
        with np.errstate(all='ignore'): x,w=rule(c,list(fixed),t)
        if np.isfinite(w).all() and w.min()>-1e-13 and x.min()>-1-1e-12 and x.max()<1+1e-12: break
    it=np.argmin(abs(x-t)); val=np.array([1.0 if (i>=it if upper else i>it) else 0.0 for i in range(len(x))])
    A=[];b=[]
    T=np.polynomial.chebyshev
    for i,xi in enumerate(x):
        A.append(T.chebvander(np.array([xi]),N)[0]); b.append(val[i])
        if i!=it and abs(abs(xi)-1)>1e-9:
            A.append([T.chebval(xi,T.chebder(np.eye(N+1)[k])) if k else 0.0 for k in range(N+1)]); b.append(0.0)
    q=np.linalg.solve(np.array(A),np.array(b)); g=np.cos(np.linspace(0,np.pi,40001)); v=T.chebval(g,q); ind=(g>=t).astype(float)
    return float(q@c), float(max(0,(ind-v).max()) if upper else max(0,(v-ind).max()))
bad=0
for K in (0.1,0.2,KC,0.25,0.4,0.8):
    c=c_values(K); row=[]
    for al in (15,30,60,90,120,150):
        r=np.radians(al); lo,hi,err=window(c,r); w=2*rho(c,r)/14; assert hi-lo<=w+1e-9
        if K!=0.1 or al>40:
            u,v1=dual(c,np.cos(r),True); l,v2=dual(c,np.cos(r),False); bad=max(bad,abs(u-hi),abs(l-lo),v1,v2)
        row.append('%d: %.4f-%.4f (%.4f)'%(al,lo,hi,w))
    print('K=%.4f '%K,'  '.join(row))
print('largest defect of the proving polynomials (value, sign on 40001 points):',bad)

head('7. exact zeros of the closed cube 4x4x4 and of boxes 3x3xM against all statements')
def zeros_from(a):
    """angles in (0,pi) and pi, from the weights a_k=a_{N-k} of k spins down"""
    N=len(a)-1; k=np.arange(N+1)
    g=np.linspace(0,np.pi,200*N+1)[:-1]+1e-9; R=lambda t: np.cos(np.outer(np.atleast_1d(t),k-N/2))@a
    v=R(g); i=np.where(np.sign(v[1:])!=np.sign(v[:-1]))[0]; lo,hi=g[i].copy(),g[i+1].copy(); s=np.sign(v[i])
    for _ in range(60):
        m=(lo+hi)/2; f=np.sign(R(m))==s; lo=np.where(f,m,lo); hi=np.where(f,hi,m)
    z=(lo+hi)/2
    if N%2: z=np.append(z[z<np.pi-1e-6],np.pi)
    return z
def ring(M,K):
    """3x3xM closed box: weights a_k from the transfer matrix at the roots of unity"""
    u=math.exp(-2*K); S=512; b=np.array([[s>>i&1 for i in range(9)] for s in range(S)])
    e=np.zeros(S)
    for y in range(3):
        for x in range(3): i=3*y+x; e+=(b[:,i]!=b[:,3*y+(x+1)%3]); e+=(b[:,i]!=b[:,3*((y+1)%3)+x])
    X=(b[:,None,:]!=b[None,:,:]).sum(2); T=u**X*u**(e[:,None]); n=b.sum(1); N=9*M; val=np.zeros(N+1,complex)
    for j in range((N+1)//2+1):
        z=np.exp(2j*np.pi*j/(N+1)); val[j]=np.trace(np.linalg.matrix_power(T*(z**n)[:,None],M)); val[-j if j else 0]=np.conj(val[j]) if j else val[0]
    return np.fft.fft(val).real/(N+1)
u1,a0=0.227,0.04
def phi(c,t): return t+2*sum(c[n]*np.sin(n*t)/n for n in range(1,len(c)))
def report(name,a,L,K):
    a=(a+a[::-1])/2; N=len(a)-1; z=zeros_from(a); full=np.concatenate([z[z<np.pi-1e-9],2*np.pi-z[z<np.pi-1e-9],z[z>=np.pi-1e-9]]); assert len(full)==N,(len(full),N)
    c=c_values(K); d=max(abs(np.mean(np.cos(n*full))-c[n]) for n in range(1,L)); dL=abs(np.mean(np.cos(L*full))-c[L])
    s='%s K=%.4f: first zero %.4f deg, limits %.4f..%.4f; largest defect of the sums n<L %.1g, at n=L %.2g'%(name,K,np.degrees(z[0]),peters_regts(K),edge(c[:L])[0],d,dL)
    ok=True
    for al in np.linspace(5,175,69):
        r=np.radians(al); w=window(c[:L],r) if L>1 else None
        if w: F=np.mean(np.minimum(full,2*np.pi-full)<=r); ok&=(w[0]-1e-9<=F<=w[1]+1e-9)
    s+='; all 69 windows hold: %s'%ok
    u=math.exp(-2*K)
    if u<=u1:
        j=np.arange(1,len(z)+1); dev=abs(N*phi(c,z)-(2*j-1)*np.pi).max(); dev0=abs(N*z-(2*j-1)*np.pi).max()
        eps=(3/36)*(a0/4)*(u/u1)**36; eta=3*a0*N/(8*L)*(u/u1)**(4*L); r=lowT.G*u*math.exp(a0); b0=L*min(4,L); Eb=3*N/b0*lowT.A*r**b0/(1-r)
        s+='; N Phi - (2j-1)pi: largest %.3g, proved limit %.3g (without the c_n: %.3g)'%(dev,2*eta+math.pi*math.expm1(Eb)+2*N*eps,dev0)
    print(s)
for K in ('0.15','0.221654626','0.8','1.0'):
    a=np.array([float(l.split()[1]) for l in open(HERE+'/data/cube4_K%s.txt'%K)]); report('4x4x4',a,4,float(K))
for M,K in ((3,0.1),(3,0.15),(3,0.2),(4,KC),(8,0.3),(12,0.4),(3,0.9),(8,1.0),(16,1.1)): report('3x3x%d'%M,ring(M,K),3,K)

head('7b. |z^m P(1/z)/P(z)| <= 1 for |z|<=1 (plus spins outside), random sets of atoms')
rng=np.random.default_rng(3); worst=0; dev=0
for t in range(60):
    S={(0,0,0)}
    while len(S)<rng.integers(2,11):
        a=list(S)[rng.integers(len(S))]; d=[0,0,0]; d[rng.integers(3)]=int(rng.choice([-1,1])); S.add(tuple(a[i]+d[i] for i in range(3)))
    A=list(S); m=len(A); u=rng.uniform(.1,.95); E=[(i,j) for i in range(m) for j in range(i) if sum(abs(A[i][k]-A[j][k]) for k in range(3))==1]; c=np.zeros(m+1)
    for s in range(1<<m): k=bin(s).count('1'); c[k]+=u**(6*k-2*sum((s>>i&1)&(s>>j&1) for i,j in E))
    z=rng.uniform(0,1,200)**.3*np.exp(2j*np.pi*rng.uniform(0,1,200)); r=np.abs(np.polyval(c,z)/np.polyval(c[::-1],z)); worst=max(worst,r.max()); w=np.exp(2j*np.pi*rng.uniform(0,1,50)); dev=max(dev,np.abs(np.abs(np.polyval(c,w)/np.polyval(c[::-1],w))-1).max())
print('largest modulus inside: %.6f, largest deviation from 1 on the circle: %.1g'%(worst,dev))

head('8. error of a finite box in a field: |f_B - f_B\'| <= (2/L) z^L/(1-z)')
for K in (0.1,KC,0.3):
    A3=ring(3,K); A3=A3/A3[0]; A6=ring(6,K); A6=A6/A6[0]; c=c_values(K)
    for h in (0.25,0.5,1.0):
        z=math.exp(-2*h); f3=math.log(np.polyval(A3[::-1],z))/27; f6=math.log(np.polyval(A6[::-1],z))/54; f=-sum(c[n]*z**n/n for n in range(1,14)); t=z**14/14/(1-z)
        print('K=%.4f h=%.2f  3x3x3: %.7f 3x3x6: %.7f infinite: %.7f +- %.1g   limit for the difference: %.2g'%(K,h,f3,f6,f,t,(2/3)*z**3/(1-z)))
print('magnetization per atom of the infinite magnet at K_c:',[(h,'%.6f +- %.1g'%(1+2*sum(c_values(KC)[n]*math.exp(-2*h*n) for n in range(1,14)),2*math.exp(-28*h)/(1-math.exp(-2*h)))) for h in (0.3,0.4,0.5,0.7,1.0)])

head('8b. two boxes with the same shortest side: difference of F and its limit 2 rho/L')
def share(a,al): z=zeros_from((a+a[::-1])/2); f=np.concatenate([z[z<np.pi-1e-9],z[z<np.pi-1e-9],z[z>=np.pi-1e-9]]); return np.mean(f<=al)
for K,A,B,L,nm in ((KC,ring(3,KC),ring(4,KC),3,'3x3x3 and 3x3x4'),(0.3,ring(3,.3),ring(12,.3),3,'3x3x3 and 3x3x12')):
    c=c_values(K)[:L]; al=np.radians(np.arange(3,178,1.0)); d=[abs(share(A,x)-share(B,x)) for x in al]; w=[2*rho(c,x)/L for x in al]
    print(nm,'K=%.4f'%K,'largest difference %.4f, smallest limit %.4f, holds everywhere: %s'%(max(d),min(w),all(p<=q for p,q in zip(d,w))))

head('9. constants of the low-temperature theorem')
known=[1,0,0,-2,0,-12,14,-90,192,-792,2148,-7716,23262,-79512,252054,-846628,2753520,-9205800,30371124]
print('magnetization series equal to the list in the package of 27 December (from the literature):',[ms.get(e,0) for e in range(19)]==known)
# check of the contour counts with the low-temperature series of the free energy at h=0: x^3+3x^5-7/2x^6+15x^7-33x^8 (x=u^2)
F0={}
for n in range(1,NM+1):
    for e,v in CN[n].items(): F0[e]=F0.get(e,0)+Fr(-v,n)
nbr=[(x,y,z) for x in (-1,0,1) for y in (-1,0,1) for z in (-1,0,1) if abs(x)+abs(y)+abs(z)<=2]; dom=len(set(nbr)|{(x+1,y,z) for x,y,z in nbr})
print('free energy orders 3..8:',[str(F0.get(e,0)) for e in range(3,9)],' from contours:',[lowT.C[6],0,lowT.C[10],str(lowT.C[12]-Fr(len(nbr),2)),lowT.C[14],lowT.C[16]-3*dom])
print('contours per atom C_b',lowT.C); print('p1=%.6f G=%.6f A=%.6f'%(lowT.p1,lowT.G,lowT.A))
print('4 S(u1 e^a)=%.5f <= a=%.2f for u1=%.3f, that is K >= %.4f'%(4*lowT.total(u1*math.exp(a0)),a0,u1,-math.log(u1)/2))
for K in (0.75,0.8,0.9,1.0,1.2):
    u=math.exp(-2*K); eps=(3/36)*(a0/4)*(u/u1)**36
    print('K=%.2f'%K,'eps=%.2g'%eps,' total error of N Phi:',' '.join('L=%d: %.2g'%(L,2*3*a0*L**2/8*(u/u1)**(4*L)+math.pi*math.expm1(3*L*L/4*lowT.A*(lowT.G*u*math.exp(a0))**(4*L)/(1-lowT.G*u*math.exp(a0)))+2*L**3*eps) for L in (4,6,8,10,16,32)))

head('10. the tables of the paper, rounded outwards')
fl=lambda v,d: math.floor(v*10**d)/10**d; ce=lambda v,d: math.ceil(v*10**d)/10**d
print('Table 1 (30,60,90,120,150 degrees)')
for K in (0.1,0.2,KC,0.25,0.4):
    c=c_values(K); w=[window(c,np.radians(al)) for al in (30,60,90,120,150)]; print('%.4f '%K,'  '.join('%.3f--%.3f'%(max(0,fl(a,3)),ce(b,3)) for a,b,_ in w),'  widths %.3f..%.3f'%(min(b-a for a,b,_ in w),max(b-a for a,b,_ in w)))
print('Table 2')
for K in (0.05,0.1,0.15,0.18,0.2,KC): c=c_values(K); print('%.4f  %.2f  %.2f  n=2: %.2f'%(K,fl(peters_regts(K),2),ce(edge(c)[0],2),ce(edge(c[:3])[0],2)))
print('Table 3')
for K in (0.8,0.9,1.0,1.2):
    u=math.exp(-2*K); eps=(a0/48)*(u/u1)**36; r=lowT.G*u*math.exp(a0); row=[]
    for L in (4,6,10,16,32):
        N=L**3; D_=3*N/(4*L)*lowT.A*r**(4*L)/(1-r); assert D_<math.log(2); v=3*a0*N/(4*L)*(u/u1)**(4*L)+math.pi*math.expm1(D_)+2*N*eps; e=math.floor(math.log10(v)); row.append('%.1fe%d'%(ce(v/10**e,1),e))
    print('%.3f %.1f '%(KC/K,K),'  '.join(row))
c=c_values(-math.log(u1)/2); print('slope of Phi_13 at K=0.7415: at least %.6f'%(1-2*sum(abs(c[1:]))))
