# Repeats the numbers of the paper "In a field, the Ising magnet in space obeys no algebraic differential equation
# in the temperature" (V. Dang, 28 December 2026).  Python 3, standard library only, about half a minute.
# Data: z24.txt, z27.txt (from boxes.c) and removed.txt (from remove.c); boxes.sh makes them again.
import os, itertools, random, math, cmath
from fractions import Fraction
from functools import lru_cache
HERE=os.path.dirname(os.path.abspath(__file__))
def load(fn):
    Z={}
    for l in open(os.path.join(HERE,fn)):
        w=l.split()
        if w[0]=='box': key=tuple(sorted(map(int,w[1:]))); D={}
        elif w[0]=='end':
            assert key not in Z or Z[key]==D; Z[key]=D
        else: D[int(w[0]),int(w[1])]=int(w[2])
    return Z

print("1. Low-temperature series with field, cubic lattice, orders u^1..u^24, exact (finite lattice method)")
Z=load('z24.txt'); K=24
def bykn(D):
    P=[{} for _ in range(K+1)]
    for (k,n),c in D.items(): P[k][n]=c
    return P
def theta_log(D):            # coefficients of u d/du ln Z : k*Z_k = sum_i T_i Z_{k-i}
    P=bykn(D); assert P[0]=={0:1}; T=[{} for _ in range(K+1)]
    for k in range(1,K+1):
        t={n:k*c for n,c in P[k].items()}
        for i in range(1,k):
            for n1,c1 in T[i].items():
                for n2,c2 in P[k-i].items(): t[n1+n2]=t.get(n1+n2,0)-c1*c2
        T[k]={n:c for n,c in t.items() if c}
    return T
smax=(K+3)//2
shapes=[s for s in itertools.product(range(1,smax),repeat=3) if sum(s)<=smax]
TL={}
for s in set(tuple(sorted(s)) for s in shapes): TL[s]=theta_log(Z[s])
W={}
def getW(s):                 # part of ln Z whose clusters have exactly the bounding box s
    s=tuple(sorted(s))
    if s in W: return W[s]
    T=[dict(d) for d in TL[s]]
    for r in itertools.product(*[range(1,x+1) for x in s]):
        if r==s: continue
        mult=math.prod(x-y+1 for x,y in zip(s,r)); w=getW(r)
        for k in range(1,K+1):
            for n,c in w[k].items(): T[k][n]=T[k].get(n,0)-mult*c
    W[s]=[{n:c for n,c in d.items() if c} for d in T]; return W[s]
T=[{} for _ in range(K+1)]
for s in shapes:
    w=getW(s)
    # a cluster with bounding box s has order at least 2(a+b+c)-3
    assert all(not w[k] for k in range(1,min(K,2*sum(s)-4)+1)), s
    for k in range(1,K+1):
        for n,c in w[k].items(): T[k][n]=T[k].get(n,0)+c
T=[{n:c for n,c in d.items() if c} for d in T]       # T[k] = k L_k(y), whole numbers
for k in (3,5,6,7,8,9,10,11,12): print("   k L_k, k=%2d:"%k, dict(sorted(T[k].items())))
lam=[1]+[0]*K                                        # Lambda(u,1) = exp(L(u,1))
t1=[0]+[sum(T[k].values()) for k in range(1,K+1)]
for k in range(1,K+1):
    x=sum(t1[i]*lam[k-i] for i in range(1,k+1)); assert x%k==0; lam[k]=x//k
OEIS=[1,0,0,1,0,3,-3,15,-30,101,-261,807,-2308,7065,-21171,65337,-200934,627249,-1962034,6192066,-19610346,62482527,-199807110,641837193,-2068695927]
print("   Lambda(u,1) agrees with OEIS A002891 up to u^24:", lam==OEIS)
Lam=[{0:1}]+[None]*K                                 # Lambda(u,y): whole numbers?
for k in range(1,K+1):
    d={}
    for i in range(1,k+1):
        for n1,c1 in T[i].items():
            for n2,c2 in Lam[k-i].items(): d[n1+n2]=d.get(n1+n2,0)+c1*c2
    assert all(c%k==0 for c in d.values()); Lam[k]={n:c//k for n,c in d.items() if c}
print("   Lambda(u,y) has whole coefficients up to u^24: True;  Lambda_12(y) =",dict(sorted(Lam[12].items())))
deg=[max(T[k],default=0) for k in range(K+1)]
print("   degree of L_k in y, k=1..24:",deg[1:])
assert all(3*Fraction(1)*d**2*9<=k**3 for k,d in enumerate(deg))   # d <= (k/3)^(3/2)
print("   degree <= (k/3)^(3/2) for all k:",True)

print("2. MacMahon numbers")
def series_mul(a,b,N): 
    c=[0]*(N+1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b[:N+1-i]): c[i+j]+=x*y
    return c
N=12; M=[1]+[0]*N
for n in range(1,N+1):
    for _ in range(n):
        for i in range(n,N+1): M[i]+=M[i-n]
M8=[1]+[0]*N
for _ in range(8): M8=series_mul(M8,M,N)
print("   plane partitions M:",M); print("   M^8:",M8)
print("   cube of side 2: coefficients of y^8, y^7 in L_12:",[Fraction(T[12].get(n,0),12) for n in (8,7)]," expected 1, 8")

print("3. Cube of side 3 (order 27): all sets, not only sets inside the cube")
@lru_cache(None)
def h2(a): return math.isqrt(4*a-1)+1                # smallest half-perimeter of a plane set of a squares = ceil(2 sqrt a)
def kmin(c,n):                                       # lower bound of k for a set of n cells with exactly c non-empty layers
    best=10**9
    for al in range(1,n+1):
        INF=10**9; dp=[INF]*(n+1); dp[0]=0
        for _ in range(c):
            nd=[INF]*(n+1)
            for i in range(n+1):
                if dp[i]<INF:
                    for a in range(1,min(al,n-i)+1): nd[i+a]=min(nd[i+a],dp[i]+h2(a))
            dp=nd
        best=min(best,al+dp[n])
    return best
lb={n:[kmin(c,n) for c in (5,6,7)] for n in (24,25,26,27)}
print("   least k with 5, 6, 7 layers and n cells:",lb)
assert all(min(v)>27 for v in lb.values())
ZZ=load('z27.txt')
def cnt(s): return {n:c for (k,n),c in ZZ[tuple(sorted(s))].items() if k==27}
B={}
def exact(s):                                        # sets whose bounding box is exactly s
    s=tuple(sorted(s))
    if s in B: return B[s]
    d=dict(cnt(s))
    for r in itertools.product(*[range(1,x+1) for x in s]):
        if r!=s:
            mult=math.prod(x-y+1 for x,y in zip(s,r))
            for n,c in exact(r).items(): d[n]=d.get(n,0)-mult*c
    B[s]=d; return d
tot={}
for s in itertools.product(range(1,5),repeat=3):
    for n,c in exact(s).items(): tot[n]=tot.get(n,0)+c
print("   number of sets (up to shifts) with 27 = k and n = 27,26,25,24,23 cells:",[tot.get(n,0) for n in (27,26,25,24,23)], "(n=23 only for boxes up to 4)")
print("   M^8 begins                                                     :",M8[:5])

print("4. Remove j cells from the cube of side m, half-surface unchanged (Proposition 5; data from remove.c)")
def khalf(A):
    A=set(A); return 3*len(A)-sum(((x+1,y,z) in A)+((x,y+1,z) in A)+((x,y,z+1) in A) for x,y,z in A)
def count_removed(m,j):                              # the same count in Python, for small cases
    cells=list(itertools.product(range(m),repeat=3)); cs=set(cells); full=3*m*m
    return sum(khalf(cs-set(R))==full for R in itertools.combinations(cells,j))
rem={}
for l in open(os.path.join(HERE,'removed.txt')): a=list(map(int,l.split())); rem[a[0],a[1]]=a[2]
for m in range(2,7): print("   m=%d:"%m,[rem[m,j] for j in range(0,m+1) if (m,j) in rem],"  M^8:",M8[:m+1])
assert all(rem[m,j]==M8[j] for m,j in rem if j<m)
assert all(rem[m,m]==M8[m]-12*(m+1) for m in (2,3,4,5))
assert all(count_removed(m,j)==rem[m,j] for m,j in ((2,0),(2,1),(2,2),(3,1),(3,2),(4,1),(4,2)))
print("   equal to M^8 for all j <= m-1; at j = m the number is M^8 - 12(m+1): two corners swallow an edge.  True")
print("   all sets for m=3, j=0..3:",[tot[27-j] for j in range(4)],"  coefficients of L_12 at y^8, y^7, y^6:",[Fraction(T[12][n],12).numerator for n in (8,7,6)])

print("4b. Lemma 4 (layers): most cells with at least m+1 nonempty layers and k <= 3 m^2, exact optimum of the bound in the proof")
def best_layers(m):
    top=0; arg=None; g=lambda h:h*h//4
    for P in range(1,3*m*m+1):
        S=3*m*m-P; H=min(S,max(2,math.isqrt(4*P-1)+1)); val=[(h,min(P,g(h))) for h in range(2,H+1)]; NEG=-10**9
        dp=[[NEG]*(S+1) for _ in range(m+2)]
        for b in range(S+1): dp[0][b]=0
        for b in range(S+1):
            for l in range(1,m+2):
                x=NEG
                for h,v in val:
                    if h>b: break
                    y=dp[l-1][b-h]
                    if l==m+1: y=max(y,dp[l][b-h])
                    if y>NEG and y+v>x: x=y+v
                dp[l][b]=x
        if dp[m+1][S]>top: top=dp[m+1][S]; arg=P
    return top,arg
for m in range(2,11):
    b=best_layers(m); assert b[0]==m**3-m; print("   m=%2d: %4d = m^3-m, reached with the shadow %d = m(m-1)"%(m,b[0],b[1]))

print("5. Inequalities of the proof on random sets and random clusters")
rng=random.Random(1)
def lines(A):
    tot=0;p=[0,0,0]
    for i in range(3):
        D={}
        for c in A: D.setdefault(tuple(c[l] for l in range(3) if l!=i),[]).append(c[i])
        p[i]=len(D)
        for v in D.values():
            v.sort(); tot+=1+sum(b-a>1 for a,b in zip(v,v[1:]))
    return tot,p
bad=0
for _ in range(3000):
    q=rng.random(); s=[rng.randint(1,5) for _ in range(3)]
    A=[c for c in itertools.product(*map(range,s)) if rng.random()<q]
    if not A: continue
    t,p=lines(A); k=khalf(A); n=len(A)
    bad+= not(t==k and k>=sum(p) and n*n<=p[0]*p[1]*p[2] and 27*n*n<=sum(p)**3)
print("   k = number of intervals on all lines, k >= p1+p2+p3 >= 3 n^(2/3), Loomis-Whitney: violations",bad,"of 3000")
bad=0
for _ in range(200000):
    m=rng.randint(1,60); tot=3*m*m; ks=[]
    while tot>=3 and rng.random()<.9:
        k=rng.randint(3,tot); ks.append(k); tot-=k
    if tot>0: ks.append(tot)
    ks.sort(reverse=True); K2=sum(ks[1:]); n=[(k/3)**1.5 for k in ks]; j=m**3-sum(n)
    bad+= not(j>=m*K2/6-1e-6 and sum(n[1:])<=2*j+1e-6 and m**3-n[0]<=3*j+1e-6)
print("   j >= m K2/6, sum_{i>=2} |A_i| <= 2j, m^3-|A_1| <= 3j: violations",bad,"of 200000")
print("6. The field with e^{-2H} = 1/phi (golden ratio), H = %.6f; the other root of y^2+y-1 is -phi"%(0.5*math.log((1+5**.5)/2)))
phi=(1+5**.5)/2
def ev(k,y): return sum(c*y**n for n,c in T[k].items())/k
for k in (3,6,9,12,15,18,21,24): print("   k=%2d  L_k(1/phi) = %14.6g   L_k(-phi) = %14.6g   degree %d"%(k,ev(k,1/phi),ev(k,-phi),deg[k]))
print("   ratio L_12(-phi)/phi^8 = %.2f;  M(-1/phi)^8 = %.6f"%(ev(12,-phi)/phi**8,math.prod((1-(-1/phi)**n)**(-n) for n in range(1,400))**8))
r=0.5436890126920764; b=[complex(-0.7718445063460382,s*1.1151425080399373) for s in (1,-1)]
print("   root sqrt(2)-1: H = %.6f, other root %.6f"%(-0.5*math.log(2**.5-1),-1-2**.5))
print("   second example y^3+y^2+y-1: roots %.6f and %.6f +- %.6f i, |.| = %.6f; H = %.6f"%(r,b[0].real,b[0].imag,abs(b[0]),-0.5*math.log(r)),
      " residual %.1e"%max(abs(z**3+z*z+z-1) for z in [r]+b))

print("7. The structure used in Lemma 7, tested on 400 random damaged boxes")
def ideal(rng,size):
    I=set()
    while len(I)<size:
        cand=[c for c in itertools.product(range(1,size+1),repeat=3) if c not in I and all(c[i]==1 or tuple(c[l]-(l==i) for l in range(3)) in I for i in range(3))]
        I.add(rng.choice(cand))
    return I
def test(rng):
    b=[rng.randint(6,9) for _ in range(3)]
    Bs=[sorted(rng.sample(range(1,b[i]+3),b[i])) if rng.random()<.5 else list(range(1,b[i]+1)) for i in range(3)]
    R=set(itertools.product(*Bs)); A=set(R)
    for sg in itertools.product((0,1),repeat=3):
        for c in ideal(rng,rng.randint(0,5)):
            if all(c[i]<=b[i] for i in range(3)): A.discard(tuple(Bs[i][c[i]-1] if sg[i]==0 else Bs[i][-c[i]] for i in range(3)))
    for _ in range(rng.randint(0,6)): A.discard(rng.choice(sorted(R)))
    if rng.random()<.5:
        i=rng.randrange(3); c=rng.choice(sorted(R)); A-={x for x in R if all(x[l]==c[l] for l in range(3) if l!=i)}
    for _ in range(rng.randint(0,4)): A.add(tuple(rng.randint(-1,11) for _ in range(3)))
    def line(i,c): return (i,)+tuple(c[l] for l in range(3) if l!=i)
    cont={}
    for c in A|R:
        for i in range(3): cont.setdefault(line(i,c),[]).append(c)
    bad=set(); runs={}
    for L,cs in cont.items():
        i=L[0]; v=sorted(c[i] for c in cs if c in A); io=(1+sum(y-x>1 for x,y in zip(v,v[1:]))) if v else 0; runs[L]=io
        inR=sum(c in R for c in cs); miss=sum(c in R and c not in A for c in cs)
        if inR==0 or io!=1 or 2*miss>=b[i]: bad.add(L)
    X={c for c in A|R if any(line(i,c) in bad for i in range(3))}
    assert all(c in X for c in A-R)                                  # cells outside the box lie on bad lines
    mid=[(b[i]+1)//2 for i in range(3)]; pos=[{x:t+1 for t,x in enumerate(Bs[i])} for i in range(3)]
    for c in R-A:
        if c not in X: assert all(pos[i][c[i]]!=mid[i] for i in range(3))
    for sg in itertools.product((0,1),repeat=3):
        top=[mid[i]-1 if sg[i]==0 else b[i]-mid[i] for i in range(3)]
        cell=lambda c:tuple(Bs[i][c[i]-1] if sg[i]==0 else Bs[i][-c[i]] for i in range(3))
        grid=list(itertools.product(*[range(1,t+1) for t in top]))
        H={c for c in grid if cell(c) not in A}; XX={c for c in grid if cell(c) in X}
        dn=lambda c,i:tuple(c[l]-(l==i) for l in range(3))
        assert all(c[i]==1 or dn(c,i) in H for c in H-XX for i in range(3))
        Q=[set() for _ in range(3)]
        for c in grid:
            for i in range(3):
                if line(i,cell(c)) in bad:
                    for l in range(3):
                        if l!=i: Q[l].add(c[l])
        def piece(i,x):
            if x in Q[i]: return ('p',x)
            return ('g',sum(q<x for q in Q[i]))
        P={}
        for c in grid: P.setdefault(tuple(piece(i,c[i]) for i in range(3)),[]).append(c)
        for cs in P.values():
            z=[c in XX for c in cs]; assert all(z) or not any(z)
            if not any(z):
                S=set(cs); assert all((dn(c,i) not in S) or (dn(c,i) in H) for c in cs if c in H for i in range(3))
        tau={}
        for c1 in range(1,top[0]+1):
            for c2 in range(1,top[1]+1):
                col=[(c1,c2,z) for z in range(1,top[2]+1)]
                if col and line(2,cell(col[0])) not in bad:
                    t=sum(c in H for c in col); assert all((c in H)==(c[2]<=t) for c in col); tau[c1,c2]=t
        for (c1,c2),t in tau.items():
            if (c1-1,c2) in tau and t>tau[c1-1,c2]:
                c=(c1,c2,t); assert line(0,cell(c)) in bad and c in H and (c1-1,c2,t) not in H
    return len(bad)
rng=random.Random(5); nb=[test(rng) for _ in range(400)]
print("   all statements hold; number of bad lines between",min(nb),"and",max(nb))
