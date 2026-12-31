"""Independent check of a random sample of the walk certificate (numpy only, no code shared with verify.cpp).
Piece '135c': the cube of 27 sites and on each face a cap of two layers of 3x3 sites; the caps touch the cube only at the middle five sites of the face.
usage: python3 sample.py certificate K number seed"""
import sys, math, itertools, numpy as np
K=float(sys.argv[2]); ns=int(sys.argv[3]); rng=np.random.default_rng(int(sys.argv[4])); t=math.tanh(K); SP=31; RR=15
f=open(sys.argv[1],'rb'); n,m=np.fromfile(f,'<u8',2); n=int(n); m=int(m)
off=np.fromfile(f,'<u8',n+1).astype(np.int64); sites=np.fromfile(f,'<u2',m); age=np.fromfile(f,'u1',m); to=np.fromfile(f,'<i4',6*n).reshape(n,6); V=np.fromfile(f,'<f8',n)
def pts(i):
    s=sites[off[i]:off[i+1]].astype(int); return [(x//(SP*SP)-RR,(x//SP)%SP-RR,x%SP-RR) for x in s]
DIR=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
SYM=[(p,s) for p in itertools.permutations(range(3)) for s in itertools.product((1,-1),repeat=3)]
img=lambda g,v:tuple(g[1][i]*v[g[0][i]] for i in range(3))
E=[p for p in itertools.product((-1,0,1),repeat=3) if sum(map(abs,p))==2]; C=[p for p in itertools.product((-1,0,1),repeat=3) if sum(map(abs,p))==3]
S12=1-2*((np.arange(4096)[:,None]>>np.arange(12))&1); S9=1-2*((np.arange(512)[:,None]>>np.arange(9))&1); UV=[(u,v) for u in (-1,0,1) for v in (-1,0,1)]
B9=[(i,j) for i in range(9) for j in range(i+1,9) if abs(UV[i][0]-UV[j][0])+abs(UV[i][1]-UV[j][1])==1]
def cap(d,D):
    """weight of a cap as a function of the five spins below it: centre first, then the four middle sites of the edges"""
    ax=[i for i in range(3) if DIR[d][i]][0]; sg=DIR[d][ax]; o=[i for i in range(3) if i!=ax]
    def site(h,uv): p=[0,0,0]; p[ax]=sg*h; p[o[0]],p[o[1]]=uv; return tuple(p)
    l2=[site(2,x) not in D for x in UV]; l3=[site(3,x) not in D for x in UV]
    inner=lambda l:np.exp(K*sum((S9[:,i]*S9[:,j] for i,j in B9 if l[i] and l[j]),np.zeros(512)))
    up=np.exp(K*sum((np.outer(S9[:,i],S9[:,i]) for i in range(9) if l2[i] and l3[i]),np.zeros((512,512))))@inner(l3)
    w=inner(l2)*up; cross=[4,1,3,5,7]; below=[site(1,UV[i]) for i in cross]; T=np.empty(32)
    for b in range(32):
        T[b]=(w*np.exp(K*sum((S9[:,i]*(1-2*(b>>k&1)) for k,i in enumerate(cross) if l2[i] and below[k] not in D),np.zeros(512)))).sum()
    return T,below
def values(D):
    W=np.ones((64,4096)); 
    for c in C:
        if c in D: continue
        h=np.zeros(4096)
        for k,e in enumerate(E):
            if e not in D and sum(abs(c[i]-e[i]) for i in range(3))==1: h=h+S12[:,k]
        W*=2*np.cosh(K*h)
    for d in range(6):
        T,below=cap(d,D); ei=[E.index(x) for x in below[1:]]; low=sum(((np.arange(4096)>>k)&1)<<(j+1) for j,k in enumerate(ei)); h=sum((S12[:,k] for k in ei if E[k] not in D),np.zeros(4096)) if below[0] not in D else np.zeros(4096)
        for s in (0,1): W[(np.arange(64)>>d&1)==s]*=T[low|s]*np.exp(K*(1-2*s)*h)
    w=W.sum(1); sg=1-2*((np.arange(64)[:,None]>>np.arange(6))&1)
    return lambda A:float((w*np.prod(sg[:,list(A)],axis=1)).sum()/w.sum()) if len(A) else 1.
def zhat():
    """upper bound of the even sum: piece of 153 sites with all bonds, no site removed, everything outside at +1; sites are summed one after the other"""
    P=[p for p in itertools.product(range(-4,5),repeat=3) if any(p) and (sum(map(abs,p))<=4 or (sum(x*x for x in p)==11 and max(map(abs,p))==3))]; assert len(P)==152
    ix={p:i for i,p in enumerate(P)}; add=lambda p,d:tuple(p[k]+DIR[d][k] for k in range(3)); T=[]; keep=[ix[d] for d in DIR]; b2=np.exp(K*np.array([[1.,-1],[-1,1]]))
    for p in P:
        out=sum(1 for d in range(6) if any(add(p,d)) and add(p,d) not in ix); T.append(((ix[p],),np.exp(K*out*np.array([1.,-1]))))
        for d in (0,2,4):
            q=add(p,d)
            if q in ix: T.append((tuple(sorted((ix[p],ix[q]))),b2 if ix[p]<ix[q] else b2.T))
    def join(L):
        v=sorted(set(x for t in L for x in t[0])); r=1.
        for vs,a in L: r=r*a.reshape([2 if x in vs else 1 for x in v])
        return v,r
    left=[i for i in range(152) if i not in keep]; big=0
    while left:
        deg=lambda i:len(set(x for t in T if i in t[0] for x in t[0])); i=min(left,key=deg); left.remove(i); v,r=join([t for t in T if i in t[0]]); big=max(big,len(v)); r=r.sum(v.index(i)); T=[t for t in T if i not in t[0]]+[(tuple(x for x in v if x!=i),r/r.max())]
    v,r=join(T); w=np.moveaxis(r,[v.index(k) for k in keep],range(6)); w=w/w.sum(); sg=np.array([1.,-1])
    def cor(A):
        x=w
        for d in A: x=x*sg.reshape([2 if e==d else 1 for e in range(6)])
        return float(x.sum())
    c={A:cor(A) for k in (0,2,4,6) for A in itertools.combinations(range(6),k)}
    return (lambda R:sum(t**len(A)*x for A,x in c.items() if set(A)<=set(R))),big
ZHAT,big=zhat(); print('upper bound of the even sum, six neighbours: %.9f (largest table 2^%d)'%(ZHAT(range(6)),big))
bad=0; worst=0; higher=0
for i in rng.integers(0,n,ns):
    D=set(pts(i)); R=[d for d in range(6) if DIR[d] not in D]; cor=values(D); Z=lambda B:sum(t**len(e)*cor(e) for k in range(0,len(B)+1,2) for e in itertools.combinations(B,k)); ZR=Z(R)
    tot=0; v={}
    for d in R:
        j=to[i,d]; v[d]=V[j]; F={tuple(x[k]-DIR[d][k] for k in range(3)) for x in D|{(0,0,0)}}; T=pts(j)
        if not any(all(img(g,x) in F for x in T) for g in SYM): bad+=1
        tot+=t*Z([x for x in R if x!=d])/ZR*v[d]
    zup=ZHAT(R)
    tot-=2*t**3/zup*sum(max(cor((b,c))*cor((b,d))*v[b],cor((b,c))*cor((c,d))*v[c],cor((b,d))*cor((c,d))*v[d]) for b,c,d in itertools.combinations(R,3))
    q=tot/V[i]; worst=max(worst,q); higher+=q>=1
print('%d random sets of %d: steps not contained %d, largest ratio %.7f, sets with ratio >= 1: %d'%(ns,n,bad,worst,higher))
