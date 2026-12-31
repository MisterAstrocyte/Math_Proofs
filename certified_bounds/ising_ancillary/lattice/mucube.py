"""The cubic lattice on a closed surface (Coxeter and Petrie's mucube {4,6|4}): all atoms, all bonds, half of the squares.
Every signed sum over closed loops with signs (-1)^q, q a quadratic form on H_1(surface; F2), is one Pfaffian; the Arf sum over all q gives the magnet."""
import itertools, random, math, os, subprocess, sys
import numpy as np
W=os.path.join(os.path.dirname(os.path.abspath(__file__)),'')
ORDER=[(0,1),(1,-1),(2,1),(0,-1),(1,1),(2,-1)]      # +x,-y,+z,-x,+y,-z around an atom with all coordinates odd
class Mu:
    def __init__(s,L):
        """periodic box L=(a,b,c), all even; a side of 2 has double bonds"""
        s.L=L; s.V=[v for v in itertools.product(*map(range,L))]; s.vi={v:i for i,v in enumerate(s.V)}; s.N=len(s.V)
        s.E=[(v,d) for v in s.V for d in range(3)]; s.ei={e:i for i,e in enumerate(s.E)}; s.nE=len(s.E)      # bond from v to v+d ; half-edges: 2e at v, 2e+1 at v+d
        # cyclic order on the surface: the sign pattern flips with the parity of each coordinate
        s.pos={}                                   # half-edge -> (atom, place)
        s.at=[[None]*6 for _ in s.V]
        for i,v in enumerate(s.V):
            rev=sum(x%2==0 for x in v)%2                 # a mirror image turns the sense of rotation: run backwards there
            for p,(d,sg) in enumerate(ORDER[::-1] if rev else ORDER):
                g=sg if v[d]%2 else -sg
                h=2*s.ei[(v,d)] if g>0 else 2*s.ei[(s.sh(v,d,-1),d)]+1
                s.at[i][p]=h; s.pos[h]=(i,p)
        assert len(s.pos)==2*s.nE
        # squares: S on the surface, A and B the others (cross sections of the two labyrinths)
        s.sq={'S':[],'A':[],'B':[]}
        for v in s.V:
            for d in range(3):
                a,b=[q for q in range(3) if q!=d]; c1=v; c0=s.sh(v,d,-1)           # the two cubes that share the square at v perpendicular to d
                n1,n0=(sum(x%2 for x in c) for c in (c1,c0)); k={n0,n1}
                q=[s.ei[(v,a)],s.ei[(s.sh(v,a,1),b)],s.ei[(s.sh(v,b,1),a)],s.ei[(v,b)]]
                s.sq['S' if k=={1,2} else 'A' if k=={0,1} else 'B'].append(q)
        s.nF=len(s.sq['S']); s.g=(2-(s.N-s.nE+s.nF))//2
        # every bond lies in exactly two surface squares, and they are neighbours in the cyclic order
        cnt=np.zeros(s.nE,int)
        for q in s.sq['S']:
            for e in q: cnt[e]+=1
        assert (cnt==2).all()
        for q in s.sq['S']:
            for i in range(4):
                e,f=q[i],q[(i+1)%4]; ok=False
                for h in (2*e,2*e+1):
                    for k in (2*f,2*f+1):
                        if s.pos[h][0]==s.pos[k][0] and (s.pos[h][1]-s.pos[k][1])%6 in (1,5): ok=True
                assert ok
    def sh(s,v,d,k): w=list(v); w[d]=(w[d]+k)%s.L[d]; return tuple(w)
    def q0(s,S):
        """sign bit of the set S of bonds (every atom touched an even number of times): Pfaffian of the ordering matrix, without extra signs"""
        S=sorted(S); hs=[h for e in S for h in (2*e,2*e+1)]; key=[s.pos[h] for h in hs]; o=sorted(range(len(hs)),key=lambda i:key[i]); p=o; seen=[False]*len(p); par=0
        for i in range(len(p)):
            if not seen[i]:
                j=i; n=0
                while not seen[j]: seen[j]=True; j=p[j]; n+=1
                par^=(n-1)&1
        return par
def solve2(A,b):
    """one solution and a basis of the kernel of A x = b over F2; rows as python ints, b list"""
    n=A['n']; R=[(r|(int(y)<<n)) for r,y in zip(A['rows'],b)]; piv=[]; rk=0
    for c in range(n):
        k=next((i for i in range(rk,len(R)) if R[i]>>c&1),None)
        if k is None: continue
        R[rk],R[k]=R[k],R[rk]
        for i in range(len(R)):
            if i!=rk and R[i]>>c&1: R[i]^=R[rk]
        piv.append(c); rk+=1
    assert all(R[i]==0 or i<rk for i in range(len(R))), 'no solution'
    x=0
    for i,c in enumerate(piv):
        if R[i]>>n&1: x|=1<<c
    return x,piv,R[:rk]
def bits(S): return sum(1<<e for e in S)
def setof(x): 
    o=[];i=0
    while x: 
        if x&1: o.append(i)
        x>>=1; i+=1
    return o
def homology(M):
    """base signs u0 (all surface squares +), symplectic basis of H_1 with its q-values, dual cocycles"""
    f=[bits(q) for q in M.sq['S']]; u0,_,_=solve2(dict(n=M.nE,rows=f),[M.q0(q) for q in M.sq['S']])
    q=lambda c: (M.q0(setof(c))^(bin(c&u0).count('1')&1))
    assert all(q(x)==0 for x in f)
    # cycles from a spanning tree
    par={0:None}; st=[0]; adj=[[] for _ in M.V]
    for e,(v,d) in enumerate(M.E): a,b=M.vi[v],M.vi[M.sh(v,d,1)]; adj[a].append((b,e)); adj[b].append((a,e))
    path={0:0}
    while st:
        v=st.pop()
        for w,e in adj[v]:
            if w not in path: path[w]=path[v]^(1<<e); st.append(w)
    cyc=[]
    for e,(v,d) in enumerate(M.E):
        a,b=M.vi[v],M.vi[M.sh(v,d,1)]; c=path[a]^path[b]^(1<<e)
        if c: cyc.append(c)
    # quotient by the squares
    red=[]
    def reduce(x):
        for p,r in red:
            if x>>p&1: x^=r
        return x
    def push(x):
        y=reduce(x)
        if not y: return False
        p=y.bit_length()-1
        for i,(pp,r) in enumerate(red):
            if r>>p&1: red[i]=(pp,r^y)
        red.append((p,y)); return True
    for x in f: push(x)
    H=[c for c in cyc if push(c)]; assert len(H)==2*M.g,(len(H),M.g)
    dot=lambda a,b: q(a^b)^q(a)^q(b)
    # the pairing must vanish on the squares
    rnd=random.Random(1)
    assert all(dot(rnd.choice(f),rnd.choice(cyc))==0 for _ in range(200))
    B=[]; H=list(H)
    while H:
        a=H.pop(0); k=next(i for i,b in enumerate(H) if dot(a,b)); b=H.pop(k); B.append((a,b))
        H=[c^(a if dot(c,b) else 0)^(b if dot(c,a) else 0) for c in H]
    base=[x for p in B for x in p]; assert len(base)==2*M.g
    rows=f+base; duals=[]
    for k in range(2*M.g): x,_,_=solve2(dict(n=M.nE,rows=rows),[0]*len(f)+[int(j==k) for j in range(2*M.g)]); duals.append(x)
    return u0,base,[q(c) for c in base],duals,q
def matrix(M,u,t,p):
    """J + C A C, order a1,b1,a2,b2.. ; its Pfaffian is the signed loop sum for the signs u"""
    n=2*M.nE; c=[0]*n
    for e in range(M.nE): c[2*e]=(t if not u>>e&1 else -t)%p; c[2*e+1]=1
    X=np.zeros((n,n),dtype=np.int64)
    for e in range(M.nE): X[2*e,2*e+1]=1; X[2*e+1,2*e]=p-1
    for hs in M.at:
        for i in range(6):
            for j in range(i+1,6): a,b=hs[i],hs[j]; v=c[a]*c[b]%p; X[a,b]=(X[a,b]+v)%p; X[b,a]=(X[b,a]-v)%p
    return X
def pf(X,p):
    X=[[int(v) for v in r] for r in X]; n=len(X); r=1
    for k in range(0,n,2):
        j=next((j for j in range(k+1,n) if X[k][j]%p),None)
        if j is None: return 0
        if j!=k+1:
            X[k+1],X[j]=X[j],X[k+1]
            for row in X: row[k+1],row[j]=row[j],row[k+1]
            r=-r
        d=X[k][k+1]; r=r*d%p; iv=pow(d,-1,p)
        for i in range(k+2,n):
            f=X[i][k]*iv%p; g=X[i][k+1]*iv%p
            if f or g:
                for l in range(k+2,n): X[i][l]=(X[i][l]+f*X[k+1][l]-g*X[k][l])%p       # skew elimination
    return r%p
