import subprocess,itertools,time,random,sys
from mucube import *
P31=2**31-1
subprocess.run(['gcc','-O3','-march=native','-o',W+'arfsum',W+'arfsum.c'],check=True)
def tree_cotree(M):
    """cocycles with small common support: zero on a spanning tree, values on 2g left-over bonds free, the rest fixed by the surface squares"""
    ends=[(M.vi[v],M.vi[M.sh(v,d,1)]) for v,d in M.E]; par=list(range(M.N))
    def find(p,x):
        while p[x]!=x: p[x]=p[p[x]]; x=p[x]
        return x
    T=set()
    for e,(a,b) in enumerate(ends):
        x,y=find(par,a),find(par,b)
        if x!=y: par[x]=y; T.add(e)
    fa=[[] for _ in range(M.nE)]
    for i,s in enumerate(M.sq['S']):
        for e in s: fa[e].append(i)
    pr=list(range(M.nF)); C=set()
    for e in range(M.nE):
        if e in T: continue
        x,y=find(pr,fa[e][0]),find(pr,fa[e][1])
        if x!=y: pr[x]=y; C.add(e)
    X=[e for e in range(M.nE) if e not in T and e not in C]; assert len(X)==2*M.g
    adj=[[] for _ in range(M.nF)]
    for e in C: a,b=fa[e]; adj[a].append((b,e)); adj[b].append((a,e))
    path={0:0}; st=[0]
    while st:
        f=st.pop()
        for g,e in adj[f]:
            if g not in path: path[g]=path[f]^(1<<e); st.append(g)
    return [path[fa[e][0]]^path[fa[e][1]]^(1<<e) for e in X]
def inv_mod(A,p):
    n=len(A); A=[[int(x)%p for x in r]+[int(i==j) for j in range(n)] for i,r in enumerate(A)]
    for c in range(n):
        k=next(i for i in range(c,n) if A[i][c]); A[c],A[k]=A[k],A[c]; iv=pow(A[c][c],-1,p); A[c]=[x*iv%p for x in A[c]]
        for i in range(n):
            if i!=c and A[i][c]: f=A[i][c]; A[i]=[(x-f*y)%p for x,y in zip(A[i],A[c])]
    return [r[n:] for r in A]
def setup(M,t,p=P31):
    u0,base,qb,_,q=homology(M); co=tree_cotree(M); dotb=lambda x,y:bin(x&y).count('1')&1
    # change to the basis dual to (a1,b1,..): matrix of values of the cocycles on the basis, inverted over F2
    n=2*M.g; A=[[dotb(c,b) for b in base] for c in co]; I=[[int(i==j) for j in range(n)] for i in range(n)]
    for c in range(n):
        k=next(i for i in range(c,n) if A[i][c]); A[c],A[k]=A[k],A[c]; I[c],I[k]=I[k],I[c]
        for i in range(n):
            if i!=c and A[i][c]: A[i]=[x^y for x,y in zip(A[i],A[c])]; I[i]=[x^y for x,y in zip(I[i],I[c])]
    duals=[]
    for r in I:
        x=0
        for k,b in enumerate(r):
            if b: x^=co[k]
        duals.append(x)
    assert all(dotb(d,b)==(i==j) for i,d in enumerate(duals) for j,b in enumerate(base)) and all(dotb(d,bits(f))==0 for d in duals for f in M.sq['S'])
    Y=sorted({e for d in duals for e in setof(d)}); R=[e for e in range(M.nE) if e not in set(Y)]
    # Pf(J+CAC) with signs = prod(s) Pf(J_s + C0 A C0): only J carries the signs
    nn=2*M.nE; X=[[0]*nn for _ in range(nn)]; c=[t,1]*M.nE
    for hs in M.at:
        for i in range(6):
            for j in range(i+1,6): a,b=hs[i],hs[j]; v=c[a]*c[b]%p; X[a][b]=(X[a][b]+v)%p; X[b][a]=(X[b][a]-v)%p
    s0=[u0>>e&1 for e in range(M.nE)]; k0=0
    for e in R: w=p-1 if s0[e] else 1; k0^=s0[e]; X[2*e][2*e+1]=(X[2*e][2*e+1]+w)%p; X[2*e+1][2*e]=(X[2*e+1][2*e]-w)%p
    hY=[h for e in Y for h in (2*e,2*e+1)]; hR=[h for e in R for h in (2*e,2*e+1)]
    RR=[[X[a][b] for b in hR] for a in hR]; con=pf(RR,p) if hR else 1; Ri=inv_mod(RR,p); KR=[[X[a][b] for b in hR] for a in hY]; L=[[sum(x*y for x,y in zip(r,col))%p for col in zip(*Ri)] for r in KR]
    B=[[(X[hY[i]][hY[j]]+sum(x*KR[j][k] for k,x in enumerate(L[i]) if x))%p for j in range(len(hY))] for i in range(len(hY))]     # M_KK - M_KR M_RR^-1 M_RK , M_RK=-M_KR^T
    if k0: con=(-con)%p
    txt=f"{len(Y)} {n}\n"+'\n'.join(' '.join(map(str,r)) for r in B)+'\n'+' '.join(str(s0[e]) for e in Y)+'\n'+'\n'.join(' '.join(str(d>>e&1) for e in Y) for d in duals)+'\n'+' '.join(map(str,qb))+'\n'
    return txt,con,len(Y),n
def arf_sum(M,t,p=P31,parts=1):
    txt,con,m,n=setup(M,t,p); N=1<<n; pr=[]
    for k in range(parts):
        x=subprocess.Popen([W+'arfsum',str(N*k//parts),str(N*(k+1)//parts)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True); x.stdin.write(txt); x.stdin.close(); pr.append(x)
    s=0;odd=0
    for x in pr: a,b=x.stdout.read().split(); x.wait(); s+=int(a); odd+=int(b)
    return s*con%p*pow(pow(2,M.g,p),-1,p)%p,odd,m,N
def spin_sum(L,t,p=P31):
    """2^-N sum over all spins of prod(1+t s s') on the periodic box, layer by layer along the last side (the two others give at most 16 atoms)"""
    a,b,c=L; n=a*b; S=1<<n; idx=np.arange(S,dtype=np.int64); W0=np.ones(S,dtype=np.int64); pl,mi=(1+t)%p,(1-t)%p
    for x in range(a):
        for y in range(b):
            i=x+a*y
            for j in ((x+1)%a+a*y,x+a*((y+1)%b)):
                d=((idx>>i)^(idx>>j))&1; W0=W0*np.where(d==0,pl,mi)%p
    # layer to layer: product over the sites of [[pl,mi],[mi,pl]]; trace of (W T)^c, by powers acting on vectors is too big, so use cyclic structure: sum over the first layer
    def T(v):
        v=v.reshape([2]*n) if n<=16 else v
        for q in range(n): lo=v.take(0,axis=q); hi=v.take(1,axis=q); v=np.stack([(pl*lo+mi*hi)%p,(mi*lo+pl*hi)%p],axis=q)
        return v.reshape(-1)
    if c==2:                    # double bonds: sum_{s,s'} W(s) W(s') prod (1+t s s')^2
        p2,m2=pl*pl%p,mi*mi%p; v=W0.reshape([2]*n)
        for q in range(n): lo=v.take(0,axis=q); hi=v.take(1,axis=q); v=np.stack([(p2*lo+m2*hi)%p,(m2*lo+p2*hi)%p],axis=q)
        r=int(np.sum(W0*v.reshape(-1)%p)%p)
    else:
        r=0                     # trace of (diag(W0) T)^c, column by column (only small layers)
        for s in range(S):
            v=np.zeros(S,dtype=np.int64); v[s]=1
            for _ in range(c): v=T(v*W0%p)
            r=(r+int(v[s]))%p
    return r*pow(pow(2,a*b*c,p),-1,p)%p
