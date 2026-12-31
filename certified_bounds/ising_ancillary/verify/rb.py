"""Proof engine for the crossing equation of <ssss> in three dimensions.
H(z,zb)=v^ds G is symmetric under z->1-z. With z+zb=1+X, (z-zb)^2=Y the odd powers X^m Y^k (m odd, m+2k<=L) of H vanish.
A field (D,l) is a sum of layers n=0,1,2,... of terms s^E P_j, E=D+n, with coefficients >= 0 (radial expansion).
Layer trick: all layers with E<ES are summed exactly (balls); every term with E>=ES is >=0 because one polynomial P(E,j) is."""
import os, sys, time, json, pickle, math
from flint import arb, arb_series, arb_mat, fmpq, fmpq_poly, fmpq_mpoly_ctx, ctx, Ordering
W=os.path.join(os.path.dirname(os.path.abspath(__file__)),'')
ctx.cap=80      # python-flint cuts every series product at ctx.cap terms (10 by default)
def ser(c,K): return arb_series(c,K)
class Poly2:
    """g_k(E,J): coefficient of eta^k in (1-eta)^(E/2) P_j((1-eta)^(-1/2)), J=j(j+1); dictionary {(a,b):fmpq} for E^a J^b"""
    def __init__(s,kmax):
        s.kmax=kmax; K=kmax+1
        def mul(a,b):
            r={}
            for (i,j),x in a.items():
                for (k,l),y in b.items(): r[i+k,j+l]=r.get((i+k,j+l),fmpq(0))+x*y
            return {k:v for k,v in r.items() if v!=0}
        one={(0,0):fmpq(1)}
        # (1-eta)^(E/2)
        pw=[one]
        for k in range(1,K): pw.append(mul(pw[-1],{(1,0):-fmpq(1,2*k),(0,0):fmpq(k-1,k)}))
        # w=((1-eta)^(-1/2)-1)/2 = -t/2
        w=[fmpq(0)]*K; c=fmpq(1)
        for k in range(1,K): c=c*fmpq(2*k-1,2*k); w[k]=c/2
        leg=[{} for _ in range(K)]; wp=[fmpq(1)]+[fmpq(0)]*(K-1); cj=one
        for q in range(K):
            for k in range(K):
                if wp[k]!=0:
                    for e,x in cj.items(): leg[k][e]=leg[k].get(e,fmpq(0))+x*wp[k]
            wp=[sum((wp[i]*w[k-i] for i in range(k+1)),fmpq(0)) for k in range(K)]
            cj=mul(cj,{(0,1):fmpq(1,(q+1)**2),(0,0):-fmpq(q*(q+1),(q+1)**2)})
        s.g=[]
        for k in range(K):
            r={}
            for i in range(k+1):
                for e,x in mul(pw[i],leg[k-i]).items(): r[e]=r.get(e,fmpq(0))+x
            s.g.append({e:x for e,x in r.items() if x!=0})
def index(L): return [(m,k) for k in range(L//2+1) for m in range(L-2*k+1)]
def cell(L,l,lo,hi,ES,K,G):
    """Taylor coefficients of g_mk (all m+2k<=L) in (D-c) on [lo,hi]; last one is a ball that holds the rest. lo,hi fmpq"""
    c=(lo+hi)/2; w=(hi-lo)/2; nmax=max(0,math.ceil(float(fmpq(ES)-lo))-1)
    while lo+nmax+1<ES: nmax+=1
    ix=index(L); kmax=L//2; res=[]
    for ball in ((0,1) if hi>lo else (0,)):
        KK=K if not ball else K+1
        x0=arb(c) if not ball else arb(c)+arb(0,arb(w).abs_upper())
        D=ser([x0,arb(1)],KK); low=(l==0 and hi<=1); B={l:(D-fmpq(1,2)) if low else ser([arb(1)],KK)}; acc=[ser([arb(0)],KK) for _ in ix]
        for n in range(nmax+1):
            if n:
                E=D+(n-1); N={}
                for j in range(max(0,l-n),l+n+1):
                    if (j-l-n)%2: continue
                    if n==1 and j==l-1: N[j]=(D-(l+1))*arb(fmpq(l,4*(2*l+1))); continue
                    if low and n==2 and j==0: N[0]=D*(D-1)*(D-1)*arb(fmpq(1,96)); continue
                    s=ser([arb(0)],KK)
                    if j-1 in B and j>0: q=E+(j-1); s=s+q*q*B[j-1]*arb(fmpq(j,2*j-1))
                    if j+1 in B: q=E-(j+2); s=s+q*q*B[j+1]*arb(fmpq(j+1,2*j+3))
                    d0=2*n*x0+(n*n-3*n+j*(j+1)-l*(l+1)); assert d0>0,(l,n,j,float(c))
                    N[j]=s/(ser([2*d0,arb(4*n)],KK))
                B=N
            E=D+n; T=[ser([arb(0)],KK) for _ in range(kmax+1)]
            for j,b in B.items():
                J=j*(j+1); p=b
                for q in range(kmax+1):
                    T[q]=T[q]+p; p=p*J
            Ep=[ser([arb(1)],KK)]
            for q in range(kmax): Ep.append(Ep[-1]*E)
            i=0
            for k in range(kmax+1):
                U=ser([arb(0)],KK)
                for (a,b),x in G.g[k].items(): U=U+Ep[a]*T[b]*arb(x)
                for m in range(L-2*k+1):
                    acc[i]=acc[i]+U; U=U*(E-(2*k+m))/arb(m+1); i+=1
        if not ball: res=[[a[q] for q in range(K)] for a in acc]
        else:
            r=[a[K] for a in acc]
            for i in range(len(ix)): res[i].append(r[i])
    return res      # res[i][q], q<K exact Taylor, q=K remainder ball (if hi>lo)

def ex(x):
    a,b=x.mid().man_exp(); c,d=x.rad().man_exp(); return int(a),int(b),int(c),int(d)
def im(t):
    a,b,c,d=t; return arb(a)*arb(2)**b+arb(0,(arb(c)*arb(2)**d).abs_upper())
def grid(l,ES):
    """cells for spin l from its lowest dimension up to ES; narrow at the start"""
    lo=fmpq(1,2) if l==0 else fmpq(l+1); out=[]; x=lo
    while x<ES:
        d=float(x-lo); w=fmpq(1,16) if d<1 else fmpq(1,8) if d<6 else fmpq(1,4)
        out.append((x,min(x+w,fmpq(ES)))); x+=w
    return out
GG=None
def job(a):
    global GG
    L,l,lo,hi,ES,K,pr=a; ctx.prec=pr
    if GG is None or GG.kmax!=L//2: GG=Poly2(L//2)
    return l,lo,hi,[[ex(x) for x in c] for c in cell(L,l,fmpq(*lo),fmpq(*hi),ES,K,GG)]
def build(L,ES,K,pr=200):
    assert ctx.cap>K+2
    import multiprocessing as mp_
    t=time.time(); J=[]
    for l in range(0,ES,2):
        for lo,hi in grid(l,ES): J.append((L,l,(int(lo.p),int(lo.q)),(int(hi.p),int(hi.q)),ES,K,pr))
    J.append((L,2,(3,1),(3,1),ES,K,pr))
    with mp_.get_context('fork').Pool(2) as p: R=p.map(job,J,chunksize=10)
    pickle.dump(dict(L=L,ES=ES,K=K,cells=R),open(W+f'cells_{L}_{ES}.pkl','wb')); print(L,ES,len(R),'cells',round(time.time()-t,1),'s',flush=True)
def fmap(L,ds):
    """matrix from g_mk to the odd parts f_mk of (4v)^ds times the block, ds arb or arb_series coefficient list"""
    ix=index(L); odd=[(m,k) for m,k in ix if m%2]; pos={e:i for i,e in enumerate(ix)}; M=[[0]*len(ix) for _ in odd]
    def bino(x,n):
        r=x*0+1
        for i in range(n): r=r*(x-i)/arb(i+1)
        return r
    b1=[bino(ds,q)*(-1)**q for q in range(L//2+1)]; b2=[[bino(2*ds-2*q,i)*(-1)**i for i in range(L+1)] for q in range(L//2+1)]
    for r,(m,k) in enumerate(odd):
        for q in range(k+1):
            for i in range(m+1): M[r][pos[m-i,k-q]]=b1[q]*b2[q][i]
    return M,odd,ix
def gterm(L,G,E,J):
    """g_mk of a single term s^E P_j (times 2^E)"""
    out=[]
    for k in range(L//2+1):
        U=sum((x_*1 for x_ in [E**a*J**b*arb(x) for (a,b),x in G.g[k].items()]),arb(0))
        for m in range(L-2*k+1): out.append(U); U=U*(E-(2*k+m))/(m+1)
    return out
