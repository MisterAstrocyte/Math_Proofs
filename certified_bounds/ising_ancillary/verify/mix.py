"""Blocks for sigma and epsilon together, in layers of the radial coordinate r (three dimensions).
<1234> with 1 at -rho, 2 at rho, 3 at 1, 4 at -1:  G^{D12,D34} = v^{(D12-D34)/4} S,  S=(4r)^D sum_{n,j} B_nj r^n P_j(eta).
<s e e s> has B>=0 (reflection positive), <s e s e> has (-1)^j B, <s s e e> has the blocks of equal outer fields, j even."""
from flint import arb, arb_series, arb_mat, arb_poly, fmpq, ctx
import os, sys, time, math, pickle
W=os.path.join(os.path.dirname(os.path.abspath(__file__)),'')
ctx.cap=80      # python-flint cuts every series product at ctx.cap terms (10 by default)
def index(L): return [(m,k) for k in range(L//2+1) for m in range(L-2*k+1)]
# ---------- power series in X,Y (m+2k<=L), coefficients arb or polynomials {(a,b):arb} in E,J
class Ser:
    def __init__(s,L,d=None): s.L=L; s.d=d or {}
    def __add__(s,o):
        r=dict(s.d)
        for e,x in o.d.items(): r[e]=r[e]+x if e in r else x
        return Ser(s.L,r)
    def scale(s,c): return Ser(s.L,{e:x*c for e,x in s.d.items()})
    def __mul__(s,o):
        r={}
        for (m,k),x in s.d.items():
            for (p,q),y in o.d.items():
                if m+p+2*(k+q)<=s.L: e=(m+p,k+q); r[e]=r[e]+x*y if e in r else x*y
        return Ser(s.L,r)
def layer_poly(L):
    """g_mk(E,J) = coefficient of X^m Y^k in (r/r*)^E P_j(eta), as {(a,b):arb}; z,zb = (1+X +- sqrt Y)/2"""
    # f(z)=log rho(z), f'=1/(z sqrt(1-z)); Taylor at 1/2 in h
    K=L+2; h=arb_series([arb(1)/2,arb(1)],K); f1=1/(h*(1-h).sqrt()); c=[arb(0)]+[f1[i]/(i+1) for i in range(K-1)]     # f(1/2+h)-f(1/2)=sum c_i h^i
    # h = (X +- q)/2, q^2=Y:  even part -> log r, odd part/q -> angle
    ev={}; od={}
    for i in range(1,K):
        for t in range(i+1):
            co=c[i]*math.comb(i,t)/arb(2)**i; m=i-t
            if t%2==0:
                if m+t<=L: ev[(m,t//2)]=ev.get((m,t//2),arb(0))+co
            else:
                if m+t-1<=L: od[(m,(t-1)//2)]=od.get((m,(t-1)//2),arb(0))+co
    lr=Ser(L,ev)                                 # log(r/r*) = (f1+f2)/2
    q=Ser(L,od)                                  # (f1-f2)/2 = sqrt(Y) q ;  i theta = that
    Y=Ser(L,{(0,1):arb(1)}); th2=q*q*Y           # -theta^2
    one=Ser(L,{(0,0):arb(1)}); w=Ser(L,{}); p=one; # w=(eta-1)/2 = (cosh-1)/2
    for k in range(1,L//2+1):
        p=p*th2; w=w+p.scale(arb(1)/(2*math.factorial(2*k)))
    # P_j = 2F1(-j,j+1;1;(1-eta)/2) = sum_q prod_{i<q}(J-i(i+1))/(q!)^2 * ((eta-1)/2)^q
    out={}
    def acc(ser,pol):
        for e,x in ser.d.items():
            D=out.setdefault(e,{})
            for ab,y in pol.items(): D[ab]=D.get(ab,arb(0))+x*y
    Ep=[one]
    for a in range(1,L+1): Ep.append((Ep[-1]*lr).scale(arb(1)/a))
    wp=one; cj={0:arb(1)}
    for qd in range(L//2+1):
        for a in range(L+1):
            s=Ep[a]*wp
            if s.d: acc(s,{(a,b):x for b,x in cj.items()})
        wp=wp*w; n={}
        for b,x in cj.items(): n[b+1]=n.get(b+1,arb(0))+x/(qd+1)**2; n[b]=n.get(b,arb(0))-x*(qd*(qd+1))/(qd+1)**2
        cj=n
    return [out[e] for e in index(L)]
def vmap(L,a):
    """matrices from the coefficients of S to those of (4v)^a S: odd ones (m odd) and even ones (m even, m+2k<=L-1). a arb or arb_series"""
    ix=index(L); pos={e:i for i,e in enumerate(ix)}
    def bino(x,n):
        r=x*0+1
        for i in range(n): r=r*(x-i)/arb(i+1)
        return r
    b1=[bino(a,q)*(-1)**q for q in range(L//2+1)]; b2=[[bino(2*a-2*q,i)*(-1)**i for i in range(L+1)] for q in range(L//2+1)]
    odd=[e for e in ix if e[0]%2]; even=[e for e in ix if e[0]%2==0 and e[0]+2*e[1]<=L-1]; R=[]
    for S in (odd,even):
        M=[[0]*len(ix) for _ in S]
        for r,(m,k) in enumerate(S):
            for q in range(k+1):
                for i in range(m+1): M[r][pos[m-i,k-q]]=b1[q]*b2[q][i]
        R.append(M)
    return R
# ---------- layers of a block by its poles in D
def poles(l,N):
    """(D_i, n_i, l_i, type, k) with n_i<=N"""
    o=[]
    for k in range(1,N+1): o.append((fmpq(1-l-k),k,l+k,1,k))
    for k in range(1,N//2+1): o.append((fmpq(3-2*k,2),2*k,l,2,k))
    for k in range(1,min(N,l)+1): o.append((fmpq(l+2-k),k,l-k,3,k))
    return o
def coef(l,ty,k,d12,d34):
    """residue of the block in the normalisation |z|^D P_l; d12,d34 anything with ring operations"""
    r=d12*0+1
    if ty==1:
        c=fmpq(1)
        for i in range(1,k+1): c*=fmpq(l+i,(2*l+2*i-1)*2*i); r=r*((2*i-1-k)-d12)*((2*i-1-k)+d34)
        for i in range(1,k): c/=(i-k)
        return r*arb(c)
    if ty==3:
        c=fmpq(1)
        for i in range(1,k+1): c*=fmpq(l-i+1,(2*l-2*i+3)*2*i); r=r*((2*i-1-k)-d12)*((2*i-1-k)+d34)
        for i in range(1,k): c/=(i-k)
        return r*arb(c)
    # type 2: constant fixed against the Casimir recursion (test_poles)
    c=c2const(l,k)
    for i in range(k):
        for s in (d12,-d12,d34,-d34): r=r*((fmpq(3-2*k+2*l,4)+i)*2+s)/2 if not isinstance(r,fmpq) else r*(fmpq(3-2*k+2*l,4)+i+s/2)
    return r*(arb(c) if not isinstance(r,fmpq) else c)
def poch(a,n):
    r=fmpq(1)
    for i in range(n): r*=(a+i)
    return r
def c2const(l,k):
    h=fmpq(1,2); return k*poch(h+1,k-1)*poch(-h,k+1)/fmpq(math.factorial(k))**2/(poch(l+h-k,2*k)*poch(l+h+1-k,2*k))
def af(q): return arb(q)
class Layers:
    """rows B_n(j) of the special blocks (l', D') that sit at the poles; everything is a series in delta: del = d0 + t, orders 0..KD-1 (delta may be a ball)"""
    def __init__(s,ES,delta,KD):
        s.ES,s.KD=ES,KD; s.J=ES+1; s.dl=arb_series([delta,arb(1)],KD) if delta is not None else None; s.even=delta is None
        J=s.J
        # hinf: P_l(eta)/sqrt((1-r^2)((1+r^2)^2-4r^2 eta^2)) = P_l * sum t^a (1/2)_a/a! * sum t^m P_m(2 eta^2-1)
        ha=[fmpq(1)]
        for a in range(1,ES): ha.append(ha[-1]*fmpq(2*a-1,2*a))
        def eta(v):
            o={}
            for j,x in v.items():
                o[j+1]=o.get(j+1,fmpq(0))+x*fmpq(j+1,2*j+1)
                if j: o[j-1]=o.get(j-1,fmpq(0))+x*fmpq(j,2*j+1)
            return o
        s.hinf={}
        for l in range(ES+1):
            M=(ES-l)//2; v=[{l:fmpq(1)}]; 
            for m in range(M):
                e2=eta(eta(v[m])); n={}
                for j,x in e2.items(): n[j]=n.get(j,fmpq(0))+2*x*fmpq(2*m+1,m+1)
                for j,x in v[m].items(): n[j]=n.get(j,fmpq(0))-x*fmpq(2*m+1,m+1)
                if m:
                    for j,x in v[m-1].items(): n[j]=n.get(j,fmpq(0))-x*fmpq(m,m+1)
                v.append(n)
            R=[]
            for n in range(ES-l+1):
                row=[fmpq(0)]*J
                if n%2==0:
                    for m in range(n//2+1):
                        for j,x in v[m].items():
                            if x!=0: row[j]+=x*ha[n//2-m]
                R.append([arb(x) for x in row])
            s.hinf[l]=R
        # special points
        s.pt={l:{} for l in range(ES+1)}
        def add(l,D):
            if D not in s.pt[l]: s.pt[l][D]=len(s.pt[l])
        s.pl={}
        for l in range(ES+1):
            P=[]
            for D,n,l2,ty,k in poles(l,ES-l if ES-l>0 else 0):
                if l2+0>ES: continue
                if s.even and ty!=2 and k%2: continue
                D2=D+n; add(l2,D2); P.append((D,n,l2,D2,ty,k))
            s.pl[l]=P
        # residues c 4^n as series in delta
        s.c={}
        for l in range(ES+1):
            for (D,n,l2,D2,ty,k) in s.pl[l]: s.c[l,ty,k]=s.res(l,ty,k,n)
        s.T={l:[] for l in range(ES+1)}; s.Q={l:[] for l in range(ES+1)}
        s.F={}
        for l in range(ES+1):
            if s.pt[l] and s.pl[l]: s.F[l]=arb_mat([[1/arb(Dp-p[0]) for p in s.pl[l]] for Dp in s.pt[l]])
        for n in range(ES+1):
            for l in range(ES-n+1):
                Q=[[[arb(0)]*J for _ in s.pl[l]] for _ in range(KD)]
                for i,(D,ni,l2,D2,ty,k) in enumerate(s.pl[l]):
                    if ni>n: continue
                    r=s.pt[l2][D2]; c=s.c[l,ty,k]; m=n-ni
                    for q in range(KD):
                        Tq=s.T[l2][m][q]
                        for p in range(KD-q):
                            if q+p<KD:
                                row=Q[q+p][i]; cp=c[p]
                                for j in range(abs(l2-m) if l2>m else 0,l2+m+1):
                                    x=Tq[r,j]
                                    if not x==0: row[j]=row[j]+cp*x      # x!=0 is False for a ball that contains 0: that dropped terms and made the last ball in delta too small
                Qm=[arb_mat(x) for x in Q] if s.pl[l] else None; s.Q[l].append(Qm)
                if s.pt[l]:
                    out=[]
                    for q in range(KD):
                        H=arb_mat([s.hinf[l][n] if q==0 else [arb(0)]*J for _ in s.pt[l]]); out.append(H+s.F[l]*Qm[q] if Qm else H)
                    s.T[l].append(out)
                else: s.T[l].append(None)
    def res(s,l,ty,k,n):
        KD=s.KD; d=s.dl if s.dl is not None else arb_series([arb(0)],KD); r=arb_series([arb(1)],KD)
        if ty==1:
            c=fmpq(1)
            for i in range(1,k+1): c*=fmpq(l+i,(2*l+2*i-1)*2*i); r=r*((2*i-1-k)-d)
            for i in range(1,k): c/=(i-k)
            r=r*r
        elif ty==3:
            c=fmpq(1)
            for i in range(1,k+1): c*=fmpq(l-i+1,(2*l-2*i+3)*2*i); r=r*((2*i-1-k)-d)
            for i in range(1,k): c/=(i-k)
            r=r*r
        else:
            c=c2const(l,k)
            for i in range(k):
                a=arb(fmpq(3-2*k+2*l,4)+i); r=r*(a*a-d*d*arb(fmpq(1,4)))
            r=r*r
        c=c*fmpq(4)**n; return [r[p]*arb(c) for p in range(KD)]
    def bn(s,l,n,D0,K,fac):
        """for every order q of delta: K x J matrix, Taylor in x (D = D0+x) of B_n(j), times (D-l-1) if fac"""
        P=s.pl[l]; J=s.J; o=[]
        if P:
            G=[]
            iv=[arb(0) if fac and p[0]==l+1 else 1/(D0-arb(p[0])) for p in P]; cur=list(iv); sg=1      # the pole at D=l+1 cancels exactly against the factor (D-l-1): only its constant stays
            for q in range(K):
                if fac: G.append([sg*x*arb(p[0]-(l+1)) for x,p in zip(cur,P)])
                else: G.append([sg*x for x in cur])
                cur=[x*y for x,y in zip(cur,iv)]; sg=-sg
            if fac: G[0]=[g+1 for g in G[0]]
            G=arb_mat(G)
        for q in range(s.KD):
            H=[[arb(0)]*J for _ in range(K)]
            if q==0:
                h=s.hinf[l][n]
                if fac:
                    H[0]=[x*(D0-(l+1)) for x in h]
                    if K>1: H[1]=list(h)
                else: H[0]=list(h)
            H=arb_mat(H); o.append(H+G*s.Q[l][n][q] if P else H)
        return o
class Lin:
    """polynomials g_mk(E,J) as matrices"""
    def __init__(s,L):
        s.L=L; s.g=layer_poly(L); s.ix=index(L); s.nb=L//2+1; s.A=L+1; n=len(s.ix)
        s.C=arb_mat([[s.g[i].get((a,b),arb(0)) for b in range(s.nb) for i in range(n)] for a in range(s.A)])
        s.rs=3-2*arb(2).sqrt()
    def shifted(s,E0):
        A=s.A; pw=[arb(1)]
        for _ in range(A): pw.append(pw[-1]*E0)
        return arb_mat([[pw[a-t]*math.comb(a,t) if a>=t else arb(0) for a in range(A)] for t in range(A)])*s.C
    def val(s,E,J):
        """g_mk at numbers E,J"""
        n=len(s.ix); r=s.shifted(E); return [sum((r[0,b*n+i]*J**b for b in range(s.nb)),arb(0)) for i in range(n)]
def cellD(Ly,Li,l,D0,K,nmax,fac=False,parity=False):
    """[order of delta][parity of n] -> K x n matrix of Taylor coefficients of sum_{n<=nmax} r*^n sum_j B_n(j) g(D+n,J)"""
    n=len(Li.ix); A=Li.A; nb=Li.nb; out=[[None,None] for _ in range(Ly.KD)]; Jp=arb_mat([[arb(j*(j+1))**b for b in range(nb)] for j in range(Ly.J)]); rs=arb(1)
    for q in range(nmax+1):
        if q: rs=rs*Li.rs
        if Ly.even and q%2: continue
        b=Ly.bn(l,q,D0,K,fac); Cs=Li.shifted(D0+q)*rs
        Cb=arb_mat([[Cs[a,bb*n+i] for i in range(n)] for bb in range(nb) for a in range(A)])
        for o in range(Ly.KD):
            X=b[o]*Jp; T=arb_mat([[X[p-a,bb] if p>=a else arb(0) for bb in range(nb) for a in range(A)] for p in range(K)]); R=T*Cb; e=q%2
            out[o][e]=R if out[o][e] is None else out[o][e]+R
    return out
