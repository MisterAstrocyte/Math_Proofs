"""fast.py   tables of the layer sums, new and faster: ALL layers E < ES of ALL fields with size < ES, cells whose width grows with the distance from the nearest pole.
A field (D,l) is a sum of layers n=0,1,2,...; layer n holds terms s^E P_j with E=D+n and coefficients B_nj(D) >= 0 (same recursion as rb.cell).
First the moments S_ab = sum over layers of E^a sum_j B_nj J^b, J=j(j+1), a+2b <= L, then one fixed rational matrix: g_mk = sum_ab Gm[mk,ab] S_ab.
Every cell holds K exact Taylor coefficients around its centre and one ball for the rest (coefficient K for all D of the cell).
(With cells twice as wide, r=8, this last ball was far too big for a proof: ball arithmetic through 120 layers blows up.)
python3 fast.py L ES K [prec]     writes fast_L_ES.pkl"""
import sys, os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from rb import *
def monos(L): return [(a,b) for b in range(L//2+1) for a in range(L-2*b+1)]
def gmat(L):
    """rows (m,k) as in rb.index, columns (a,b) as in monos: g_mk(E,J) = sum of coefficient E^a J^b"""
    G=Poly2(L//2); mo=monos(L); pos={e:i for i,e in enumerate(mo)}; R=[]
    for m,k in index(L):
        p=dict(G.g[k])
        for q in range(m):
            r={}
            for (a,b),x in p.items(): r[a+1,b]=r.get((a+1,b),fmpq(0))+x/(q+1); r[a,b]=r.get((a,b),fmpq(0))-x*(2*k+q)/(q+1)
            p=r
        v=[fmpq(0)]*len(mo)
        for e,x in p.items():
            if x!=0: v[pos[e]]=x
        R.append(v)
    return R
def fcell(L,l,lo,hi,ES,K,Gm):
    c=(lo+hi)/2; w=(hi-lo)/2; nmax=max(0,math.ceil(float(fmpq(ES)-lo))-1); kmax=L//2; mo=monos(L); res=[]
    while lo+nmax+1<ES: nmax+=1
    while nmax>0 and lo+nmax>=ES: nmax-=1
    p0=ctx.prec
    for ball in ((0,1) if hi>lo else (0,)):
        ctx.prec=96 if ball else p0; KK=K+ball; x0=arb(c) if not ball else arb(c)+arb(0,arb(w).abs_upper()); D=ser([x0,arb(1)],KK); low=(l==0 and hi<=1); B={l:(D-fmpq(1,2)) if low else ser([arb(1)],KK)}; S=[ser([arb(0)],KK) for _ in mo]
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
            E=D+n; js=sorted(B); V=arb_mat([[arb(j*(j+1))**b for j in js] for b in range(kmax+1)]); T=V*arb_mat([[B[j][q] for q in range(KK)] for j in js]); i=0
            for b in range(kmax+1):
                p=ser([T[b,q] for q in range(KK)],KK)
                for a in range(L-2*b+1): S[i]=S[i]+p; p=p*E; i+=1
        R=Gm*arb_mat([[x[q] for q in range(KK)] for x in S])
        if not ball: res=[[R[i,q] for q in range(K)] for i in range(R.nrows())]
        else:
            for i in range(R.nrows()): res[i].append(R[i,K])
    ctx.prec=p0; return res
def fgrid(l,ES,L=19):
    """cells of spin l up to ES; width about (distance to the nearest pole)/16, end points are multiples of 1/64 (or 1/128).
    For low spins the ball for the rest would be too big: there the cells are half as wide."""
    fine=L>=19 and l<=30; out=[]; x=fmpq(1,2) if l==0 else fmpq(l+1)
    while x<ES:
        d=(x+fmpq(1,2) if x<1 else x-fmpq(1,2)) if l==0 else x-l
        f=fine and (l==0 or d>=fmpq(5,2)); m=128 if f else 64; w=max(fmpq(1,32) if f and l==0 else fmpq(1,16),fmpq(math.floor(float(d)/(m//4)*m),m)); y=x+w
        if l==0 and x<1 and y>1: y=fmpq(1)
        out.append((x,min(y,fmpq(ES)))); x=y
    return out
GG=None
def fjob(a):
    global GG
    L,l,lo,hi,ES,K,pr=a; ctx.prec=pr; ctx.cap=K+4
    if GG is None or GG[0]!=L: GG=(L,arb_mat([[arb(x) for x in r] for r in gmat(L)]))
    return l,lo,hi,[[ex(x) for x in c] for c in fcell(L,l,fmpq(*lo),fmpq(*hi),ES,K,GG[1])]
def fbuild(L,ES,K,pr=260,old=None):
    """old: a table made with the same L, ES, K, prec: its cells are taken over where they are the same"""
    import multiprocessing as mp_
    t=time.time(); J=[(L,l,(int(lo.p),int(lo.q)),(int(hi.p),int(hi.q)),ES,K,pr) for l in range(0,ES,2) for lo,hi in fgrid(l,ES,L)]+[(L,2,(3,1),(3,1),ES,K,pr)]; R=[]
    if old:
        d=pickle.load(open(W+old,'rb')); assert (d['L'],d['ES'],d['K'])==(L,ES,K); have={(c[0],tuple(c[1]),tuple(c[2])):c for c in d['cells']}; R=[have[j[1:4]] for j in J if j[1:4] in have]; J=[j for j in J if j[1:4] not in have]; print(len(R),'cells taken over',flush=True)
    print(L,ES,K,len(J),'cells to do',flush=True)
    with mp_.get_context('fork').Pool(2) as p:
        for x in p.imap(fjob,J,chunksize=4):
            R.append(x)
            if len(R)%200==0: print(len(R),'done, spin',x[0],'%.0f s'%(time.time()-t),flush=True)
    R.sort(key=lambda c:(c[0],fmpq(*c[1]),fmpq(*c[2]))); pickle.dump(dict(L=L,ES=ES,K=K,cells=R),open(W+f'fast_{L}_{ES}.pkl','wb')); print('fast',L,ES,len(R),'cells','%.0f s'%(time.time()-t),flush=True)
if __name__=='__main__': fbuild(*(int(x) for x in sys.argv[1:4]),pr=int(sys.argv[4]) if len(sys.argv)>4 else 260,old=sys.argv[5] if len(sys.argv)>5 else None)
