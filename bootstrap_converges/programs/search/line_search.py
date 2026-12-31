"""line_search.py out.json   the theorem tested on a line (one dimension), where the exact answer is known.
Four equal fields of size s on a line, (1-z)^(2s) G(z) = z^(2s) G(1-z), G = 1 + sum P G_D, blocks G_D = z^D 2F1(D,D;2D;z).
Question: how large can the size of the first field be?  Exact answer: 2s+1 (Mazac, Paulos).  Here: the answer of the first N equations (derivatives of odd order M = 1, 3, ..., 2N-1 at z = 1/2).
Every field gives the vector e_M = coefficient of w^M in (1-w)^(2s) * (block at z = (1+w)/2, value 1 at w = 0), computed with 90 digits; linear programming with about 30 digits (simplex method, new columns where a price is lowest).
A field of infinite size gives (0, ..., 0, 1)."""
import sys, json, time, os, ctypes, numpy as np
HERE=os.path.dirname(os.path.abspath(__file__)); S=os.environ.get('SEARCH',HERE); sys.path.insert(0,S)
from flint import arb, arb_poly, ctx
import boot
from boot import toQ, frQ, vp, refine_points
DDL=ctypes.CDLL(os.environ.get('DDSO',os.path.join(S,'dd.so')))
ctx.prec=300
class Line:
    def __init__(s,ds,L):
        s.t=2*arb(ds); s.L=L; s.odd=list(range(1,L+1,2)); s.N=len(s.odd); s.cap=L+1; ctx.cap=L+1
        s.a=[arb(1)]
        for j in range(L): s.a.append(s.a[-1]*(s.t-j)*(-1)/(j+1))                    # (1-w)^t
        s.one=[s.a[M] for M in s.odd]
    def vec(s,D):
        """Taylor coefficients g_k of the block at z = (1+w)/2 from its differential equation (1+w)^2 (1-w) g'' - (1+w)^2 g' = 2 D (D-1) g, started with two hypergeometric values"""
        D=arb(D); h=arb(1)/2; F=h.hypgeom_2f1(D,D,2*D); dF=h.hypgeom_2f1(D+1,D+1,2*D+1)*D/2; g=[arb(1),(2*D*F+dF)/F/2]; lam=2*D*(D-1)      # g(1/2) = 1 ; dg/dw = (1/2) dg/dz
        for k in range(s.L-1):
            a=g[k-1] if k else arb(0); g.append((-(k+1)*k*g[k+1]+k*(k-1)*g[k]+(k-1)*(k-2)*a+(k+1)*g[k+1]+2*k*g[k]+(k-1)*a+lam*g[k])/((k+2)*(k+1)))
        return [sum((s.a[i]*g[M-i] for i in range(M+1)),arb(0)) for M in s.odd]
    def vec_slow(s,D):
        """the same as a sum over the terms q (1+w)^(D+n), as in the paper: only a test"""
        D=arb(D); q=arb(1); tot=arb(0); b=[arb(0)]*(s.L+1); n=0
        while n<260:
            c=q
            for j in range(s.L+1): b[j]+=c; c=c*(D+n-j)/(j+1)
            tot+=q; n+=1; q=q*(D+n-1)*(D+n-1)/((2*D+n-1)*n)/2
        return [sum((s.a[i]*b[M-i] for i in range(M+1)),arb(0))/tot for M in s.odd]
    def cols(s,Ds):
        H=[]; Lo=[]
        for D in Ds:
            v=[arb(0)]*(s.N-1)+[arb(1)] if D==float('inf') else s.vec(D); m=max(abs(float(x.mid())) for x in v); m=arb(2)**int(np.floor(np.log2(m)))
            for x in v: y=x/m; h=float(y.mid()); H.append(h); Lo.append(float((y-arb(h)).mid()))
        return toQ(np.array(H),np.array(Lo)).reshape(len(Ds),16*s.N)
    def possible(s,g,rounds=30,sep=1e-8,tol=1e-13):
        D=[g]; 
        while D[-1]<150: D.append(D[-1]+.02+.05*(D[-1]-g))
        D+=[g+x for x in (.0005,.002,.005,.01)]+[float('inf')]; col=s.cols(D); N=s.N; h=[-float(x.mid()) for x in s.one]; b=toQ(np.array(h),np.array([-float((x-arb(float(x.mid()))).mid()) for x in s.one])); bas=np.arange(N)+10**7; art=np.zeros(16*N*N,np.uint8); keep=0
        for rd in range(rounds):
            nc=len(D); cost=np.zeros(nc); cost[0]=1; bs=np.array([x-10**7+nc if x>=10**7 else x for x in bas],np.int32); xB=np.zeros(16*N,np.uint8); al=np.zeros(16*N,np.uint8); red=np.zeros(nc); st=ctypes.c_int(keep); tl=ctypes.c_double(tol)
            it=DDL.simplexdd2(N,nc,vp(col),vp(cost),vp(b),vp(bs),vp(xB),vp(al),100000,ctypes.byref(tl),0,vp(red),vp(art),ctypes.byref(st),vp(np.zeros(nc,np.int32)),1)
            if it<0: return None,None
            x,_=frQ(xB); bas=np.array([z-nc+10**7 if z>=nc else z for z in bs]); keep=1
            fin=[i for i in range(nc) if D[i]<1e9]; new=refine_points([D[i] for i in fin],[0]*len(fin),red[fin],-1,sep)
            new=[(d,l) for d,l in new if d>=g]
            if st.value==0: return True,sorted((D[j],float(x[k])) for k,j in enumerate(bs) if j<nc and x[k]>1e-25)
            if not new: return False,float(sum(abs(x[k]) for k in range(N) if bs[k]>=nc))
            nF=s.cols([a for a,_ in new]); col=np.concatenate([col,nF]); D+=[a for a,_ in new]
        return False,float(sum(abs(x[k]) for k in range(N) if bs[k]>=nc))
def residual(P,f):
    """error of the equations for a solution [(size, strength)], sizes as they are, strengths solved again by least squares in balls: largest |sum P e_M + e_M(1)|"""
    from flint import arb_mat
    n=len(f); V=[[arb(0)]*(P.N-1)+[arb(1)] if D==float('inf') else P.vec(D) for D,_ in f]; A=arb_mat([[V[j][i] for j in range(n)] for i in range(P.N)]); b=arb_mat([[-x] for x in P.one])
    if n!=P.N: return None,None
    x=A.solve(b); return min(float(x[j,0].mid()) for j in range(n)),max(float(x[j,0].rad()) for j in range(n))
if __name__=='__main__':
    t0=time.time(); res=[]
    for ds in (.25,.5,1.):
        lo=2*ds+1; hi=2*ds+6.
        for N in (2,4,6,8,10,12,14,16,18,20):
            P=Line(ds,2*N-1); a,b=lo,hi; f=None
            while b-a>max(1e-4*(b-2*ds-1),1e-9):
                m=(a+b)/2; ok,z=P.possible(m)
                if ok: a,f=m,z
                else: b=m
            sm,rd=residual(P,f) if f else (None,None); hi=b; res.append(dict(s=ds,N=N,lo=a,hi=b,exact=2*ds+1,fields=f,smallest_strength=sm)); json.dump(res,open(sys.argv[1],'w'))
            print('size %.2f  %2d equations: largest first field %.8f .. %.8f   exact %.2f   too large by %.3e   %.0f s'%(ds,N,a,b,2*ds+1,(a+b)/2-2*ds-1,time.time()-t0),[round(d,3) for d,_ in (f or [])][:5],'fields',len(f or []),'smallest strength',sm,'error of it',rd,flush=True)
