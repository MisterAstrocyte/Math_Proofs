"""line_exact.py start.json out.json [processes]   the best gap that the first N equations allow on a line (one dimension), solved sharply.
Four equal fields of size s on a line: (1-z)^(2s) G(z) = z^(2s) G(1-z), G = 1 + sum P G_D, blocks G_D = z^D 2F1(D,D;2D;z).  Exact bound on the first size: 2s+1 (Mazac, Paulos).
The first N equations are the derivatives of odd order M = 1, 3, ..., 2N-1 at z = 1/2.  For even N the best solution has the first field at g and (N-2)/2 further fields: N unknown numbers (sizes and strengths) for N equations.
Conditions for the best g (solved with Newton's method, 1200 binary digits):
  solution:    F(1) + P_1 F(g) + sum P_k F(D_k) = 0 with strengths P > 0                                 -> N equations cannot exclude the gap g
  functional:  a.F(g) = 0, a.F'(g) = 1, a.F(D_k) = a.F'(D_k) = 0, and a.F(D) >= 0 for all D >= g          -> N equations exclude every gap larger than g
The start values (9 decimals) were found with the simplex search programs/search/line_search.py for small N and by scaling up from smaller N.
The equations are solved to more than 100 digits.  a.F(D) >= 0 is tested on a fine grid of sizes up to 1000 and in the limit of infinite size (a_N > 0), not proved."""
import sys, json, time
from flint import arb, arb_mat, ctx
ctx.prec=1200
H=arb(2)**-200
class Line:
    def __init__(s,ds,N):
        s.ds=arb(ds); s.t=2*s.ds; s.N=N; s.L=2*N-1; s.odd=list(range(1,s.L+1,2)); s.a=[arb(1)]; s.memo={}
        for j in range(s.L): s.a.append(s.a[-1]*(s.t-j)*(-1)/(j+1))                    # (1-w)^t
        s.one=[s.a[M] for M in s.odd]
    def F(s,D):
        """coefficients of w^M in (1-w)^t (block at z = (1+w)/2, value 1 at w = 0); Taylor coefficients of the block from its differential equation (1+w)^2 (1-w) g'' - (1+w)^2 g' = 2 D (D-1) g"""
        h=arb(1)/2; F=h.hypgeom_2f1(D,D,2*D); dF=h.hypgeom_2f1(D+1,D+1,2*D+1)*D/2; g=[arb(1),(2*D*F+dF)/F/2]; lam=2*D*(D-1)
        for k in range(s.L-1):
            a=g[k-1] if k else arb(0); g.append((-(k+1)*k*g[k+1]+k*(k-1)*g[k]+(k-1)*(k-2)*a+(k+1)*g[k+1]+2*k*g[k]+(k-1)*a+lam*g[k])/((k+2)*(k+1)))
        return [sum((s.a[i]*g[M-i] for i in range(M+1)),arb(0)) for M in s.odd]
    def F01(s,D):
        """value and derivative in D (difference with step 2^-200)"""
        p,m=s.F(D+H),s.F(D-H); return s.F(D),[(x-y)/(2*H) for x,y in zip(p,m)]
def mid(x): return arb(x.mid())
def dot(a,b): return sum((x*y for x,y in zip(a,b)),arb(0))
def newton(P,g,D,steps=80,show=False):
    """best gap for P.N equations, starting from the sizes g, D_1, ..., D_K : N equations for the N numbers g, D_k, P_1, P_k"""
    N=P.N; K=(N-2)//2; assert len(D)==K,(len(D),K); X=[arb(g)]+[arb(x) for x in D]; T=[P.F01(x) for x in X]
    V=[t[0] for t in T]; w=[1/max(abs(float(v[i].mid())) for v in V) for i in range(N)]; A=arb_mat([[sum((arb(w[i])**2*u[i]*v[i] for i in range(N)),arb(0)) for v in V] for u in V])
    p=[mid(x[0]) for x in A.solve(arb_mat([[-sum((arb(w[i])**2*u[i]*P.one[i] for i in range(N)),arb(0))] for u in V])).tolist()]      # start of the strengths: least squares
    for it in range(steps):
        J=[[p[k]*T[k][1][i] for k in range(K+1)]+[T[k][0][i] for k in range(K+1)] for i in range(N)]; r=[P.one[i]+sum((p[k]*T[k][0][i] for k in range(K+1)),arb(0)) for i in range(N)]
        d=[mid(x[0]) for x in arb_mat(J).solve(arb_mat([[-x] for x in r])).tolist()]
        big=max(abs(float(d[k]))/float(X[k] if k==0 else X[k]-X[k-1]) for k in range(K+1)); f=1. if big<.1 else .1/big
        X=[mid(X[k]+f*d[k]) for k in range(K+1)]; p=[mid(p[k]+f*d[K+1+k]) for k in range(K+1)]; T=[P.F01(x) for x in X]
        if show: print('   step',it,'%.2e'%big,'g',float(X[0]),flush=True)
        if big<1e-60: break
    rows=[v for k in range(K+1) for v in T[k]]; b=[arb(0),arb(1)]+[arb(0)]*(2*K); a=[mid(x[0]) for x in arb_mat(rows).solve(arb_mat([[x] for x in b])).tolist()]
    return X,p,a,big
def check(P,X,p,a):
    """smallest strength; largest error of an equation; lowest value of the functional on a grid of sizes up to 1000 (divided by the largest number of the field) and at infinity"""
    N=P.N; V=[P.F(x) for x in X]; res=[P.one[i]+dot([v[i] for v in V],p) for i in range(N)]
    worst=max(abs(float(x.mid())) for x in res); sm=min(float(x) for x in p); low=float(a[N-1]); x=1e-6
    while x<1000:                                                                  # sizes g + x
        f=P.F(X[0]+arb(x)); m=max(abs(float(y.mid())) for y in f); low=min(low,float(dot(a,f).mid())/m); x+=max(1e-4,min(x*.02,.02+.002*x))
    return sm,worst,low
def one(r):
    """one case: s, N, start values for the N/2 sizes"""
    s,N=r['s'],r['N']; P=Line(s,N); X,p,a,big=newton(P,r['sizes'][0],r['sizes'][1:]); assert big<1e-60,(s,N,big)
    sm,worst,low=check(P,X,p,a); assert sm>0 and worst<1e-100 and low>0 and all(float(X[i+1]-X[i])>0 for i in range(len(X)-1)),(s,N,sm,worst,low); L=2*N-1; e=X[0]-2*arb(s)-1
    return dict(s=s,N=N,L=L,bound=float(X[0]),exact=2*s+1,error_times_L=float(e*L),sizes=[x.str(40,radius=False) for x in X],strengths=[q.str(40,radius=False) for q in p],smallest_strength=sm,equations_error=worst,functional_lowest=low)
if __name__=='__main__':
    from multiprocessing import Pool
    t0=time.time(); start=json.load(open(sys.argv[1])); res=[]
    with Pool(int(sys.argv[3]) if len(sys.argv)>3 else 1) as W:
        for r in W.imap(one,start):
            res.append(r); json.dump(res,open(sys.argv[2],'w'),indent=0)
            print('size %.2f  %2d equations: best gap %.12f   minus the exact %.1f: %.6e   times L %.6f   smallest strength %.1e   equations wrong by %.0e   functional at least %.1e   %.0f s'%(r['s'],r['N'],r['bound'],r['exact'],r['bound']-r['exact'],r['error_times_L'],r['smallest_strength'],r['equations_error'],r['functional_lowest'],time.time()-t0),flush=True)
