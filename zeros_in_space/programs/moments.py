"""Sharp limits for the number of zeros from the exact sums c_1..c_N (Chebyshev, Markov, Stieltjes). numpy only."""
import numpy as np, json, os
HERE=os.path.dirname(os.path.abspath(__file__))
CN=[{int(k):v for k,v in c.items()} for c in json.load(open(os.path.join(HERE,'data/c_n.json')))]
def c_values(K):
    from decimal import Decimal as D, getcontext
    getcontext().prec=60
    x=(D(-4)*D(repr(float(K)))).exp()
    return np.array([float(sum(D(v)*x**e for e,v in c.items())) for c in CN])
def times(c,s):
    """Chebyshev moments of (1+s x) dnu, s=+-1: T_1 T_n=(T_{n+1}+T_{|n-1|})/2"""
    n=len(c)-1
    return np.array([c[k]+s*0.5*(c[k+1]+c[abs(k-1)]) for k in range(n)])
def jacobi(c,m):
    """alpha_0..alpha_{m-1}, beta_1..beta_{m-1} (monic recurrence) from Chebyshev moments c_0..c_{2m-1}; modified Chebyshev algorithm"""
    # monic Chebyshev: P_0=1,P_1=x,P_n=T_n/2^{n-1};  x P_k = P_{k+1} + b_k P_{k-1}, b_1=1/2, b_k=1/4
    M=len(c); nu=np.array([c[k]/(2.0**(k-1) if k>0 else 1.0) for k in range(M)])
    b=np.array([0,0.5]+[0.25]*(M+2))
    al=np.zeros(m); be=np.zeros(m); s0=np.zeros(M); s1=nu.copy()
    al[0]=nu[1]/nu[0]; be[0]=nu[0]
    for k in range(1,m):
        s2=np.zeros(M)
        for l in range(k,2*m-k):
            s2[l]=s1[l+1]+(0-al[k-1])*s1[l]-be[k-1]*s0[l]*(k>1)+b[l]*s1[l-1]
        al[k]=s2[k+1]/s2[k]-s1[k]/s1[k-1]; be[k]=s2[k]/s1[k-1]
        s0,s1=s1,s2
    return al,be
def rule(c,fixed,t=None):
    """quadrature rule that is exact up to the order N=len(c)-1, with the end points in 'fixed' (subset of -1,1) as nodes and the free node t (None: Gauss)"""
    d=c.copy()
    for e in fixed: d=times(d,-e)            # weight (1 - e x) >= 0
    N=len(d)-1                               # moments 0..N known
    if t is None: m=(N+1)//2; al,be=jacobi(d,m)
    else:
        m=N//2+1                             # m nodes with t, exact to 2m-2 = N
        al,be=jacobi(np.append(d,0.0),m)     # last alpha is replaced
        # p_{m-1}(t)/p_{m-2}... choose last alpha such that p_m(t)=0
        p0,p1=0.0,1.0
        for k in range(m-1): p0,p1=p1,(t-al[k])*p1-(be[k] if k>0 else 0)*p0
        al[m-1]=t-(be[m-1]*p0/p1 if m>1 else 0)
    J=np.diag(al)+np.diag(np.sqrt(be[1:]),1)+np.diag(np.sqrt(be[1:]),-1) if m>1 else np.array([[al[0]]])
    x,V=np.linalg.eigh(J); w=d[0]*V[0]**2
    om=np.ones_like(x)
    for e in fixed: om*=1-e*x
    w=w/om; X=list(x); Wt=list(w)
    if len(fixed)==1:
        X.append(fixed[0]); Wt.append(c[0]-sum(w))
    elif len(fixed)==2:
        s=c[0]-sum(w); r=c[1]-sum(w*x); X+= [-1.0,1.0]; Wt+=[(s-r)/2,(s+r)/2]
    X=np.array(X);Wt=np.array(Wt);o=np.argsort(X); return X[o],Wt[o]
def window(c,alpha):
    """proved limits for F(alpha)= share of the zeros with |theta|<=alpha; also returns weight at the end and the defect of the rule"""
    t=np.cos(alpha); N=len(c)-1
    for fixed in ([],[-1.0,1.0]) if N%2==0 else ([-1.0],[1.0]):
        with np.errstate(all='ignore'):
            try: x,w=rule(c,list(fixed),t)
            except np.linalg.LinAlgError: continue
        if np.isfinite(x).all() and np.isfinite(w).all() and w.min()>-1e-13 and x.min()>-1-1e-12 and x.max()<1+1e-12:
            err=max(abs(np.sum(w*np.cos(k*np.arccos(np.clip(x,-1,1))))-c[k]) for k in range(N+1))
            i=np.argmin(abs(x-t)); return w[i+1:].sum(), w[i:].sum(), err
    return None
def edge(c):
    """upper limit for the angle of the first zero: largest node of the lower principal rule"""
    N=len(c)-1
    x,w=rule(c,[] if N%2==1 else [-1.0]); return np.degrees(np.arccos(x.max())),w.min()
def rho(c,alpha):
    N=len(c)-1; return 1+2*sum((1-k/(N+1))*c[k]*np.cos(k*alpha) for k in range(1,N+1))
def peters_regts(K,d=5):
    """zero-free arc for all graphs with at most d+1 neighbours per atom, d(1-b)<1+b, b=exp(-2K)"""
    b=np.exp(-2*K); co=(d*(1-b*b)-1-b*b)/(2*b)
    if co>=1: return 0.0
    if co<=-1: return None
    f=np.arccos(co); th=(1-d)*f+2*d*np.angle(1+b*np.exp(1j*f))
    return np.degrees(abs(np.angle(np.exp(1j*th))))
