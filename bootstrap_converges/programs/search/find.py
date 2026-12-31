"""Finder: fast floating-point search for functionals on boxes in ds; what it finds is passed to cert.Checker."""
import sys, os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); sys.path.insert(1,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from rlp import *
from ipm import ipm
class Finder:
    def __init__(s,L,ES,ref=0.5181,thin=1):
        s.T=T=Tab(L,ES,False); s.L=L; s.ES=ES; ix=T.ix
        R=[]; s.tE=[]
        E1=2*ES; s.tw=[]
        for q in range(2*(E1-ES)+1):
            E=ES+q/2
            for j in range(0,int(E)+1):
                if E-j>=0.5: R.append([x.mid() for x in gterm(L,T.G,arb(E),arb(j*(j+1)))]); s.tw.append(E-j)
        for e in [1,1.05,1.12,1.25,1.45,1.8,2.4,3.5,6,12,40,1000,1e6]:
            for r in (1-np.cos(np.linspace(0,np.pi,6*(L//2)+9)))/2:
                E=arb(E1*e); R.append([x.mid() for x in gterm(L,T.G,E,arb(float(r))**2*E*E-arb(1)/4)]); s.tw.append(9.0)
        s.tw=np.array(s.tw)
        U0=unit(T.P); A=chol(U0.transpose()*U0); s.Ai=A.inv(); s.A=A
        f=lambda X: np.array([[float(x) for x in r] for r in tab(unit(unit(X)*s.Ai.transpose()))])
        s.P=f(T.P); s.R=f(arb_mat(R)); s.I=f(T.id)
        M,odd,_=fmap(L,arb(ref)); Mt=arb_mat(M).transpose(); F=unit(U0*Mt); s.Li=chol(F.transpose()*F).inv(); s.LiT=s.Li.transpose(); s.N=len(odd); s.tc={}
        s.pl,s.pD=T.pl,T.pD; s.X=[]; s.Xk=[]; s.tl=25.0; s.stop=0.0
    def Tm(s,ds):
        if ds not in s.tc:
            M,_,_=fmap(s.L,arb(ds)); X=s.A.transpose()*(arb_mat(M).transpose()*s.LiT); s.tc[ds]=np.array([[float(x) for x in r] for r in tab(X)])
        return s.tc[ds]
    def mask(s,eps,gap0,gap2):
        e=1e-9; m=s.pl>=4; m|=(s.pl==2)&((np.abs(s.pD-3)<e)|(s.pD>=gap2-e)); m|=(s.pl==0)&(s.pD>=gap0-e)
        if eps is not None: m|=(s.pl==0)&(s.pD>=eps[0]-0.04)&(s.pD<=eps[1]+0.04)&((s.pD>=eps[0]-e)&(s.pD<=eps[1]+e))
        return m
    def epts(s,eps):
        """scalar columns inside eps, dense, in the g basis"""
        T=s.T; n=max(2,int((eps[1]-eps[0])/0.03)+2); rows=[]
        for D in np.linspace(eps[0],eps[1],n):
            i=[q for q in range(len(T.l)) if T.l[q]==0 and T.a[q]-1e-12<=D<=T.b[q]+1e-12][0]; x=arb(float(D))-arb((T.lo[i]+T.hi[i])/2); rows.append([sum((r[q].mid()*x**q for q in range(T.K)),arb(0)).mid() for r in T.c[i]])
        return np.array([[float(x) for x in r] for r in tab(unit(unit(arb_mat(rows))*s.Ai.transpose()))])
    def add(s,fail):
        """a place where the strict check failed becomes a new condition"""
        T=s.T
        if fail[0]=='field':
            _,l,D=fail; new=[]
            for d in (D,):
                i=[q for q in range(len(T.l)) if T.l[q]==l and T.a[q]-1e-9<=d<=T.b[q]+1e-9][0]; x=arb(float(d))-arb((T.lo[i]+T.hi[i])/2); new.append((l,d,[sum((r[q].mid()*x**q for q in range(T.K)),arb(0)).mid() for r in T.c[i]]))
        else:
            _,rho,E=fail; E=float(E) if not isinstance(E,float) else E; new=[(-1,(rho,E),[x.mid() for x in gterm(s.L,T.G,arb(E),arb(rho)*arb(E)**2-arb(1)/4)])]
        for l,d,c in new:
            v=[float(x) for x in tab(unit(unit(arb_mat([c]))*s.Ai.transpose()))[0]]; s.X.append(v); s.Xk.append((l,d))
    def extra(s,eps,gap0,gap2):
        o=[]
        for v,(l,d) in zip(s.X,s.Xk):
            if (l==-1 and (d[1]>=2*s.ES-1e-9 or d[1]+0.5-d[0]**0.5*d[1]>=(min(1.0,eps[0]) if eps else 1.0)-1e-6)) or l>=4 or (l==2 and d>=gap2) or (l==0 and (d>=gap0 or (eps and eps[0]<=d<=eps[1]))): o.append(v)
        return [np.array(o)] if o else []
    def solve(s,ds0,h,eps,gap0=3.0,gap2=5.5):
        tw=min(1.0,eps[0]) if eps else 1.0; G=np.vstack([s.P[s.mask(None,gap0,gap2)],s.R[s.tw>=tw-1e-9],s.I]+s.extra(eps,gap0,gap2)+([s.epts(eps)] if eps else [])); rows=[]
        for ds in ((ds0-h,ds0+h) if h>0 else (ds0,)):
            Y=G@s.Tm(ds); rows.append(Y/np.linalg.norm(Y,axis=1)[:,None])
        A=np.vstack(rows); c0=getattr(s,'warm',None)
        t,b,ub,it=ipm(A,max(s.stop,1e-12),b0=None); s.nit=it; s.ub=ub
        if b is None: return -1,None
        return (t,b) if t>=s.stop else (t,None)
    def alpha(s,beta):
        """exact numbers (balls of radius 0) for the odd coefficients"""
        v=s.LiT*arb_mat([[arb(float(x))] for x in beta]); return [arb(v[i,0].mid()) for i in range(s.N)]

def fq(x): return fmpq(round(x*10**6),10**6)
def prove(F,C,ds,h,eps,gap0=3.0,gap2=5.5,tmin=2e-6,tries=14,log=None,pr=None):
    """one box: find a functional, check it strictly, learn from failures. ds,h fmpq; eps floats with 6 decimals"""
    F.stop=tmin; pr=pr or getattr(F,'pr',(260,220))
    for q in range(tries):
        ctx.prec=pr[0]; t,b=F.solve(float(ds),float(h),eps,gap0,gap2)
        if b is None or t<tmin/2: return None,t,q
        al=F.alpha(b); ctx.prec=pr[1]
        if C.check(al,ds,h,(fq(eps[0]),fq(eps[1])) if eps else None,gap0,gap2): return al,t,q
        if C.fail=='identity': return None,t,q
        ctx.prec=pr[0]
        for x in (C.fails or [C.fail]): F.add(x)
    return None,t,tries
