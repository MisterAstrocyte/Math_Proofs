"""countfind.py   search (ordinary numbers; nothing rests on it) for certificates that use counting only, proved by countcheck.CountChecker"""
import sys, os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); sys.path.insert(1,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from tailfind import *
from countcheck import CountChecker, FAM, LM
import json, math
fl=lambda x: float(x.p)/float(x.q); st=lambda x:'%d/%d'%(x.p,x.q)
def dec2(x):
    from fractions import Fraction
    q=Fraction(str(x)); return fmpq(q.numerator,q.denominator)
class CountFinder(TailFinder):
    fam=True
    def ready(s):
        T=s.T
        def blk(l,D):
            i=[q for q in range(len(T.l)) if T.l[q]==l and T.a[q]-1e-12<=D<=T.b[q]+1e-12 and T.b[q]>T.a[q]][0]; x=arb(float(D))-arb((T.lo[i]+T.hi[i])/2); return [sum((r[q].mid()*x**q for q in range(T.K)),arb(0)).mid() for r in T.c[i]]
        s.blk=blk; s.raw(); s.id0=[T.id[0,i] for i in range(len(T.ix))]; f=float(FAM)
        g=[(l,l+1+d) for l in range(4,LM+1,2) for d in list(np.linspace(0,f-1,9))+([1.4,1.402,1.41,1.43] if s.fam else [])]; s.G0=[s.blk(l,D+1e-12) for l,D in g]; s.nG0=len(g); return s
    def mask(s,e0,e1):
        e=1e-9; m=np.zeros(len(s.pl),bool); f=float(FAM)
        for i,(l,D) in enumerate(zip(s.pl,s.pD)):
            m[i]=(D>=3-e or e0-e<=D<=e1+e) if l==0 else (D>=5.5-e or abs(D-3)<e) if l==2 else (D>=l+GAP-e or D<=l+f+e) if l<=LM and s.fam else True
        return m
    def okp(s,k,e0,e1,tw):
        l,d=k; f=float(FAM)
        if l==-1: return d[1]>=2*s.ES-1e-9 or d[1]+.5-d[0]**.5*d[1]>=tw-1e-6
        return (d>=3-1e-9 or e0-1e-9<=d<=e1+1e-9) if l==0 else (d>=5.5-1e-9 or abs(d-3)<1e-9) if l==2 else (d>=l+GAP-1e-9 or d<=l+f+1e-9) if l<=LM and s.fam else True
    def solve(s,ds0,h,e0,e1,stop,k=0.):
        """rows at both ends of the interval in ds; computed with balls, then rounded"""
        S=[ds0-h,ds0+h] if h>0 else [ds0]; tw=min(1.,e0); key=(tuple(S),e0>=1.); c=getattr(s,'fc2',None)
        if c is None or c['key']!=key:
            m=s.mask(9.,9.); G=[r for r,k in zip(s.Pa,m) if k]+[r for r,k in zip(s.Ra,s.tw>=(1. if e0>=1. else .5)-1e-9) if k]+s.G0+[s.blk(0,3.),s.id0]; c=s.fc2=dict(key=key,F=[s.ex_(G,ds) for ds in S],nx=0,X=[np.zeros((0,s.N)) for _ in S],kx=[]); s.act=None
        if len(s.Xa)>c['nx']:
            new=s.Xa[c['nx']:]; kx=s.Xk[len(s.Xk)-len(s.Xa)+c['nx']:]; c['nx']=len(s.Xa); c['X']=[np.vstack([x,s.ex_(new,ds)]) for x,ds in zip(c['X'],S)]; c['kx']+=kx
        mx=np.array([s.okp(z,e0,e1,tw) if k==0 or z[0]!=0 or z[1]>=3-1e-9 else False for z in c['kx']],bool); ne=max(2,min(9,int((e1-e0)/.01)+2)); X_=sorted(set(list(np.linspace(e0,e1,ne) if e1>e0 else [e0])+([z[1] for z in c['kx'] if z[0]==0 and e0-1e-9<=z[1]<=e1+1e-9] if k!=0 else []))); E={ds:[s.blk(0,x+k*(ds-ds0)) for x in X_] for ds in S}
        ex=[np.vstack([x[mx] if len(x) else x,s.ex_(E[ds],ds)]) for x,ds in zip(c['X'],S)]; nF=len(c['F'][0]); ac=s.act
        if ac is None or len(ac)!=nF: ac=np.zeros(nF,bool); ac[::6]=True; ac[-(s.nG0+2):]=True
        for _ in range(14):
            Q=np.vstack([np.vstack([f[ac],e]) for f,e in zip(c['F'],ex)]); t,b,ub,it=ipm(Q,max(stop,1e-12)); s.ub=ub
            if b is None or t<stop: break
            v=np.min([f@b for f in c['F']],axis=0)
            if not (v<.3*t).any(): break
            ac=ac|(v<.6*t)
        s.act=ac; return (t,None) if b is None or t<stop else (t,b)
def prove(F,C,d0,h,e0,e1,stop=3e-8,tries=8,pr=(300,220),k=fmpq(0)):
    for q in range(tries):
        ctx.prec=pr[0]; t,b=F.solve(fl(d0),fl(h),fl(e0),fl(e1),stop,fl(k))
        if b is None: return None,t,q
        al=F.alpha(b); ctx.prec=pr[1]
        if C.check(al,d0,h,e0,e1,k): return al,t,q
        if C.fail=='identity': return None,t,q
        ctx.prec=pr[0]
        for x in (C.fails or [C.fail]): F.add(x)
    return None,t,tries
if __name__=='__main__':
    L,ES=int(sys.argv[1]),int(sys.argv[2]); P={15:(300,220),19:(340,260)}[L]; ctx.prec=P[0]; t0=time.time(); F=CountFinder(L,ES).ready(); C=CountChecker(L,ES,P[1]); print(F.N,'equations, ready %.0f s'%(time.time()-t0),flush=True)
    for a in sys.argv[3:]:
        d0,h,e0,e1=(dec2(x) for x in a.split(',')); t1=time.time(); al,t,q=prove(F,C,d0,h,e0,e1,pr=P); print(a,'PROVED' if al is not None else 'not proved','t %.1e rounds %d fail %s  %.0f s'%(t,q,str(C.fail)[:50],time.time()-t1),flush=True)
