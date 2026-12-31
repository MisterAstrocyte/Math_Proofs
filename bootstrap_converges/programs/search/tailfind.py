"""Search (floating point, nothing rests on it) for functionals that use the known high fields; what it finds is proved by tail.TailChecker."""
import sys, os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); sys.path.insert(1,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
import sys, time, json
from tail import *
from find import *
class TailFinder(Finder):
    def setup(s,mult=1.0,tab_=None,ref=None):
        T=s.T; s.f=lambda X: np.array([[float(x) for x in r] for r in s.tabf(X)]); s.mult=mult
        def blk(l,D):
            i=[q for q in range(len(T.l)) if T.l[q]==l and T.a[q]-1e-12<=D<=T.b[q]+1e-12 and T.b[q]>T.a[q]][0]; x=arb(float(D))-arb((T.lo[i]+T.hi[i])/2); return [sum((r[q].mid()*x**q for q in range(T.K)),arb(0)).mid()*(arb(2)**(-arb(float(D)))).mid()*arb(norm(l)).mid() for r in T.c[i]]
        n=len(T.ix); base=[T.id[0,i] for i in range(n)]; s.dirs=[]
        for l,D,eD,f,ef in (tab_ or table()):
            l=int(l); F=blk(l,D); base=[u+f*f*v for u,v in zip(base,F)]
            if ef: s.dirs.append([2*f*ef*mult*v for v in F])
            if eD: G=blk(l,D+1e-5); s.dirs.append([f*f*eD*mult*(p-q)*1e5 for p,q in zip(G,F)])
        s.base=base; s.blk=blk; s.idr=[base]; s.D=s.f(s.dirs)
    def tabf(s,X): return tab(unit(unit(arb_mat([[x.mid() for x in r] for r in X]))*s.Ai.transpose()))
    def rowmask(s,scal,gap2):
        e=1e-9; m=np.zeros(len(s.pl),bool)
        for i,(l,D) in enumerate(zip(s.pl,s.pD)):
            if l==0: m[i]=any(float(a)-e<=D<=float(b)+e for a,b in scal)
            elif l==2: m[i]=D>=float(gap2)-e
            else: m[i]=D>=(l+GAP-e if l<=32 else l+1-e)
        return m
    def extra2(s,scal,gap2):
        o=[]
        for v,(l,d) in zip(s.X,s.Xk):
            tw=min(1.0,min(float(a) for a,_ in scal)) if scal else 1.0
            if (l==-1 and (d[1]>=2*s.ES-1e-9 or d[1]+0.5-d[0]**0.5*d[1]>=tw-1e-6)) or (l>=4 and d>=(l+GAP-1e-9 if l<=32 else 0)) or (l==2 and d>=float(gap2)-1e-9) or (l==0 and any(float(a)-1e-9<=d<=float(b)+1e-9 for a,b in scal)): o.append(v)
        return np.array(o).reshape(-1,s.P.shape[1])
    def raw(s):
        """all fixed rows as balls (unit length), kept once: samples of the cells and of the high layers"""
        if hasattr(s,'Pa'): return
        T=s.T; L,ES=s.L,s.ES; R=[]; E1=2*ES
        for q in range(2*(E1-ES)+1):
            E=ES+q/2
            for j in range(0,int(E)+1):
                if E-j>=0.5: R.append([x.mid() for x in gterm(L,T.G,arb(E),arb(j*(j+1)))])
        for e in [1,1.05,1.12,1.25,1.45,1.8,2.4,3.5,6,12,40,1000,1e6]:
            for r in (1-np.cos(np.linspace(0,np.pi,6*(L//2)+9)))/2:
                E=arb(E1*e); R.append([x.mid() for x in gterm(L,T.G,E,arb(float(r))**2*E*E-arb(1)/4)])
        s.Pa=tab(unit(T.P)); s.Ra=tab(unit(arb_mat(R))); s.Xa=[]; s.wc={}; s.fc={}
    def W_(s,ds):
        if ds not in s.wc:
            M,_,_=fmap(s.L,arb(ds)); s.wc[ds]=arb_mat([[x.mid() for x in r] for r in tab(arb_mat(M).transpose()*s.LiT)])
        return s.wc[ds]
    def ex_(s,rows,ds):
        """rows at ds in the basis of beta, computed with balls, unit length, then rounded"""
        Y=arb_mat([[x.mid() for x in r] for r in rows])*s.W_(ds); return np.array([[float(x) for x in r] for r in tab(unit(Y))])
    def add(s,fail):
        Finder.add(s,fail); T=s.T
        if fail[0]=='field':
            _,l,D=fail; i=[q for q in range(len(T.l)) if T.l[q]==l and T.a[q]-1e-9<=D<=T.b[q]+1e-9][0]; x=arb(float(D))-arb((T.lo[i]+T.hi[i])/2); s.Xa.append([sum((r[q].mid()*x**q for q in range(T.K)),arb(0)).mid() for r in T.c[i]])
        else:
            _,rho,E=fail; E=float(E); s.Xa.append([x.mid() for x in gterm(s.L,T.G,arb(E),arb(rho)*arb(E)**2-arb(1)/4)])
    def solve2(s,ds0,h,scal,gap2=3,rounds=8):
        """LP at the two ends of the interval; every row is computed with balls and only then rounded"""
        s.raw(); tw=min(1.0,min(float(a) for a,_ in scal)) if scal else 1.0; ends=sorted({float(x) for ab in scal for x in ab if .5<float(x)<s.ES}); S=[ds0-h,ds0+h] if h>0 else [ds0]
        key=(tuple(S),str(scal),float(gap2))
        if s.fc.get('key')!=key:
            m=s.rowmask(scal,gap2); G=[r for r,k in zip(s.Pa,m) if k]+[r for r,k in zip(s.Ra,s.tw>=tw-1e-9) if k]+[s.blk(0,x) for x in ends]+[s.blk(l,l+GAP+d) for l in range(4,33,2) for d in (0.,.002,.01,.03)]; s.fc=dict(key=key,F=[s.ex_(G,ds) for ds in S],nx=0,X=[np.zeros((0,s.N)) for _ in S],mx=[])
        c=s.fc
        if len(s.Xa)>c['nx']:
            new=s.Xa[c['nx']:]; kx=s.Xk[len(s.Xk)-len(s.Xa)+c['nx']:]; c['nx']=len(s.Xa)
            c['X']=[np.vstack([x,s.ex_(new,ds)]) for x,ds in zip(c['X'],S)]; c['mx']+=[s.okx(k,scal,gap2,tw) for k in kx]
        mx=np.array(c['mx'],bool); D=arb_mat([[x.mid() for x in r] for r in s.dirs])*s.W_(ds0)
        for r in range(rounds):
            nF=len(c['F'][0]); ac=getattr(s,'act',None)
            if ac is None or len(ac)!=nF: ac=np.zeros(nF,bool); ac[::6]=True; ac[-4*15-len(ends):]=True
            ex=[np.vstack([x[mx] if len(x) else x,s.ex_(s.idr,ds)]) for x,ds in zip(c['X'],S)]
            for _ in range(12):                     # active rows only; all others are tested afterwards and join if they are violated
                Q=np.vstack([np.vstack([f[ac],e]) for f,e in zip(c['F'],ex)]); t,b,ub,it=ipm(Q,max(s.stop,1e-12)); s.ub=ub
                if b is None or t<s.stop: break
                v=np.min([f@b for f in c['F']],axis=0); bad=v<0.3*t
                if not bad.any(): break
                ac=ac|(v<0.6*t)
            s.act=ac
            if b is None or t<s.stop: return t,None
            be=arb_mat([[arb(float(x))] for x in b]); g=D*be; new=[u.mid() for u in s.base]
            for i,d in enumerate(s.dirs):
                q=1 if g[i,0].mid()>0 else -1; new=[u-q*v for u,v in zip(new,d)]
            val=min(float((s.ex_([new],ds)@b)[0]) for ds in S)
            if val>0.3*t: return t,b
            s.idr.append(new)
        return val,None
    def okx(s,k,scal,gap2,tw):
        l,d=k
        return bool((l==-1 and (d[1]>=2*s.ES-1e-9 or d[1]+0.5-d[0]**0.5*d[1]>=tw-1e-6)) or (l>=4 and d>=(l+GAP-1e-9 if l<=32 else 0)) or (l==2 and d>=float(gap2)-1e-9) or (l==0 and any(float(a)-1e-9<=d<=float(b)+1e-9 for a,b in scal)))
def prove2(F,C,ds,h,scal,gap2=3,tmin=2e-7,tries=25,pr=(260,220)):
    """ds, h: fmpq; scal: allowed intervals for spin 0"""
    F.stop=tmin; t=-1
    for q in range(tries):
        ctx.prec=pr[0]; t,b=F.solve2(float(ds),float(h),scal,gap2)
        if b is None: return None,t,q
        al=F.alpha(b); ctx.prec=pr[1]
        if C.check(al,ds,h,scal,F.mult,gap2): return al,t,q
        if C.fail=='identity': return None,t,q
        ctx.prec=pr[0]
        for x in (C.fails or [C.fail]): F.add(x)
    return None,t,tries
ALL=[(fmpq(1,2),fmpq(10**6))]
if __name__=='__main__':
    L,ES=int(sys.argv[1]),int(sys.argv[2]); mult=float(sys.argv[3]); t0=time.time(); ctx.prec=260; F=TailFinder(L,ES); F.setup(mult); print('ready %.0f s'%(time.time()-t0),F.N,'equations',flush=True)
    # test of the normalisation: table and known low fields together must nearly solve the equation
    low=[(0,1.412625,1.0518537),(0,3.82968,.053012),(0,6.8956,.0007338),(0,7.2535,.000162),(2,3.,.32613776),(2,5.50915,.0105745),(2,7.0758,.0004773)]; b=[x for x in F.base]
    for l,D,f in low: b=[u+arb(f*f)*v for u,v in zip(b,F.blk(l,D+1e-13))]
    M,odd,_=fmap(L,arb(.5181489)); r0=arb_mat([[F.T.id[0,i] for i in range(len(F.T.ix))]])*arb_mat(M).transpose(); r=arb_mat([[x.mid() for x in b]])*arb_mat(M).transpose(); print('sum rule (identity | everything):',[(odd[i],'%.3g'%float(r0[0,i]),'%.1e'%float(r[0,i])) for i in range(min(8,len(odd)))])
    F.stop=1e-9
    for ds in [.5,.502,.505,.508,.511,.514,.516,.517,.518,.5185,.519,.52,.522,.525,.53,.535,.54,.56,.6,.7,.8]:
        F.idr=[F.base]; t,b=F.solve2(ds,0,ALL); print('ds %.4f  %s  t %.2e (limit %.1e) rounds %d  %.0f s'%(ds,'EXCLUDED' if b is not None else 'open',t,F.ub,len(F.idr),time.time()-t0),flush=True)
