"""newfind.py   search with about 30 digits for certificates that newcheck.NewChecker accepts.  Nothing in a proof rests on this file.
python3 newfind.py L ES test  lo hi g4/g0/ds,ds,...                                which sizes are closed at a single point
python3 newfind.py L ES right|left out.json g4 g0 start step smallest end          walk downwards or upwards, certificates join without a gap"""
import sys, os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); sys.path.insert(1,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from onefind import *
from newcheck import *
import ctypes
HERE_=os.path.dirname(os.path.abspath(__file__)); LIB=ctypes.CDLL(next(f for f in (os.path.join(HERE_,'ipmdd.so'),os.path.join(HERE_,'simplex','ipmdd.so')) if os.path.exists(f))); DP=ctypes.POINTER(ctypes.c_double)
def ipmq(H,Lo,tmin,good=.5,its=200,verbose=0):
    """largest t with (H+Lo) b >= t, |b_i| <= 1, about 30 digits (ipmdd.c)"""
    n,N=H.shape; H=np.ascontiguousarray(H,dtype=np.float64); Lo=np.ascontiguousarray(Lo,dtype=np.float64); bh,bl=np.zeros(N),np.zeros(N); t,ub=ctypes.c_double(),ctypes.c_double(); p=lambda a: a.ctypes.data_as(DP)
    it=LIB.ipmdd(n,N,p(H),p(Lo),ctypes.c_double(tmin),ctypes.c_double(good),its,p(bh),p(bl),ctypes.byref(t),ctypes.byref(ub),verbose); return t.value,(bh,bl) if t.value>0 else None,ub.value,it
LD=np.longdouble
def ldarr(M):
    """matrix of balls -> numbers with 64 binary digits"""
    H=np.empty((M.nrows(),M.ncols())); Lo=np.empty_like(H)
    for i in range(M.nrows()):
        for j in range(M.ncols()): x=M[i,j]; h=float(x); H[i,j]=h; Lo[i,j]=float(x-arb(h))
    return H.astype(LD)+Lo
class NewFinder:
    XI=(-1.,0.,1.); verbose=0
    def __init__(s,C,a,b,nodes=8,ref=.5181,pr=(320,260)):
        t0=time.time(); s.C=C; L=C.L; n=len(C.ix); K=C.K; s.pr=pr; ctx.prec=pr[0]; s.g2,s.g4,s.g0=5.5,5.,.5; R=[]; s.pl=[]; s.pD=[]; s.ci=np.zeros((len(C.cells),len(s.XI)),int)
        for c,(l,lo,hi) in enumerate(C.cells):
            o=C.off[c]
            if lo==hi: R.append([C.C[o,i].mid() for i in range(n)]); s.pl.append(l); s.pD.append(float(lo)); s.ci[c]=len(R)-1; continue
            m,w=(lo+hi)/2,(hi-lo)/2; X=arb_mat([[(arb(w)*arb(x))**q for q in range(K)] for x in s.XI])*arb_mat([[C.C[o+q,i].mid() for i in range(n)] for q in range(K)])
            for k,x in enumerate(s.XI):
                R.append([X[k,i].mid() for i in range(n)]); s.pl.append(l); s.pD.append(float(m)+float(w)*x); s.ci[c,k]=len(R)-1
        s.nP=len(R); s.pl=np.array(s.pl); s.pD=np.array(s.pD); s.tw=np.full(len(R),99.); E0=C.ES; s.id0=[x.mid() for x in gterm(L,C.G,arb(0),arb(0))]
        for E in np.concatenate([np.arange(E0,E0+20,1.),np.arange(E0+20,2*E0+1,4.)]):
            for d in (0.,.25,.5,.75):
                for j in range(0,int(E+d-.5)+1):
                    if E+d-j<4 or (d==0. and (E-j<12 or j%6==0)): R.append([x.mid() for x in gterm(L,C.G,arb(E+d),arb(j*(j+1)))]); s.tw=np.append(s.tw,E+d-j)
        for E in (E0,E0+.25,E0+1.,E0+3.):                # close to the border of the tables every j
            for j in range(0,int(E-3)):
                if E-j>=12 and (j%6 or E!=int(E)): R.append([x.mid() for x in gterm(L,C.G,arb(float(E)),arb(j*(j+1)))]); s.tw=np.append(s.tw,E-j)
        for e in [1,1.05,1.12,1.25,1.45,1.8,2.4,3.5,6,12,40,1000,1e6]:
            for r in (1-np.cos(np.linspace(0,np.pi,6*(L//2)+9)))/2:
                E=arb(2*E0*e); R.append([x.mid() for x in gterm(L,C.G,E,arb(float(r))**2*E*E-arb(1)/4)]); s.tw=np.append(s.tw,99.)
        U,s.nR=s.unitn(R); M,odd,_=fmap(L,arb(ref)); F=unit(arb_mat([[U[i,j] for j in range(n)] for i in range(s.nP)])*arb_mat(M).transpose()); s.LiT=chol(F.transpose()*F).inv().transpose(); s.N=len(odd)
        s.nodes=[(a+b)/2+(b-a)/2*math.cos(math.pi*(k+.5)/nodes) for k in range(nodes)]; s.Wk=[s.W(x) for x in s.nodes]; s.FK=[ldarr(U*w) for w in s.Wk]; s.Xr=[]; s.Xk=[]; s.XK=[np.zeros((0,s.N),LD) for _ in s.nodes]; s.act=None; s.XG=np.linspace(-1,1,33); print('finder ready: %d equations, %d rows, %.0f s'%(s.N,len(R),time.time()-t0),flush=True)
        nx=len(s.XI); V=np.vander(np.array(s.XI),nx,increasing=True); s.lag=np.vander(s.XG,nx,increasing=True)@np.linalg.inv(V); s.xpow=np.vander(s.XG,K,increasing=True); s.off=np.array(C.off); s.wid=(C.cb-C.ca)/2
    def W(s,ds): M,_,_=fmap(s.C.L,arb(ds)); return arb_mat([[x.mid() for x in r] for r in tab(arb_mat(M).transpose()*s.LiT)])
    def unitn(s,R):
        o=[]; nr=[]
        for r in R: v=sum((x*x for x in r),arb(0)).sqrt(); o.append([(x/v).mid() for x in r]); nr.append(float(v))
        return arb_mat(o),np.array(nr)
    def wt(s,ds):
        x=np.array(s.nodes,LD); w=np.ones(len(x),LD)
        for i in range(len(x)):
            for j in range(len(x)):
                if i!=j: w[i]*=(LD(ds)-x[j])/(x[i]-x[j])
        return w
    def at(s,ds,FK):
        w=s.wt(ds); F=sum(a*f for a,f in zip(w,FK)); nr=np.sqrt((F*F).sum(axis=1)); return F/nr[:,None],nr
    def low(s,l): return s.g0 if l==0 else s.g2 if l==2 else s.g4 if l==4 else l+1.
    def okp(s,l,D): return D>=s.low(l)-1e-9 or (l==2 and abs(D-3)<1e-9)
    def cellrow(s,c,D):
        """partial sum of cell c at size D (neighbouring cells hold different numbers of layers, so the cell has to be named)"""
        C=s.C; _,lo,hi=C.cells[c]; x=arb(float(D))-arb((lo+hi)/2); o=C.off[c]; n=len(C.ix); X=arb_mat([[x**q for q in range(C.K)]])*arb_mat([[C.C[o+q,i].mid() for i in range(n)] for q in range(C.K)]); return [X[0,i].mid() for i in range(n)]
    def cellsof(s,l,D): return [c for c in range(len(s.C.cells)) if s.C.cl[c]==l and s.C.ca[c]-1e-12<=D<=s.C.cb[c]+1e-12 and s.C.cb[c]>s.C.ca[c]]
    def addrows(s,R,keys):
        if not R: return
        U,_=s.unitn(R); s.XK=[np.vstack([x,ldarr(U*w)]) for x,w in zip(s.XK,s.Wk)]; s.Xk+=keys
    def addfield(s,L_):
        """L_: list of (cell, size)"""
        new=[(c,D) for c,D in L_ if (c,round(D,9)) not in s.seen]; s.seen|={(c,round(D,9)) for c,D in new}; s.addrows([s.cellrow(c,D) for c,D in new],[(s.C.cl[c],D) for c,D in new])
    def rules(s,g4,g0,eb=None):
        """eb=(e0,k0,e1,k1): see newcheck.py (E)"""
        s.g4,s.g0=fl(g4),fl(g0); s.C.G4,s.C.G0=g4,g0; s.Xk=[]; s.XK=[np.zeros((0,s.N),LD) for _ in s.nodes]; s.seen=set(); s.act=None; s.eb=s.C.eb=None
        s.addrows([s.id0],[('id',0)]); s.addfield([(c,D) for l,D in [(2,s.g2+d) for d in (0.,.003,.01,.03,.06)]+[(l,s.low(l)+d) for l in range(4,61,2) for d in (0.,.003,.01,.02,.03,.035,.04,.05)]+[(0,s.g0+d) for d in (0.,.01)] for c in s.cellsof(l,D)])
        s.mask=np.array([s.okp(l,D) for l,D in zip(s.pl,s.pD)]+[t>=min(1.,s.g0)-1e-9 for t in s.tw[s.nP:]],bool); s.zero=np.array(list(s.pl==0)+[False]*(len(s.tw)-s.nP),bool); s.size=np.concatenate([s.pD,np.full(len(s.tw)-s.nP,99.)]); s.border(eb)
    def border(s,eb):
        s.eb=eb; s.C.eb=eb
    def e_at(s,h,u):
        """borders at the place u, a little wider: the strict check cuts the interval into at most 16 pieces with fixed borders"""
        e0,k0,e1,k1=(fl(x) for x in s.eb); return e0+k0*float(h)*(u-.15),e1+k1*float(h)*(u+.15)
    def oks(s,D,h,u):
        """allowed sizes of fields with spin 0 at the place u"""
        if s.eb is None: return np.ones(np.shape(D),bool)
        a,b=s.e_at(h,u); return ((D>=a-1e-9)&(D<=b+1e-9))|(D>=3-1e-9)
    def okx(s,k,h,u):
        if k[0]=='id': return True
        if k[0]=='E': return k[1][1]>=2*s.C.ES-1e-9 or k[1][1]+.5-k[1][0]**.5*k[1][1]>=min(1.,s.g0)-1e-6
        return s.okp(*k) and (k[0]!=0 or bool(s.oks(k[1],h,u)))
    def solve(s,ds0,h,stop,line=True,good=.5,rounds=14,log=False):
        U=[0.] if h==0 else [-1.,1.,0.]; S=[float(ds0)+u*float(h) for u in U]; ln=line and h>0; A=[s.at(x,s.FK) for x in S]; nr=[n for _,n in A]; nu=len(U); idx=[np.where(s.mask&(~s.zero|s.oks(s.size,h,u)))[0] for u in U]; Fs=[f[i] for (f,_),i in zip(A,idx)]; ac=[]
        for i in idx:
            m=np.zeros(len(i),bool); m[::9]=True
            if s.act is not None: m=s.act[i].copy(); m[::25]=True
            ac.append(m)
        if s.eb is None: Bs=[np.zeros((0,s.N),LD)]*nu
        else:                                            # rows at the border and close to it
            Bs=[]
            for x,u in zip(S,U):
                e0,e1=s.e_at(h,u); L_=[(c,D) for d in (0.,.0001,.0005,.002,.006,.02) for D in {e0+d,e1-d} if max(s.g0,e0)-1e-12<=D<=e1+1e-12 for c in s.cellsof(0,D)]+[(c,3.+d) for d in (0.,.02) for c in s.cellsof(0,3.+d)]; W_,_=s.unitn([s.cellrow(c,D) for c,D in L_]); Bs.append(s.at(x,[ldarr(W_*w) for w in s.Wk])[0])
        wide=lambda M,u: np.hstack([M,LD(u)*M]) if ln else M
        for r in range(rounds):
            Xs=[s.at(x,s.XK)[0][np.array([s.okx(k,h,u) for k in s.Xk],bool)] for x,u in zip(S,U)]; t1=time.time()
            for q in range(20):
                G=np.vstack([wide(np.vstack([f[m],x,e]),u) for f,m,x,e,u in zip(Fs,ac,Xs,Bs,U)]); H=G.astype(np.float64); Lo=(G-H).astype(np.float64); t,b,ub,it=ipmq(H,Lo,stop,good,verbose=s.verbose); s.ub,s.nit,s.rows=ub,it,len(G)
                if b is None or t<stop: return t,None
                z=b[0].astype(LD)+b[1]; v=[wide(f,u)@z for f,u in zip(Fs,U)]
                if not any((y<.3*t).any() for y in v): break
                ac=[m|(y<.6*t) for m,y in zip(ac,v)]
            t2=time.time(); zb=[arb(float(x))+arb(float(y)) for x,y in zip(*b)]; al=lambda q: [arb(x[0].mid()) for x in tab(s.LiT*arb_mat([[y] for y in q]))]; a0,a1=al(zb[:s.N]),al(zb[s.N:]) if ln else None; new,worst=s.oracle(zb,S,U,ln,nr,t,h)
            if log: print('      round %d t %.1e (bound %.1e) rows %d steps %d %.0f s; new places %d, worst %.2f %.0f s'%(r,t,ub,s.rows,it,t2-t1,len(new),worst,time.time()-t2),flush=True)
            if not new or worst>.25: break
            s.addfield(new)
        full=np.zeros(len(s.mask),bool)
        for i,y in zip(idx,v): full[i]|=np.asarray(y<6*t,bool)
        s.act=full; return t,(a0,a1)
    def oracle(s,zb,S,U,ln,nr,t,h):
        """places inside the cells where the functional is smaller than half of t (relative to the length of the row)"""
        C=s.C; N=s.N; cols=[]
        for x,u in zip(S,U): cols.append([y[0] for y in tab(s.W(x)*arb_mat([[(p+arb(u)*q).mid()] for p,q in zip(zb[:N],zb[N:])] if ln else [[p] for p in zb]))])
        V=C.C*arb_mat([[c[i].mid() for c in cols] for i in range(len(cols[0]))]); K=C.K; nc=len(C.cells); T=np.zeros((nc,K,len(S)))
        for c in range(nc):
            if C.cb[c]>C.ca[c]:
                o=C.off[c]
                for q in range(K):
                    for k in range(len(S)): T[c,q,k]=float(V[o+q,k])
        T*=(s.wid[:,None]**np.arange(K))[:,:,None]; val=np.einsum('xq,cqk->cxk',s.xpow,T); new=[]; mn=np.full((nc,len(s.XG)),np.inf); D=(C.ca+C.cb)[:,None]/2+s.wid[:,None]*s.XG; lo=np.array([s.low(l) for l in C.cl])[:,None]; z0=np.array([l==0 for l in C.cl])[:,None]
        for k in range(len(S)): ln_=np.log(s.nR[s.ci]*nr[k].astype(float)[s.ci]); mn=np.minimum(mn,np.where(~z0|s.oks(D,h,U[k]),val[:,:,k]/np.exp(ln_@s.lag.T),np.inf))
        mn=np.where((D>=lo-1e-12)&(s.wid[:,None]>0),mn,np.inf); worst=mn.min()/t
        for c,i in zip(*np.where(mn<.5*t)):
            if (i==0 or mn[c,i]<=mn[c,i-1]) and (i==len(s.XG)-1 or mn[c,i]<=mn[c,i+1]):
                d=D[c,i]
                if 0<i<len(s.XG)-1 and np.isfinite(mn[c,i-1]) and np.isfinite(mn[c,i+1]):          # vertex of the parabola through three points
                    p,q,r=mn[c,i-1],mn[c,i],mn[c,i+1]; e=p-2*q+r
                    if e>0: d+=.5*(p-r)/e*(D[c,1]-D[c,0])
                new.append((int(c),float(d)))
        return new,worst
def provenew(F,d0,h,stop=1e-13,tries=5,line=True,log=False):
    C=F.C
    for q in range(tries):
        ctx.prec=F.pr[0]; t,A=F.solve(fl(d0),fl(h),stop,line,log=log)
        if A is None: return None,t,q
        ctx.prec=F.pr[1]; t1=time.time(); ok=C.check(A[0],A[1],d0,h)
        if log: print('      strict check: %s  open places %d %s  %.0f s'%(ok,len(C.fails),str(C.fails[:2])[:90],time.time()-t1),flush=True)
        if ok: return A,t,q
        if C.fail=='identity': return None,t,q
        ctx.prec=F.pr[0]; F.addfield([(f[3],f[2]) for f in C.fails if f[0]=='field']); E=[f for f in C.fails if f[0]=='tail']; F.addrows([[x.mid() for x in gterm(C.L,C.G,arb(float(f[2])),arb(f[1])*arb(float(f[2]))**2-arb(1)/4)] for f in E],[('E',(float(f[1]),float(f[2]))) for f in E])
    return None,t,tries
def walk3(F,out,g4,g0,x,step,sm,down,end,t0=0.,log=False,stop=1e-13,grow=1.5,line=True):
    res=[]; F.rules(g4,g0)
    while step>=sm and (x>end if down else x<end):
        step=min(step,x-end if down else end-x); d0,h=(x-step/2 if down else x+step/2),step/2; A,t,q=provenew(F,d0,h,stop=stop,log=log,line=line); print('ds %.8f..%.8f %s t %.1e  %s %.0f s'%(fl(d0-h),fl(d0+h),'PROVED' if A is not None else 'not',t,str(getattr(F.C,'fails',[])[:1])[:60] if A is None else '',time.time()-t0),flush=True)
        if A is not None: res.append(dict(L=F.C.L,ES=F.C.ES,d0=st(d0),h=st(h),g2=st(F.C.G2),g4=st(g4),g0=st(g0),a0=[[int(z) for z in u.man_exp()] for u in A[0]],a1=[[int(z) for z in u.man_exp()] for u in A[1]] if A[1] else None,t=float(t))); x=x-step if down else x+step; json.dump(dict(cert=res),open(out,'w')); step=fmpq(round(fl(step)*grow*10**8),10**8)
        else: step=fmpq(round(fl(step)*.5*10**8),10**8)
    print('END %.8f'%fl(x),len(res),'certificates %.0f s'%(time.time()-t0),flush=True); return x
if __name__=='__main__':
    GAP2=[a[4:] for a in sys.argv if a.startswith('gap=')]; GAP2=dec2(GAP2[0]) if GAP2 else fmpq(11,2); log='log' in sys.argv; sys.argv=[a for a in sys.argv if a!='log' and not a.startswith('gap=')]
    L,ES,mode=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]; t0=time.time()
    if mode=='test':
        a,b=float(sys.argv[4]),float(sys.argv[5]); C=NewChecker(L,ES,260); C.G2=GAP2; print('tables ready %.0f s, gap behind T'%(time.time()-t0),fl(GAP2),flush=True); F=NewFinder(C,a,b); F.g2=fl(GAP2)
        for v in sys.argv[6:]:
            g4,g0,Ls=v.split('/'); F.rules(dec2(g4),dec2(g0))
            for ds in Ls.split(','): t1=time.time(); t,A=F.solve(float(ds),0.,1e-17,log=False); print('spin 4 >= %s  spin 0 >= %s  ds %s  %s  (limit %.1e) rows %d %.0f s'%(g4,g0,ds,'open' if A is None else 'closed, t %.1e'%t,F.ub,F.rows,time.time()-t1),flush=True)
    else:
        out=sys.argv[4]; g4,g0,x,step,sm,end=(dec2(v) for v in sys.argv[5:11]); C=NewChecker(L,ES,260); C.G2=GAP2; print('tables ready %.0f s, gap behind T'%(time.time()-t0),fl(GAP2),flush=True); a,b=sorted((fl(x),fl(end))); F=NewFinder(C,a-1e-5,b+1e-5); F.g2=fl(GAP2); walk3(F,out,g4,g0,x,step,sm,mode=='right',end,t0=t0,log=log)
