"""onefind.py out.json 15|19 [four] a-b a-b ...    search (ordinary numbers) for certificates with the single assumption (T), with "four" also (F): spin 4 from 5.02 on; proved by onecheck.OneChecker; a range that does not go in one piece is cut in two"""
import sys, os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); sys.path.insert(1,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from countfind import *
from onecheck import OneChecker
PR={15:(300,220),19:(340,260)}
class OneFinder(TailFinder):
    g2=5.5; g4=5.
    def ready(s):
        T=s.T
        def blk(l,D):
            i=[q for q in range(len(T.l)) if T.l[q]==l and T.a[q]-1e-12<=D<=T.b[q]+1e-12 and T.b[q]>T.a[q]][0]; x=arb(float(D))-arb((T.lo[i]+T.hi[i])/2); return [sum((r[q].mid()*x**q for q in range(T.K)),arb(0)).mid() for r in T.c[i]]
        s.blk=blk; s.raw(); s.id0=[T.id[0,i] for i in range(len(T.ix))]; s.fo=None; return s
    def ok1(s,k):
        l,d=k
        if l==-1: return d[1]>=2*s.ES-1e-9 or d[1]+.5-d[0]**.5*d[1]>=.5-1e-6
        return d>=s.g2-1e-9 or abs(d-3)<1e-9 if l==2 else d>=s.g4-1e-9 if l==4 else True
    def solve(s,ds0,h,stop):
        S=[ds0-h,ds0+h] if h>0 else [ds0]; key=(tuple(S),s.g2); c=s.fo
        if c is None or c['key']!=key:
            m=np.array([D>=s.g2-1e-9 or abs(D-3)<1e-9 if l==2 else D>=s.g4-1e-9 if l==4 else True for l,D in zip(s.pl,s.pD)],bool); add=[s.blk(2,s.g2+1e-12+d) for d in (0.,.003,.01,.03,.06)]+[s.blk(l,(s.g4 if l==4 else l+1)+d+1e-12) for l in range(4,33,2) for d in (0.,.003,.01,.02,.03,.04)]+[s.blk(0,3.),s.id0]
            G=[r for r,k in zip(s.Pa,m) if k]+list(s.Ra)+add; c=s.fo=dict(key=key,F=[s.ex_(G,ds) for ds in S],nx=0,X=[np.zeros((0,s.N)) for _ in S],kx=[],na=len(add)); s.ao=None
        if len(s.Xa)>c['nx']:
            new=s.Xa[c['nx']:]; kx=s.Xk[len(s.Xk)-len(s.Xa)+c['nx']:]; c['nx']=len(s.Xa); c['X']=[np.vstack([x,s.ex_(new,ds)]) for x,ds in zip(c['X'],S)]; c['kx']+=kx
        mx=np.array([s.ok1(z) for z in c['kx']],bool); ex=[x[mx] if len(x) else x for x in c['X']]; nF=len(c['F'][0]); ac=s.ao
        if ac is None or len(ac)!=nF: ac=np.zeros(nF,bool); ac[::6]=True; ac[-c['na']:]=True
        for _ in range(15):
            Q=np.vstack([np.vstack([f[ac],e]) for f,e in zip(c['F'],ex)]); t,b,ub,it=ipm(Q,max(stop,1e-12)); s.ub=ub
            if b is None or t<stop: break
            v=np.min([f@b for f in c['F']],axis=0)
            if not (v<.3*t).any(): break
            ac=ac|(v<.6*t)
        s.ao=ac; return (t,None) if b is None or t<stop else (t,b)
def prove1(F,C,L,d0,h,stop=3e-9,tries=10):
    for q in range(tries):
        ctx.prec=PR[L][0]; t,b=F.solve(fl(d0),fl(h),stop)
        if b is None: return None,t,q
        al=F.alpha(b); ctx.prec=PR[L][1]
        if C.check(al,d0,h): return al,t,q
        if C.fail=='identity': return None,t,q
        ctx.prec=PR[L][0]
        for x in (C.fails or [C.fail]): F.add(x)
    return None,t,tries
if __name__=='__main__':
    f=sys.argv[1]; L=int(sys.argv[2]); four=sys.argv[3]=='four'; todo=[tuple(dec2(v) for v in a.split('-')) for a in sys.argv[(4 if four else 3):]][::-1]; t0=time.time(); ctx.prec=PR[L][0]; F=OneFinder(L,{15:50,19:60}[L]).ready(); C=OneChecker(L,{15:50,19:60}[L],PR[L][1])
    if four: F.g4=5.02; C.G4=fmpq(251,50)
    print(F.N,'equations, ready %.0f s'%(time.time()-t0),flush=True); out=[]; bad=[]
    while todo:
        a,b=todo.pop(); d0,h=(a+b)/2,(b-a)/2; al,t,q=prove1(F,C,L,d0,h)
        if al is not None: out.append(dict(L=L,d0=st(d0),h=st(h),only='T and F' if four else 'T',al=[[int(z) for z in u.man_exp()] for u in al],t=float(t))); print('ds %.7f..%.7f PROVED  t %.1e  rounds %d  %.0f s'%(fl(a),fl(b),t,q,time.time()-t0),flush=True)
        elif fl(b-a)<(5e-6 if L==19 else 2.6e-5): bad.append([st(a),st(b)]); print('ds %.7f..%.7f open  t %.1e fail %s  %.0f s'%(fl(a),fl(b),t,str(C.fail)[:50],time.time()-t0),flush=True)
        else: m=(a+b)/2; todo+=[(m,b),(a,m)][::-1] if False else [(a,m),(m,b)]; print('   cut %.7f..%.7f  t %.1e fail %s  %.0f s'%(fl(a),fl(b),t,str(C.fail)[:50],time.time()-t0),flush=True)
        json.dump(dict(cert=out,bad=bad),open(f,'w'))
    print('certificates',len(out),'open',len(bad),'%.0f s'%(time.time()-t0))
