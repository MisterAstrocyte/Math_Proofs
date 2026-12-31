"""cover.py: finds functionals with linear programming (ordinary numbers), rounds them to rational numbers and lets ball.py prove them.  Splits boxes until everything is covered.
usage: cover.py L H c0 G0 G2 out.json s0 s1 e0 e1 [s0 s1 e0 e1 ...]      (all numbers as fractions)"""
import os,sys,json,time
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, lpc
from scipy.optimize import linprog
from flint import fmpq
import ball as bl
Q=lambda t: fmpq(*[int(v) for v in (t.split('/')+['1'])[:2]]) if isinstance(t,str) else fmpq(t)
F=lambda q: float(q.p)/float(q.q)
def dec(x,d=7):
    """float -> rational with d digits"""
    if x==0: return fmpq(0)
    from fractions import Fraction
    f=Fraction('%.*e'%(d-1,x)); return fmpq(f.numerator,f.denominator)
class Finder:
    def __init__(q,L,H,G0,G2):
        q.L=L; h,hb=lpc.fields(L,F(G0),F(G2),dens=1.); a,b=[],[]
        for m in (1.,1.2,1.5,2.,3.,6.,20.,200.):
            for y in np.concatenate([np.linspace(0,8,33),np.linspace(.1,1,37)*m*H]):
                if y<=m*H: a.append(m*H); b.append(y)
        q.h=np.concatenate([h,a]); q.hb=np.concatenate([hb,b]); q.N=len(lpc.index(L)); q.xh=[]; q.xb=[]
    def find(q,s0,s1,e0,e1,c0,ns=3,ne=5):
        R=[]; un=[]
        for s in np.linspace(s0,s1,ns):
            e=np.linspace(max(e0,1e-3),e1,max(ne,int((e1-e0)/.05)+2)); e=np.concatenate([e,[.002,.005,.01,.02,.04]]) if e0==0 else e; M=lpc.rows(np.concatenate([q.h,q.xh,e/2]),np.concatenate([q.hb,q.xb,e/2]),s,q.L); R.append(M/np.linalg.norm(M,axis=1)[:,None])
            t=max(s,1e-6); one=lpc.rows(np.array([0.]),np.array([0.]),t,q.L)[0]/2/t; T=lpc.rows(np.array([2.]),np.array([0.]),s,q.L)[0]*lpc.K2; un+=[one,one+s/(2*c0)*T]
        un=np.array(un); R=np.vstack(R+[un/np.linalg.norm(un,axis=1)[:,None]]); U=np.linalg.qr(R,mode='r'); Ui=np.linalg.inv(U); A=R@Ui; sc=np.linalg.norm(A,axis=1)
        A=np.hstack([-A/sc[:,None],np.ones((len(A),1))]); c=np.zeros(q.N+1); c[-1]=-1
        r=linprog(c,A_ub=A,b_ub=np.zeros(len(A)),bounds=[(-1,1)]*q.N+[(None,1)],method='highs')
        if r.status!=0: return -1,None
        return -r.fun,Ui@r.x[:-1]
def main(L,H,c0,G0,G2,out,boxes,tmax=420.,tol=1e-4,digits=7,depthmax=9,say=True,ss=fmpq(1,50),es=fmpq(1,2)):
    t0=time.time(); T=bl.Table(L,H); C=bl.Checker(T); print('table L=%d H=%d cells %d  %.1f s'%(L,H,len(T.cells),time.time()-t0),flush=True); D=Finder(L,H,G0,G2); done=[]; bad=[]; st=[tuple(b)+(0,) for b in boxes][::-1]; tl=tc=0; area=0.
    while st:
        s0,s1,e0,e1,dep=st.pop()
        if time.time()-t0>tmax: bad.append((s0,s1,e0,e1,'time')); continue
        D.xh=[]; D.xb=[]
        for rnd in range(8):      # cutting planes: where the check fails, new fields are added to the linear program
            x=time.time(); m,a=D.find(F(s0),F(s1),F(e0),F(e1),F(c0)); tl+=time.time()-x; ok=False; why=None
            if m<=tol: break
            a=a/np.abs(a).max(); co=[dec(v,digits) for v in a]; x=time.time(); ok=C.check(co,s0,s1,e0,e1,c0,G0,G2); tc+=time.time()-x; why=C.fail
            if ok or why is None: break
            if why[0]=='field':
                l,Dl=why[1],why[2]; lo=F(G0) if l==0 else F(G2) if l==2 else l
                for v in (np.arange(-.75,.76,.06) if Dl>1.9 else np.arange(-.2,.21,.02)):
                    if (Dl+v>=lo) if Dl>1.9 else (max(F(e0),1e-3)<=Dl+v<=F(e1)): D.xh.append((Dl+v+l)/2); D.xb.append((Dl+v-l)/2)
            elif why[0].startswith('tail'):
                for u in (.8,.9,1.,1.1,1.25):
                    for v in (-.6,-.3,-.1,0,.1,.3,.6):
                        if why[2]+v>=0: D.xh.append(max(why[1]*u,H)); D.xb.append(why[2]+v)
                if why[0]=='tail':          # the same ratio hb/h at all heights
                    w0=why[2]/why[1]
                    for u in (1.,1.3,1.7,2.3,3.2,5.,9.,20.,100.,1000.):
                        for v in (-.03,-.015,-.007,0,.007,.015,.03):
                            if 0<=w0+v<=1: D.xh.append(u*H); D.xb.append((w0+v)*u*H)
            else: break
        if say: print('%.4f %.4f  %.4f %.4f  margin %9.2e  %s %s  boxes %d   %.0f s'%(F(s0),F(s1),F(e0),F(e1),m,'PROVED' if ok else 'no',str(why or '')+' rounds %d'%(rnd+1),C.cnt if m>tol else 0,time.time()-t0),flush=True)
        if ok: done.append(dict(s=[str(s0),str(s1)],e=[str(e0),str(e1)],c0=str(c0),a=[str(v) for v in co],margin=m)); continue
        if dep>=depthmax: bad.append((s0,s1,e0,e1,'depth')); continue
        ms,me=(s0+s1)/2,(e0+e1)/2
        if (s1-s0)*es>=(e1-e0)*ss: st+=[(ms,s1,e0,e1,dep+1),(s0,ms,e0,e1,dep+1)]
        else: st+=[(s0,s1,me,e1,dep+1),(s0,s1,e0,me,dep+1)]
    json.dump(dict(L=L,H=H,c0=str(c0),G0=str(G0),G2=str(G2),index=lpc.index(L),boxes=[[str(v) for v in b] for b in boxes],certificates=done,not_proved=[[str(v) for v in b] for b in bad]),open(out,'w'),indent=0)
    print('certificates',len(done),'not proved',len(bad),'time LP %.0f check %.0f all %.0f s'%(tl,tc,time.time()-t0)); return done,bad
if __name__=='__main__':
    a=sys.argv[1:]; L,H=int(a[0]),int(a[1]); v=[Q(x) for x in a[6:]]; main(L,H,Q(a[2]),Q(a[3]),Q(a[4]),a[5],[v[i:i+4] for i in range(0,len(v),4)])
