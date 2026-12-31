"""plane_lp.py x L1 L2 ... [Dmax=..] [mode=all|fixed|up]: M_N for new fields at (size, spin) with the strength of the neighbours, along the curve of plane magnets.
mode all: all strengths and sizes move; fixed: the conserved currents (hb = 0) keep their size; up: they may only go up."""
import numpy as np, sys, time, json
from flint import arb, arb_mat, fmpq
from plane import *
from scipy.optimize import linprog
def maxtau(A,e,lo,hi):
    """largest tau with A s + tau e = 0, lo <= s <= hi:  M = 1/tau"""
    n=A.shape[1]; c=np.zeros(n+1); c[-1]=-1; f=np.linalg.norm(e); r=linprog(c,A_eq=np.hstack([A,(e/f)[:,None]]),b_eq=np.zeros(len(e)),bounds=list(zip(lo,hi))+[(0,None)],method='highs')
    if r.status!=0 or r.x is None: return np.inf if r.status in (2,) else np.nan,None
    return (f/r.x[-1] if r.x[-1]>0 else np.inf),r.x[:-1]/max(r.x[-1]/f,1e-300)
class Unit:
    """strength of the neighbours: chiral strengths interpolated (logarithm, linear in h)"""
    def __init__(o,P):
        c=P.C.sqrt(); q=[(0.,0.)]+[(2.*n,np.log(fl(P.a[n]))) for n in range(1,len(P.a))]+[(2*fl(P.x)-1+2*n,np.log(fl(P.b[n]*c))) for n in range(len(P.b)) if n!=1]          # b_1 is left out: it is 0 at the magnet
        q.sort(); o.h=np.array([a for a,_ in q]); o.v=np.array([b for _,b in q])
    def __call__(o,h,k): return float(np.exp(np.interp(h,o.h,o.v)+np.interp(k,o.h,o.v)))*(1 if abs(h-k)<1e-9 else 2)
def build(x,L,Dmax):
    P=Plane(x,L,Dmax); N=len(P.pr); X=[]; Y=[]
    for h,k,p,*_ in P.F: X.append([p*v for v in P.vec(h,k)]); Y.append([p*v for v in P.vec(h,k,1)])
    A=arb_mat(X+Y).transpose(); U=orthonormal(A); return P,U,tofloat(U*A)
def errvec(P,U,h,k,der=0):
    v=P.vec(arb(h),arb(k),der); return np.array([fl(q[0]) for q in (U*arb_mat([[w] for w in v])).tolist()])
SP=(0,2,4,6,8,12,16,20)
def grid(L,x):
    g=[]
    for l in SP:
        for k in (.05,.125,.25,.375,.5,.75,1.,1.25,1.5,1.75,2.,2.25,2.5,2.75,3.,3.25,3.5,4.,4.5,5.,6.,7.25,8.5,10.):
            if 2*k+l<=2.0*L+6: g.append((k+l,k))
    return g
def limits(P,mode):
    n=len(P.F); lo,hi=-np.ones(2*n),np.ones(2*n)
    for i,(h,k,p,fam,a,b) in enumerate(P.F):
        if fam==0 and b==0 and mode!='all' and (mode in ('fixed','up') or a==1):      # T: only the stress tensor keeps its size
            lo[n+i]=0
            if mode in ('fixed','T'): hi[n+i]=0
    return lo,hi
if __name__=='__main__':
    t0=time.time(); a=[q for q in sys.argv[1:] if '=' not in q]; kw=dict(q.split('=') for q in sys.argv[1:] if '=' in q); num,den=(a[0].split('/')+['1'])[:2]; x=arb(fmpq(int(num),int(den))); modes=kw.get('mode','all,fixed').split(','); out=[]
    for L in [int(v) for v in a[1:]]:
        P,U,A=build(x,L,float(kw.get('Dmax',2*L+24))); un=Unit(P); G=grid(L,x); t1=time.time()-t0
        for mode in modes:
            lo,hi=limits(P,mode); res=[]
            for h,k in G:
                e=errvec(P,U,h,k)*un(h,k); M,z=maxtau(A,e,lo,hi); res.append((M,h+k,h-k))
            v=np.array(res); v0=np.where(np.isfinite(v[:,0]),v[:,0],0); i=int(np.argmax(v0)); med=float(np.median(v0)); by=[(l,round(float(v0[v[:,2]==l].max()),3)) for l in SP if (v[:,2]==l).any()]
            out.append(dict(x=a[0],L=L,N=len(P.pr),fields=len(P.F),mode=mode,M=float(v0[i]),at=[float(v[i,1]),float(v[i,2])],median=med,bad=int((~np.isfinite(v[:,0])).sum()),by_spin=by,all=[[float(q) for q in r] for r in res]))
            print('x=%s L=%d N=%d fields %d mode %-5s  M=%.4g at size %.3f spin %d   median %.3g  failed %d  largest per spin %s   %.0f s (table %.0f s)'%(a[0],L,len(P.pr),len(P.F),mode,v0[i],v[i,1],v[i,2],med,out[-1]['bad'],by,time.time()-t0,t1),flush=True)
    json.dump(out,open(kw.get('out','plane_%s.json'%a[0].replace('/','_')),'w'))
