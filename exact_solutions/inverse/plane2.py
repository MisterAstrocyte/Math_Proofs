"""plane2.py background L1 L2 ... [mode=all,T] [extra=1]: M_N(E) for single errors E, to see how each one grows with N.
background: a fraction x (curve of plane magnets) or gff:s (generalized free field of size s in the plane).
errors: one new field (k+l,k) with the strength of its neighbours, l = 0, 2, 4;  and a whole new line of fields (k+l,k), l = 0,2,4,... ('line')"""
import numpy as np, sys, time, json
from flint import arb, arb_mat, fmpq
from plane import *
from plane_lp import maxtau, Unit, limits, errvec
class Gff(Plane):
    def __init__(o,s,L,Dmax):
        o.x=arb(3)/4; o.s=s; o.L=L; o.ch=Chiral(s,L); o.pr=pairs(L); n1=int(Dmax)+1; o.F=[]
        a=[poch(s,m)**2/(poch(arb(1),m)*poch(2*s+m-1,m)) for m in range(n1+1)]; o.am=a
        for m in range(n1+1):
            for q in range(m%2,m+1,2):
                h,k=s+m,s+q
                if fl(h+k)<=Dmax+1e-9: o.F.append((h,k,2*a[m]*a[q]*(1 if m==q else 2),1,m,q))
class UnitG:
    def __init__(o,P): o.h=np.array([fl(P.s)+m for m in range(len(P.am))]); o.v=np.array([np.log(fl(a)) for a in P.am])
    def __call__(o,h,k): return 2*float(np.exp(np.interp(h,o.h,o.v)+np.interp(k,o.h,o.v)))*(1 if abs(h-k)<1e-9 else 2)
def table(bg,L,Dmax):
    if bg.startswith('gff:'): n,d=(bg[4:].split('/')+['1'])[:2]; P=Gff(arb(fmpq(int(n),int(d))),L,Dmax); un=UnitG(P)
    else: n,d=(bg.split('/')+['1'])[:2]; P=Plane(arb(fmpq(int(n),int(d))),L,Dmax); un=Unit(P)
    X=[];Y=[]
    for h,k,p,*_ in P.F: X.append([p*v for v in P.vec(h,k)]); Y.append([p*v for v in P.vec(h,k,1)])
    A=arb_mat(X+Y).transpose(); U=orthonormal(A); return P,un,U,tofloat(U*A)
if __name__=='__main__':
    t0=time.time(); a=[q for q in sys.argv[1:] if '=' not in q]; kw=dict(q.split('=') for q in sys.argv[1:] if '=' in q); bg=a[0]; modes=kw.get('mode','all,T').split(','); ks=[float(v) for v in kw.get('k','.75,1.5,2.5,3.25').split(',')]; out=[]
    for L in [int(v) for v in a[1:]]:
        Dm=float(kw.get('Dmax',2*L+24)); P,un,U,A=table(bg,L,Dm); E={}
        for k in ks:
            for l in (0,2,4): E['l=%d k=%.2f'%(l,k)]=errvec(P,U,k+l,k)*un(k+l,k)
            E['line k=%.2f'%k]=sum(errvec(P,U,k+l,k)*un(k+l,k) for l in range(0,int(Dm-2*k)+1,2))
        if kw.get('extra'):                              # the magnet: the fields (5/2, 1/2+2m) and (1/2+2n, 5/2) have the strength 0 there; allow them with the strength of the neighbours (both signs)
            ex=[(max(h,2.5),min(h,2.5)) for h in np.arange(.5,Dm-2.5,2.)]; Q=np.array([errvec(P,U,h,k)*un(h,k) for h,k in ex]).T
        for mode in modes:
            lo,hi=limits(P,mode); B=A
            if kw.get('extra'): B=np.hstack([A,Q]); m=Q.shape[1]; lo=np.r_[lo,-np.ones(m) if kw['extra']=='both' else np.zeros(m)]; hi=np.r_[hi,np.ones(m)]
            r={q:maxtau(B,e,lo,hi)[0] for q,e in E.items()}; out.append(dict(bg=bg,L=L,N=len(P.pr),mode=mode,M={q:float(v) for q,v in r.items()}))
            print('%s L=%d N=%d %-5s '%(bg,L,len(P.pr),mode)+'  '.join('%s %s'%(k,'/'.join('%.3g'%r['%s k=%.2f'%(q,k)] for q in ('l=0','l=2','l=4','line'))) for k in ks)+'   %.0f s'%(time.time()-t0),flush=True)
    json.dump(out,open(kw.get('out','plane2_%s.json'%bg.replace('/','_').replace(':','_')),'w'))
