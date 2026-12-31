"""plane3.py background L1 L2 ... [k=...] : M_N(E) in the plane with three choices of what may move.
A: all strengths and sizes, s fixed;  B: T keeps the size 2, s fixed;  C: T keeps the size 2, s moves too (|ds| <= t).
errors E: one new scalar / one new field of spin 2 / of spin 4 / a whole new line of fields, at half twist k, with the strength of the neighbours."""
import numpy as np, sys, time, json
from flint import arb, arb_mat, fmpq
from plane import *
from plane_lp import maxtau, Unit, limits, errvec
from plane2 import Gff, UnitG
def scol(P):
    """derivative of the whole equation in s, with all fields and strengths fixed"""
    e=arb(2)**(-120); tot=[]
    for q in (P.s+e,P.s-e):
        c=P.ch; P.ch=Chiral(q,P.L); v=P.vec(arb(0),arb(0))
        for h,k,p,*_ in P.F: v=[a+p*b for a,b in zip(v,P.vec(h,k))]
        P.ch=c; tot.append(v)
    return [(a-b)/(2*e) for a,b in zip(*tot)]
if __name__=='__main__':
    t0=time.time(); a=[q for q in sys.argv[1:] if '=' not in q]; kw=dict(q.split('=') for q in sys.argv[1:] if '=' in q); bg=a[0]; ks=[float(v) for v in kw.get('k','.3,.75,1.5').split(',')]; out=[]
    for L in [int(v) for v in a[1:]]:
        Dm=float(kw.get('Dmax',2*L+24)); g=bg.startswith('gff:'); n,d=(bg[4:] if g else bg).split('/')
        P=Gff(arb(fmpq(int(n),int(d))),L,Dm) if g else Plane(arb(fmpq(int(n),int(d))),L,Dm); un=UnitG(P) if g else Unit(P); X=[];Y=[]
        for h,k,p,*_ in P.F: X.append([p*v for v in P.vec(h,k)]); Y.append([p*v for v in P.vec(h,k,1)])
        M=arb_mat(X+Y).transpose(); U=orthonormal(M); UM=U*M; A=tofloat(UM); rad=max(float(UM[i,j].rad()) for i in (0,len(P.pr)-1) for j in range(0,A.shape[1],50)); S=np.array([fl(q[0]) for q in (U*arb_mat([[w] for w in scol(P)])).tolist()]); E={}
        for k in ks:
            for l in (0,2,4): E['l=%d k=%.2f'%(l,k)]=errvec(P,U,k+l,k)*un(k+l,k)
            E['line k=%.2f'%k]=sum(errvec(P,U,k+l,k)*un(k+l,k) for l in range(0,int(Dm-2*k)+1,2))
        for mode in kw.get('mode','A,B,C').split(','):
            if g and mode=='B': continue
            lo,hi=limits(P,'all' if (mode=='A' or g) else 'T'); B=A
            if mode=='C': B=np.hstack([A,S[:,None]]); lo=np.r_[lo,-1.]; hi=np.r_[hi,1.]
            r={q:maxtau(B,e,lo,hi)[0] for q,e in E.items()}; out.append(dict(bg=bg,L=L,N=len(P.pr),mode=mode,M={q:float(v) for q,v in r.items()}))
            print('%s L=%d N=%d %s  '%(bg,L,len(P.pr),mode)+'  '.join('%s %s'%(k,'/'.join('%.3g'%r['%s k=%.2f'%(q,k)] for q in ('l=0','l=2','l=4','line'))) for k in ks)+'   (rad %.0e) %.0f s'%(rad,time.time()-t0),flush=True)
    json.dump(out,open(kw.get('out','plane3_%s.json'%bg.replace('/','_').replace(':','_')),'w'))
