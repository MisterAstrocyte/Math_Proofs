"""line5.py: Theorem 4 in numbers.  Free fermion with s = 1/2 (fields 2, 4, 6, ...).  Which first order changes can repair one new field at D?  s is free (all fields move with it), kappa is free.
case 0: all fields may move;  case 1: the field 4 keeps its size;  case 2: the fields 4 and 6 keep their sizes (then (1/2,2) is an isolated point, Theorem 8 of onlyone);  case 3: only 4 fixed, and s fixed too."""
import numpy as np, json
from scipy.optimize import linprog
from rung import rm, columns
from line1 import fermion
p=1.; Nf=700; Ds,X,Y=fermion(p,Nf,2*Nf-1); B=np.linalg.inv(np.hstack([X,Y])); out={}
for D in (7.,8.6,3.):
    z=-B@(2*rm(p,D,2*Nf-1)[0]); y=z[Nf:]; print('D=%.1f: exact answer moves the fields 2, 4, 6, 8 by %s;  y_4 - y_6 = %.5f'%(D,np.round(y[:4],5),y[1]-y[2]))
al=(-1.)**np.arange(2*Nf); reg=(-1.)**np.arange(2*Nf)[:,None]*4/(Ds-.5)[None,:]; ds=-(2*0+ (Y-2*reg*1.)).sum(1)      # -sum 2 r'_m(D_n), its divergent part is a multiple of (-1)^m
for D in (7.,8.6):
    for case in (0,1,2,3):
        r=[]
        for N in (6,10,16,24,40,64,100):
            nf=min(Nf,2*N+20); lo,hi=-np.ones(2*nf),np.ones(2*nf)
            for k in ((),(1,),(1,2),(1,))[case]: lo[nf+k]=hi[nf+k]=0
            A=np.hstack([X[:N,:nf],Y[:N,:nf]]); e=2*rm(p,D,N-1)[0]; cols=[A,al[:N,None]]; lo=np.r_[lo,-np.inf]; hi=np.r_[hi,np.inf]
            if case!=3: cols.append(ds[:N,None]); lo=np.r_[lo,-1.]; hi=np.r_[hi,1.]
            A=np.hstack(cols+[e[:,None]]); c=np.zeros(A.shape[1]); c[-1]=-1; q=linprog(c,A_eq=A,b_eq=np.zeros(N),bounds=list(zip(lo,hi))+[(0,None)],method='highs'); r.append(1/q.x[-1] if q.status==0 and q.x[-1]>0 else np.inf)
        out['D=%g case %d'%(D,case)]=[float(v) for v in r]; print('D=%.1f case %d: M_N for N = 6 10 16 24 40 64 100:  '%(D,case)+'  '.join('%.3g'%v for v in r),flush=True)
json.dump(out,open('line5.json','w'))
