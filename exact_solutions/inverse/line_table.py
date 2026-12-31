"""line_table.py: the rows "line" of the table: N = 10, 21, 36, 55 rungs, s = 1/2 (free fermion, fields 2, 4, 6, ...).
row 1: all fields may move, s fixed: largest M_N over 13 places of the new field;  row 2: new field at D = 7, the fields 4 and 6 keep their sizes, s and all other fields may move (then (1/2,2) is an isolated point)"""
import numpy as np, json
from scipy.optimize import linprog
from rung import rm
from line1 import fermion, lpnorm
p=1.; Nf=400; Ds,X,Y=fermion(p,Nf,2*Nf-1); al=(-1.)**np.arange(2*Nf); NS=(10,21,36,55); out={'all move':[],'4 and 6 fixed':[]}
reg=(-1.)**np.arange(2*Nf)[:,None]*4/(Ds-.5)[None,:]; ds=-(Y-2*reg).sum(1)        # all sizes shifted by the same amount (s moves); its divergent part is a multiple of (-1)^m
for N in NS:
    nf=min(Nf,2*N+10); A=np.hstack([X[:N,:nf],Y[:N,:nf]]); v=[lpnorm(A,2*rm(p,D,N-1)[0],al[:N])[0] for D in [p+d for d in (.3,.7,1.5,2.,2.5,3.5,4.,5.7,6.)]+[p+N/2,p+N/2+.7,p+N-2,p+N-1.5]]; out['all move'].append(float(max(v)))
    nf=min(Nf,2*N+20); lo,hi=-np.ones(2*nf),np.ones(2*nf)
    for k in (1,2): lo[nf+k]=hi[nf+k]=0
    e=2*rm(p,7.,N-1)[0]; B=np.hstack([X[:N,:nf],Y[:N,:nf],al[:N,None],ds[:N,None],e[:,None]]); c=np.zeros(B.shape[1]); c[-1]=-1
    q=linprog(c,A_eq=B,b_eq=np.zeros(N),bounds=list(zip(lo,hi))+[(None,None),(-1,1),(0,None)],method='highs'); out['4 and 6 fixed'].append(float(1/q.x[-1]))
print('N',NS); [print(k,['%.3g'%x for x in v]) for k,v in out.items()]; json.dump(dict(N=NS,**out),open('line_table.json','w'))
