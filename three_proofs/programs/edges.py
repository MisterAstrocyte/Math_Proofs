"""edges.py: for the map of the line with gap 4 (ordinary numbers): the lower edge of all yes-certificates (linear programming) and the curve on which the rung 2s+3 of the explicit solution is empty"""
import os; DATA=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','data','')
import numpy as np, json, time
from walk import table
from find2 import Search, grid
def r3(s,e,M=40):
    m=np.arange(M+1); T=table(s,[e,4.],M); alt=(-1.)**m; A=np.c_[T,alt]; x=np.linalg.solve(A[:3],-np.ones(3)); return (1+A@x)[3],x
if __name__=='__main__':
    t=time.time(); o=[]
    for s in np.r_[.505,.51,np.arange(.52,.985,.02),.985,.99,.995]:
        lo,hi=2*s+(.02 if s>.9 else .3 if s>.8 else .6),2*s+1-1e-6
        # curve R_3 = 0: the largest root below 2s+1
        es=np.linspace(max(lo,2*s+.02),hi,600); v=[r3(s,e)[0] for e in es]; k=max(i for i in range(len(es)) if v[i]<0); a,b=es[k],es[k+1]
        for _ in range(40):
            q=(a+b)/2; a,b=(q,b) if r3(s,q)[0]<0 else (a,q)
        S=Search(s,4.,M=80,G=np.unique(np.round(np.r_[grid(4.),np.arange(4,12,.02),np.arange(12,30,.1)],3))); c,d=max(2*s+.005,b-.12),b+1e-3
        def ok(e): x=S.solve(e); return x is not None and x[0]>1e-7
        assert ok(d),(s,d)
        if ok(c): print('lower start needed',s)
        for _ in range(14):
            q=(c+d)/2; c,d=(c,q) if ok(q) else (q,d)
        o.append((round(float(s),4),float(b),float(d))); print('%.3f  explicit from %.5f   any certificate from %.5f   upper end %.3f   %.0fs'%(s,b,d,2*s+1,time.time()-t),flush=True)
    json.dump(o,open(DATA+'edges_g4.json','w'))
