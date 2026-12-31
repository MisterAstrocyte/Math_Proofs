import os; HERE=os.path.dirname(os.path.abspath(__file__))
import numpy as np, sys
sys.path.insert(0,HERE); import num
for e in [float(x) for x in sys.argv[1:]]:
    st=None
    for g in (.25,.5,.75,1.,1.1,1.2,1.3,1.4,1.5,1.6,1.8,2.):
        try: gam,P,F=num.solve(e,g,24,it=25,start=st)
        except Exception as x: print(e,g,'fail',x); break
        if np.abs(F).max()>1e-9: print('e',e,'g',g,'no convergence',np.abs(F).max(),gam[:3],P[:3]); break
        st=(gam,P); n=2*np.arange(24)+1; print('e %.2f g %.2f'%(e,g),'D',np.round(n[:4]+1+gam[:4],4),'P',np.round(P[:4],4),'gam X',np.round((gam*n*(n+1.))[[3,8,20]],3),flush=True)
