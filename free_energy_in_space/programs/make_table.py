"""Makes new lines for grid.txt (the table of the paper). About 30 minutes for all points; needs numpy and scipy, 0.6 GB of memory.
usage: python3 make_table.py 0.20 0.23 ...      prints one line for each limit:  K kind value [changed couplings]
kinds: free = Theorem 4 with free walls, 23+1 columns; plus = Theorem 4 with + walls, 21+1 columns; torus = Theorem 5(a), 5 x 5; ray = Theorem 5(b), m=3, k=5, b=8.
The changed couplings of "ray" come from a search; every choice gives a correct limit, a bad one a weak limit."""
import sys, json
from tubes import *
def search(K,x0,fev=230,eps=1e-6):
    from scipy.optimize import minimize
    S=[list(x0)]+[[v+0.05*(i==j) for i,v in enumerate(x0)] for j in range(len(x0))]
    g=lambda x: -low(K,3,3,6,x,eps) if min(x[0],x[2],x[5])>0 else 9
    return [round(float(v),4) for v in minimize(g,x0,method="Nelder-Mead",options=dict(maxfev=fev,xatol=2e-4,fatol=2e-8,initial_simplex=S)).x]
for s in sys.argv[1:]:
    K=float(s)
    print(s,"torus %.10f"%(run(torus(5,5),K,1e-9)[1]/25),flush=True)
    if K<=0.2217: print(s,"free %.10f"%step(W23,0,K,1e-8)[0],flush=True)
    if K<0.19: print(s,"plus %.10f"%step(W21,1,K,1e-9)[1],flush=True)
    if K>=0.2216:
        p=search(K,[0.2008,0.12,0.22,0.30,0.06,0.235,0.25,0.18] if K<.3 else [0.31,0.29,0.33,0.36,0.29,0.35,0.35,0.55]); print(s,"ray %.10f %s"%(low(K,3,5,8,p,1e-8),json.dumps(p)),flush=True)
