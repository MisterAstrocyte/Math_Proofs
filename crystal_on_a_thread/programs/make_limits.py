"""Makes limits.json: for each temperature an upper limit from a thread and a lower limit from two slabs. usage: python3 make_limits.py K1 K2 ..."""
import sys, json, os, time; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from slab import *
from scipy.optimize import minimize
F=os.path.join(HERE,"limits.json"); D=json.load(open(F)) if os.path.exists(F) else {}
def search(K,x0,e0,fev,pq=(5,6),tol=1e-7):
    z0=list(x0)+list(e0)
    def g(z): return 9 if min(z[:5])<0 else -lower(z[:5],z[5:],3,2,pq,K,tol)
    S=[z0]+[[v+(0.015 if j in (0,1,2,3,4,7,8) else 0.03)*(i==j) for i,v in enumerate(z0)] for j in range(10)]
    z=[max(0,round(float(v),5)) if i<5 else round(float(v),5) for i,v in enumerate(minimize(g,z0,method="Nelder-Mead",options=dict(maxfev=fev,xatol=1e-5,fatol=1e-9,initial_simplex=S,adaptive=True)).x)]
    return z[:5],z[5:]
start=json.load(open(os.path.join(HERE,"start.json")))
for s in sys.argv[1:]:
    K=float(s); t=time.time(); near=min((k for k in D if "par" in D[k]),key=lambda k:abs(float(k)-K),default=None)
    x,e=(D[near]["par"],D[near]["edge"]) if near else start
    x,e=search(K,x,e,220); lo=lower(x,e,3,3,(6,7),K); up=upper(20,24,25,K)[1]
    D[s]=dict(lower=lo,par=x,edge=e,layers=3,rows=3,ring=[6,7],upper=up,thread=[20,24,25])
    json.dump(D,open(F,"w"),indent=0); print(s,"%.8f %.8f %.2e  %.0f s"%(lo,up,up-lo,time.time()-t),flush=True)
