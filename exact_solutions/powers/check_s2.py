
# Theorem on s=2 as a linear program: no scalar below 4, range of every coefficient (ordinary numbers)
import os, sys, time
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from lpgrid import *
t0=time.time()
def ranges(s,N,nmax,lmax):
    S,M,orb=setup(s,N); rw,fam=rows(S,N,M,orb,nmax,lmax)
    Aeq=[];beq=[];Aub=[];bub=[]
    for (at,l,v,g) in rw:
        A=Fr(S-at,N)
        if l==0 and 2*A<2*s: Aeq.append(v);beq.append(-g)
        else: Aub.append([-x for x in v]);bub.append(g)
    out={}
    for i,o in enumerate(orb):
        r=[]
        for sg in (1,-1):
            c=np.zeros(len(orb)); c[i]=sg
            q=linprog(c,A_ub=np.array(Aub),b_ub=np.array(bub),A_eq=np.array(Aeq),b_eq=np.array(beq),bounds=[(-100,100)]*len(orb),method='highs')
            r.append(sg*q.fun if q.status==0 else None)
        out[tuple(str(Fr(x,N)) for x in o)]=[None if x is None else round(x,4)+0.0 for x in r]
    return out
for N,nmax,lmax in ((2,4,14),(2,4,40),(4,4,14),(4,4,40)):
    print('s=2 step 1/%d n<=%d l<=%d'%(N,nmax,lmax),ranges(Fr(2),N,nmax,lmax),'%.0fs'%(time.time()-t0),flush=True)
