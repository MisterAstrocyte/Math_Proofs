"""walker_mc.py: throws the dice.  The walker on the ladder starts on rung m, goes up with rate A_m, down with rate C_m and dies with rate D(D-1).
Theorem: U_m = -(sigma/lambda) * (probability to die on an even rung - probability to die on an odd rung).  Compared with the exact numbers."""
import os; DATA=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','data','')
import numpy as np, json, sys
from walk import table, rates
def run(s,D,m0,n,rng,keep=0):
    lam=D*(D-1); x=np.full(n,m0,np.int64); alive=np.ones(n,bool); idx=np.arange(n); paths=[x[:keep].copy()]; steps=0
    while len(idx):
        m=x[idx].astype(float); N=4*s+2*m-1; A=(m+1)*(2*s+m)*(4*s+m-1)/(2*N); C=m*(2*s+m-1)*(4*s+m-2)/(2*N); u=rng.random(len(idx))*(A+C+lam); up=u<A; dn=(~up)&(u<A+C); dead=~(up|dn)
        x[idx]+=up.astype(np.int64)-dn.astype(np.int64); steps+=len(idx); idx=idx[~dead]
    sg=1.-2.*(x%2); return sg.mean(),sg.std()/np.sqrt(n),steps/n
def path(s,D,m0,rng):
    """one walk: times and rungs until death"""
    lam=D*(D-1); t=0.; m=m0; T=[0.]; X=[m0]
    while True:
        N=4*s+2*m-1; A=(m+1)*(2*s+m)*(4*s+m-1)/(2*N); C=m*(2*s+m-1)*(4*s+m-2)/(2*N); r=A+C+lam; t+=rng.exponential(1/r); u=rng.random()*r
        if u>=A+C: return T+[t],X+[m]
        m+=1 if u<A else -1; T.append(t); X.append(m)
if __name__=='__main__':
    s,D,n=.75,2.42,400000; rng=np.random.default_rng(20261231); lam=D*(D-1); sig=(2*D-1)*np.sin(np.pi*(D-2*s))/np.pi; M=10; m=np.arange(M+1); r=table(s,[D],M)[:,0]; U=r-(-1.)**m*sig/((2*s+m-D)*(2*s+m+D-1)); out=[]
    for k in m:
        a,e,st=run(s,D,int(k),n,rng); out.append((int(k),-sig/lam*a,abs(sig)/lam*e,float(U[k]),float(r[k]))); print('start %2d  dice %.5f +- %.5f   exact %.5f   (%.1f errors)   steps per walk %.1f   r %.5f'%(k,out[-1][1],out[-1][2],U[k],(out[-1][1]-U[k])/out[-1][2],st,r[k]),flush=True)
    json.dump(dict(s=s,D=D,n=n,table=out),open(DATA+'walker_mc.json','w')); rng=np.random.default_rng(31); json.dump([path(s,D,4,rng) for _ in range(6)],open(DATA+'walks6.json','w'))
