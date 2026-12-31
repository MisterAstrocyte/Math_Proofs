"""walkers.py land.npz out.json    many walkers on the stored map of the distance (interpolated in asinh coordinates).  Energy E = ln d.  All start blind (uniform in the box).  Hit: d < 3e-9.  Unit of effort: one test = one distance (gradient free of charge).
Methods: darts; blind walk; Metropolis (step length h, temperature T); Metropolis with scale-free (Levy) steps; Langevin (MALA) with T; parallel tempering; restarts;  controls without noise: plain descent, descent with memory (BFGS), always the same number of tests."""
import sys,json,time,numpy as np
t0=time.time(); f=np.load(sys.argv[1]); U,V,D=f['U'],f['V'],f['D']; BOX=f['BOX']; s0,e0,cu,cv,au,av,k=f['par']; GOAL=3e-9; LN=np.log(np.clip(D,GOAL*.5,None))
# fill corners outside of the box (never visited) with the nearest value
bad=np.isnan(LN)
while np.isnan(LN).any():
    M=LN.copy()
    for a,b in ((1,0),(-1,0),(0,1),(0,-1)):
        R=np.roll(LN,(a,b),(0,1)); 
        if a==1: R[0]=np.nan
        if a==-1: R[-1]=np.nan
        if b==1: R[:,0]=np.nan
        if b==-1: R[:,-1]=np.nan
        M=np.where(np.isnan(M),R,M)
    LN=M
from scipy.interpolate import PchipInterpolator as PC
h=U[1]-U[0]; W=np.array([BOX[1]-BOX[0],BOX[3]-BOX[2]])
def table(floor):
    """smooth interpolation (Hermite cubics, slopes that do not overshoot): d itself has a continuous gradient, so the stand-in must have one, too"""
    global F0,FU,FV,FW; F0=np.maximum(LN,np.log(GOAL)-floor); FU=PC(U,F0,axis=0).derivative()(U)*h; FV=PC(V,F0,axis=1).derivative()(V)*h; FW=PC(V,FU,axis=1).derivative()(V)*h
def E(x):
    """x in [0,1]^2, any shape (...,2) -> ln d"""
    s=BOX[0]+W[0]*x[...,0]; e=BOX[2]+W[1]*x[...,1]; a=(s-s0)/k; b=e-e0; u=np.arcsinh(((a+b)/2-cu)/au); v=np.arcsinh(((b-a)/2-cv)/av); p=np.clip((u-U[0])/h,0,len(U)-1.000001); q=np.clip((v-V[0])/h,0,len(V)-1.000001); i=p.astype(int); j=q.astype(int); p=p-i; q=q-j
    def H(t): t2=t*t; t3=t2*t; return 2*t3-3*t2+1,t3-2*t2+t,3*t2-2*t3,t3-t2
    A,B_=H(p),H(q); r=0.
    for m in (0,1):
        for n in (0,1): I,J=i+m,j+n; r=r+A[2*m]*(B_[2*n]*F0[I,J]+B_[2*n+1]*FV[I,J])+A[2*m+1]*(B_[2*n]*FU[I,J]+B_[2*n+1]*FW[I,J])
    return r
def grad(x,d=1e-7): return np.stack([(E(x+[d,0])-E(x-[d,0]))/(2*d),(E(x+[0,d])-E(x-[0,d]))/(2*d)],-1)
def refl(x): x=np.abs(x)%2; return np.where(x>1,2-x,x)
hit=lambda e:e<np.log(GOAL); B=2000; R=1500; rng=np.random.default_rng(5)
def stat(t,B=B):
    """t = number of the test that hit (inf = none).  work = tests per hit when every run is given up and started again after b tests; b = the best choice among a list (b = B: no early restart)"""
    c=np.where(np.isfinite(t)&(t<=B),t,np.inf); r=[]
    for b in (20,30,50,75,100,150,200,300,500,700,1000,1500,2000):
        if b>B: break
        n=(c<=b).sum(); r.append((np.minimum(c,b).sum()/n if n else np.inf,b,n))
    w,b,n=min(r); W_,_,N_=r[-1]; med=float(np.median(c)); return dict(share=float(np.isfinite(c).mean()),median=med if np.isfinite(med) else None,work=float(W_) if N_ else None,best=float(w) if n else None,restart=b,err=float(w/np.sqrt(n)) if n else None)
def darts(): return float(np.mean([hit(E(rng.random((1000000,2)))).mean() for _ in range(4)]))
def metro(step,T,levy=None,B=B,R=R,keep=False,reset=0.):
    x=rng.random((R,2)); e=E(x); t=np.where(hit(e),1.,np.inf); path=[(x[0].copy(),e[0])]; acc=0
    for n in range(2,B+1):
        if levy is None: y=x+step*rng.standard_normal((R,2))
        else:                                   # length: P(>l) = (l0/l)^levy, l0 = step, cut at 1; levy = 0: every scale equally likely between step and 1
            r=rng.random(R); l=step**r if levy==0 else np.minimum(step*r**(-1/levy),1.5); a=2*np.pi*rng.random(R); y=x+(l[:,None]*np.stack([np.cos(a),np.sin(a)],-1))
        y=refl(y); f=E(y); t=np.where(np.isinf(t)&hit(f),n,t); ok=(f<=e) if T==0 else (np.log(rng.random(R))<-(f-e)/T) if np.isfinite(T) else np.ones(R,bool)
        if reset>0: z=rng.random(R)<reset; y=np.where(z[:,None],rng.random((R,2)),y); f=np.where(z,E(y),f); ok=ok|z
        x=np.where(ok[:,None],y,x); e=np.where(ok,f,e); acc+=ok.mean()
        if keep: path.append((x[0].copy(),e[0]))
        if np.isfinite(t).all(): break
    return (t,path) if keep else t
def mala(eps,T,B=B,R=R):
    x=rng.random((R,2)); e=E(x); g=grad(x); t=np.where(hit(e),1.,np.inf)
    for n in range(2,B+1):
        y=x-eps*g+np.sqrt(2*eps*T)*rng.standard_normal((R,2)); y=refl(y); f=E(y); t=np.where(np.isinf(t)&hit(f),n,t); gy=grad(y)
        q=lambda a,b,ga:-((a-b+eps*ga)**2).sum(-1)/(4*eps*T); ok=np.log(rng.random(R))<-(f-e)/T+q(x,y,gy)-q(y,x,g); x=np.where(ok[:,None],y,x); e=np.where(ok,f,e); g=np.where(ok[:,None],gy,g)
    return t
def descent(noise=0.,B=B,R=R,x=None):
    """plain descent: step along -grad with length l, l*1.7 after success, l/3 after failure; noise: random turn of the direction (standard deviation in radians)"""
    x=rng.random((R,2)) if x is None else x.copy(); e=E(x); g=grad(x); t=np.where(hit(e),1.,np.inf); l=np.full(len(x),.05)
    for n in range(2,B+1):
        dr=-g/np.maximum(np.linalg.norm(g,axis=1),1e-300)[:,None]
        if noise: a=noise*rng.standard_normal(len(x)); dr=np.stack([np.cos(a)*dr[:,0]-np.sin(a)*dr[:,1],np.sin(a)*dr[:,0]+np.cos(a)*dr[:,1]],-1)
        y=refl(x+l[:,None]*dr); f=E(y); t=np.where(np.isinf(t)&hit(f),n,t); ok=f<e; x=np.where(ok[:,None],y,x); e=np.where(ok,f,e); g=np.where(ok[:,None],grad(y),g); l=np.where(ok,np.minimum(l*1.7,.5),np.maximum(l/3,1e-12))
        if np.isfinite(t).all(): break
    return t
def bfgs(B=B,R=R):
    """descent with memory (BFGS) and halving of the step; no noise"""
    x=rng.random((R,2)); e=E(x); g=grad(x); t=np.where(hit(e),1.,np.inf); H=np.tile(np.eye(2),(R,1,1))*.05/np.maximum(np.linalg.norm(g,axis=1),1e-300)[:,None,None]; a=np.ones(R)
    for n in range(2,B+1):
        p=-np.einsum('rij,rj->ri',H,g); m=(p*g).sum(1)>=0; p=np.where(m[:,None],-g*.01/np.maximum(np.linalg.norm(g,axis=1),1e-300)[:,None],p); L=np.linalg.norm(p,axis=1); p=p*np.minimum(1,.3/np.maximum(L,1e-300))[:,None]; y=refl(x+a[:,None]*p); f=E(y); t=np.where(np.isinf(t)&hit(f),n,t); ok=f<e-1e-4*a*np.abs((p*g).sum(1)); gy=grad(y)
        s=y-x; q=gy-g; c=(s*q).sum(1); u=ok&(c>1e-12*np.linalg.norm(s,axis=1)*np.linalg.norm(q,axis=1)); r=1/np.where(u,c,1.); A=np.eye(2)-r[:,None,None]*np.einsum('ri,rj->rij',s,q); Hn=np.einsum('rij,rjk,rlk->ril',A,H,A)+r[:,None,None]*np.einsum('ri,rj->rij',s,s); H=np.where(u[:,None,None],Hn,H)
        x=np.where(ok[:,None],y,x); e=np.where(ok,f,e); g=np.where(ok[:,None],gy,g); a=np.where(ok,1.,a*.3); z=a<1e-6; H=np.where(z[:,None,None],np.eye(2)*.01/np.maximum(np.linalg.norm(g,axis=1),1e-300)[:,None,None],H); a=np.where(z,1.,a)
        if np.isfinite(t).all(): break
    return t
def temper(Ts,steps,B=B,R=400,levy=False):
    """parallel tempering: one test per walker and step, exchange of neighbours after every round"""
    K=len(Ts); x=rng.random((R,K,2)); e=E(x); t=np.where(hit(e).any(1),K,np.inf).astype(float); n=K; Ts=np.array(Ts); st=np.array(steps)
    while n+K<=B:
        n+=K
        if levy: l=st**rng.random((R,K)); a=2*np.pi*rng.random((R,K)); y=x+l[...,None]*np.stack([np.cos(a),np.sin(a)],-1)
        else: y=x+st[None,:,None]*rng.standard_normal((R,K,2))
        y=refl(y); f=E(y); t=np.where(np.isinf(t)&hit(f).any(1),n,t); ok=np.log(rng.random((R,K)))<-(f-e)/Ts; x=np.where(ok[...,None],y,x); e=np.where(ok,f,e)
        for i in range((n//K)%2,K-1,2):
            ok=np.log(rng.random(R))<(1/Ts[i]-1/Ts[i+1])*(e[:,i]-e[:,i+1]); a=x[:,i].copy(); b=e[:,i].copy(); x[:,i]=np.where(ok[:,None],x[:,i+1],x[:,i]); e[:,i]=np.where(ok,e[:,i+1],e[:,i]); x[:,i+1]=np.where(ok[:,None],a,x[:,i+1]); e[:,i+1]=np.where(ok,b,e[:,i+1])
        if np.isfinite(t).all(): break
    return t
if __name__=='__main__':
    goalshare=float(sys.argv[3]) if len(sys.argv)>3 else None; lo,hi=.05,12.
    if goalshare:
        for _ in range(9):
            table((lo+hi)/2); p=darts(); lo,hi=((lo+hi)/2,hi) if p<goalshare else (lo,(lo+hi)/2)
    else: table(1.)
    print('floor inside: ln(goal) - %.2f'%((lo+hi)/2)); out=dict(goal=GOAL,budget=B,floor=(lo+hi)/2); p=darts(); out['darts']=dict(p=float(p),work=float(1/p)); print('darts: share %.3e, one hit in %.0f'%(p,1/p),flush=True)
    def rec(name,par,t,B=B): q=stat(t,B); q.update(par); out.setdefault(name,[]).append(q); print('%-8s %-32s hit within %d: %.3f  median %s  tests per hit %s, with the best restart (%d) %s'%(name,' '.join('%s=%s'%z for z in par.items()),B,q['share'],q['median'],None if q['work'] is None else '%.0f'%q['work'],q['restart'],None if q['best'] is None else '%.0f +- %.0f'%(q['best'],q['err'])),flush=True)
    for st in (.003,.01,.03,.1): rec('blind',dict(step=st),metro(st,np.inf,R=600))
    TT=(0,.05,.15,.3,.5,.8,1.3,2.,4.)
    for st in (.003,.01,.03):
        for T in TT: rec('metro',dict(step=st,T=T),metro(st,T,R=600))
    for l0,al in ((1e-3,0),(1e-4,0),(1e-5,0),(1e-3,.5),(1e-3,1.)):
        for T in TT: rec('levy',dict(l0=l0,alpha=al,T=T),metro(l0,T,levy=al))
    for ep in (1e-5,1e-4,1e-3):
        for T in TT[1:]: rec('mala',dict(eps=ep,T=T),mala(ep,T,R=400))
    for no in (0.,.1,.3,.6,1.,1.5): rec('descent',dict(noise=no),descent(no))
    rec('bfgs',{},bfgs())
    for Ts,st in (((.1,.3,1.,3.),(.002,.005,.02,.1)),((.2,.5,1.2,3.),(.002,.005,.02,.1)),((.3,1.,3.),(.003,.01,.1))): rec('temper',dict(T=Ts,step=st),temper(Ts,st))
    rec('temper',dict(T=(.1,.3,1.,3.),step='levy'),temper((.1,.3,1.,3.),(1e-4,)*4,levy=True))
    for rs in (.001,.003,.01,.03): rec('reset',dict(rate=rs,T=0,l0=1e-4),metro(1e-4,0,levy=0,reset=rs))
    json.dump(out,open(sys.argv[2],'w')); print('%.0f s'%(time.time()-t0))
