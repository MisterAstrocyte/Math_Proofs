"""max t with A b >= t, |b_i| <= 1, by a primal-dual interior point method. All rows at once; every step costs one N x N system."""
import numpy as np
from scipy.linalg import solve_triangular
def ipm(A,tmin,its=160,good=0.5,verbose=False,b0=None):
    """returns (t, b, upper bound). Stops when t is within the factor good of the bound, or the bound is below tmin"""
    n,N=A.shape; G=np.empty((n,N+1)); G[:,:N]=A; G[:,N]=-1.0           # G x >= 0 with x=(b,t)
    x=np.zeros(N+1); x[N]=-1.0
    if b0 is not None:
        b=np.clip(b0,-0.95,0.95); x[:N]=b; x[N]=min((A@b).min(),0)-0.05
    u=1-x[:N]; w=1+x[:N]; s=G@x; mu=1.0/(n+2*N)
    z=np.full(n,1.0/n); zu=np.full(N,1.0/n); zw=np.full(N,1.0/n); best=(-np.inf,None); ub=np.inf; c=np.zeros(N+1); c[N]=1.0
    for it in range(its):
        # dual: G'z - zu + zw + c = 0 (on b), sum z = 1 (on t)
        rd=G.T@z+c; rd[:N]+=zw-zu
        gap=s@z+u@zu+w@zw; mu=gap/(n+2*N)
        t=x[N]; 
        # a rigorous bound from any z>=0: t* <= |A'z|_1 / sum z
        q=np.abs(A.T@z).sum()/z.sum(); ub=min(ub,q)
        ta=(A@x[:N]).min()/max(1.0,np.abs(x[:N]).max())
        if ta>best[0]: best=(ta,x[:N].copy())
        if verbose: print(it,'t %.3e'%ta,'ub %.3e'%ub,'gap %.1e'%gap,'rd %.1e'%np.abs(rd).max())
        if ub<tmin: break
        if best[0]>0 and best[0]>=good*ub: break
        d=z/s; du=zu/u; dw=zw/w; q=np.sqrt(d)[:,None]*G; e=np.zeros((N,N+1)); e[np.arange(N),np.arange(N)]=np.sqrt(du+dw); K=np.vstack([q,e]); sc=np.linalg.norm(K,axis=0)
        if not np.isfinite(sc).all(): break
        R=np.linalg.qr(K/sc,mode='r')                     # QR in place of the normal equations: twice as many correct digits
        def F(r):
            f=lambda v: solve_triangular(R,solve_triangular(R,v/sc,trans='T',check_finite=False),check_finite=False)/sc
            x=f(r)
            for _ in range(2): x=x+f(r-K.T@(K@x))
            return x
        def step(rs,ru,rw):          # s dz + z ds = rs ..., ds = G dx, du=-dx, dw=dx
            r=rd+G.T@(rs/s); r[:N]+=-ru/u+rw/w
            dx=F(r); ds=G@dx; return dx,ds,(rs-z*ds)/s,(ru+zu*dx[:N])/u,(rw-zw*dx[:N])/w
        def amax(v,dv):
            m=dv<0; return min(1.0,(-v[m]/dv[m]).min()) if m.any() else 1.0
        dx,ds,dz,dzu,dzw=step(-s*z,-u*zu,-w*zw)
        ap=min(amax(s,ds),amax(u,-dx[:N]),amax(w,dx[:N])); ad=min(amax(z,dz),amax(zu,dzu),amax(zw,dzw))
        g2=(s+ap*ds)@(z+ad*dz)+(u-ap*dx[:N])@(zu+ad*dzu)+(w+ap*dx[:N])@(zw+ad*dzw); sg=(g2/gap)**3
        dx,ds,dz,dzu,dzw=step(sg*mu-s*z-ds*dz,sg*mu-u*zu+dx[:N]*dzu,sg*mu-w*zw-dx[:N]*dzw)
        ap=0.995*min(amax(s,ds),amax(u,-dx[:N]),amax(w,dx[:N])); ad=0.995*min(amax(z,dz),amax(zu,dzu),amax(zw,dzw))
        ap=min(1,ap); ad=min(1,ad); x=x+ap*dx; s=np.maximum(G@x,1e-300) if it%5==4 else s+ap*ds; u=1-x[:N]; w=1+x[:N]
        if s.min()<=0 or u.min()<=0 or w.min()<=0: break
        z=z+ad*dz; zu=zu+ad*dzu; zw=zw+ad*dzw
    return best[0],best[1],ub,it
