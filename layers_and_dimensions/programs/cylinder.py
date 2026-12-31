"""Column with a periodic 4 x 4 cross-section and infinite length, 14 random pairs of couplings.  python3 cylinder.py   (about 70 s)"""
import numpy as np
L=4; n=16
idx=np.arange(2**n); S=np.array([1-2*((idx>>i)&1) for i in range(n)],dtype=float)
site=lambda x,y:(x%L)*L+(y%L)
bonds=[(site(x,y),site(x+1,y)) for x in range(L) for y in range(L)]+[(site(x,y),site(x,y+1)) for x in range(L) for y in range(L)]
EN=sum(S[i]*S[j] for i,j in bonds)
def V(v,Kp):
    a,b=np.exp(Kp),np.exp(-Kp)
    for i in range(n):
        v=v.reshape(-1,2,2**i); v=np.stack((a*v[:,0]+b*v[:,1],b*v[:,0]+a*v[:,1]),axis=1)
    return v.reshape(-1)
def cylinder(K,Kp,nmax=400,tol=1e-13):
    """infinite column with a periodic 4x4 cross-section: G[x,n], n=0,1,2,..."""
    D=np.exp(K*(EN-32)/2); T=lambda v:D*V(D*v,Kp)
    v=D/np.linalg.norm(D)
    for it in range(5000):
        w=T(v); lam=np.linalg.norm(w); w/=lam
        if np.abs(w-v).max()<1e-15: break
        v=w
    u=S[0]*v; out=[]
    for k in range(nmax):
        g=np.array([(u*S[i]*v).sum() for i in range(n)]); out.append(g)
        if k>0 and abs(g).max()<tol: break
        u=T(u)/lam
    return np.array(out).T
def layer(K):
    D=np.exp(K*(EN-32)); return np.array([(D*S[0]*S[i]).sum() for i in range(n)])/D.sum()

if __name__=='__main__':
    rng=np.random.default_rng(5); w=[9.]*4; xs=[(x,y) for x in range(L) for y in range(L)]; summ=lambda G:G[:,0].sum()+2*G[:,1:].sum()
    for trial in range(14):
        K=rng.uniform(0.03,0.32); Kp=10**rng.uniform(-2.3,-0.4); G=cylinder(K,Kp); m=G.shape[1]; t,tp=np.tanh(K),np.tanh(Kp); G1=layer(K)
        a=t+1/t-2*G[1,0]; ap=tp+1/tp-2*G[0,1]
        for kx,ky in xs:
            H=np.array([np.cos(np.pi/2*(kx*x+ky*y)) for x,y in xs])@G
            for q in np.linspace(0,np.pi,9):
                if kx==ky==0 and q==0: continue
                e=4*np.sin(np.pi*kx/4)**2+4*np.sin(np.pi*ky/4)**2
                w[0]=min(w[0],1/(e/a+4*np.sin(q/2)**2/ap)/(H[0]+2*(H[1:]*np.cos(q*np.arange(1,m))).sum()))
        h=1e-4*Kp; d=(summ(cylinder(K,Kp+h))-summ(cylinder(K,Kp-h)))/(2*h); chi=summ(G); B=2*(G[:,:-1]*G[:,1:]).sum()
        if B<1: w[1]=min(w[1],d/(2*chi**2*(1-B)))
        w[2]=min(w[2],2*chi**2/d)
        for k in range(1,min(6,m-1)):
            for i,(x,y) in enumerate(xs):
                w[3]=min(w[3],tp*sum(G1[j]*(G[site(x-X,y-Y),k-1]+G[site(x-X,y-Y),k+1]) for j,(X,Y) in enumerate(xs))/G[i,k])
    print('smallest right/left: infrared bound %.6f, lower growth %.6f, upper growth %.6f, leaving a layer %.6f'%tuple(w))
