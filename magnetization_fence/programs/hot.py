"""Hot side: two-sided limits for the decay of <s_0 s_{n e1}>, exact matrices.
upper limit of the correlation: tile L^3, walks over the directed bonds between tiles, no step straight back.
lower limit: bar L x L x infinity, two largest eigenvalues of the symmetric transfer matrix."""
import numpy as np, sys
def layer(L):
    A=L*L; N=1<<A; s=np.arange(N,dtype=np.uint32); un=np.zeros(N,np.int16)
    for y in range(L):
        for x in range(L):
            i=x+L*y
            if x+1<L: un+=(((s>>i)^(s>>(i+1)))&1).astype(np.int16)
            if y+1<L: un+=(((s>>i)^(s>>(i+L)))&1).astype(np.int16)
    sp=[1-2.0*((s>>i)&1) for i in range(A)]
    return A,N,un,sp
def T(f,A,v):
    for i in range(A):
        g=f.reshape(-1,2,1<<i); a=g[:,0]+v*g[:,1]; b=v*g[:,0]+g[:,1]; f=np.stack((a,b),1).reshape(-1)
    return f
def tile_corr(K,L):
    """matrix of the correlations in the free cube L^3"""
    A,N,un,sp=layer(L); v=np.exp(-2*K); D=v**un.astype(float); F=[np.ones(N)]
    for j in range(L-1): F.append(T(F[-1]*D,A,v))
    Z=(F[0]*D*F[L-1]).sum(); S=np.eye(L**3)
    for z in range(L):
        for i in range(A):
            g=F[z]*D*sp[i]
            for w in range(z,L):
                if w>z: g=T(g,A,v)*D
                for j in range(A):
                    c=(g*sp[j]*F[L-1-w]).sum()/Z; S[z*A+i,w*A+j]=c; S[w*A+j,z*A+i]=c
    return S
def bonds(L):
    """directed bonds out of the tile: (site x inside, direction, site y in the next tile (coordinates mod L))"""
    B=[]
    for z in range(L):
        for y in range(L):
            for x in range(L):
                p=(x,y,z)
                for ax in range(3):
                    for d in (1,-1):
                        q=list(p); q[ax]+=d
                        if not 0<=q[ax]<L: r=list(q); r[ax]%=L; B.append((p,ax,d,tuple(r)))
    return B
def rate_low(K,L,S):
    """largest kappa with spectral radius <= 1 of the kernel weighted by exp(kappa * displacement along axis 0)"""
    B=bonds(L); ix=lambda p:p[0]+L*p[1]+L*L*p[2]; n=len(B); t=np.tanh(K)
    M=np.array([[t*S[ix(b[3]),ix(c[0])]*(0 if (c[0]==b[3] and c[1]==b[1] and c[2]==-b[2]) else 1) for c in B] for b in B])
    disp=np.array([[c[0][0]-b[3][0]+(c[2] if c[1]==0 else 0) for c in B] for b in B],float)
    rho=lambda k: max(abs(np.linalg.eigvals(M*np.exp(k*disp))))
    r0=rho(0)
    if r0>=1: return r0,None
    lo,hi=0,5
    for _ in range(30):
        m=(lo+hi)/2
        if rho(m)<1: lo=m
        else: hi=m
    return r0,lo
def rate_up(K,L):
    A,N,un,sp=layer(L); v=np.exp(-2*K); H=v**(un/2.0); 
    e=np.ones(N); o=sum(sp)*1.0; le=lo=0
    for _ in range(400):
        e2=H*T(H*e,A,v); l1=np.linalg.norm(e2)/np.linalg.norm(e); e=e2/np.linalg.norm(e2)
        o2=H*T(H*o,A,v); o2=(o2-o2[::-1])/2; l2=np.linalg.norm(o2)/np.linalg.norm(o); o=o2/np.linalg.norm(o2)
        if abs(l1-le)<1e-14*l1 and abs(l2-lo)<1e-14*l2: break
        le,lo=l1,l2
    c=max(((e*sp[i]*o).sum())**2 for i in range(A))
    return np.log(l1/l2),c
if __name__=='__main__':
    for K in map(float,sys.argv[1:]):
        out='K=%.3f  plane %.4f '%(K,-np.log(np.tanh(K))-2*K)
        for L in (1,2,3,4):
            S=tile_corr(K,L); r,k=rate_low(K,L,S); m,c=rate_up(K,L)
            out+='| L%d %s..%.4f (c=%.3f, rho0 %.3f) '%(L,'%.4f'%k if k else '  -   ',m,c,r)
        print(out,flush=True)
