"""Infrared bound (Proposition 6) on tori of L = 4, 6, 8 by 4 or 6 atoms, 36 random pairs of couplings.  python3 smalltorus.py"""
import numpy as np, itertools
def states(n): 
    a=np.arange(2**n)[:,None]>>np.arange(n)[None,:]&1
    return (1-2*a).astype(float)
def layer_bonds(L1,L2):
    b=[]
    for x in range(L1):
        for y in range(L2):
            i=x*L2+y
            b.append((i,((x+1)%L1)*L2+y)); b.append((i,x*L2+(y+1)%L2))
    return b
def apply_V(v,n,Kp):
    """multiply the vector(s) v (2^n, m) by prod exp(Kp s s')"""
    A=np.array([[np.exp(Kp),np.exp(-Kp)],[np.exp(-Kp),np.exp(Kp)]]); m=v.shape[1]
    for i in range(n):
        v=v.reshape(-1,2,2**i,m); v=np.einsum('ab,xbym->xaym',A,v)
    return v.reshape(2**n,m)
def torus_corr(L1,L2,Lz,K,Kp,bonds=None):
    """exact correlations <s_0 s_(x,n)> and <s_0 s_1 ...> on the torus (periodic in all directions), through the transfer matrix"""
    n=L1*L2; S=states(n); b=layer_bonds(L1,L2) if bonds is None else bonds
    E=sum(S[:,i]*S[:,j] for i,j in b) if len(b) else 0*S[:,0]
    D=np.exp(K*(E-(len(b)))) 
    # full transfer matrix is 2^n x 2^n: n<=8..9 only
    T=apply_V(np.diag(D),n,Kp).T   # T = D V  (row: layer k, column: layer k+1)
    P=[np.eye(2**n)]
    for k in range(Lz): 
        q=P[-1]@T; P.append(q)
    Z=np.trace(P[Lz]); 
    G=np.zeros((n,Lz))
    for k in range(Lz):
        # tr( S_0 T^k S_x T^(Lz-k) )
        M=(S[:,0][:,None]*P[k])*(P[Lz-k].T)
        G[:,k]=(M.sum(0)@S)/Z
    return G,S,P,Z

if __name__=='__main__':
    rng=np.random.default_rng(1); worst=9
    for L in (4,6,8):
        b=[(i,(i+1)%L) for i in range(L)]
        for Lz in (4,6):
            for _ in range(6):
                K,Kp=rng.uniform(0.02,1.2,2); G,S,P,Z=torus_corr(1,L,Lz,K,Kp,b)
                t,tp=np.tanh(K),np.tanh(Kp); a=t+1/t-2*G[1,0]; ap=tp+1/tp-2*G[0,1]
                for k1 in range(L):
                    for k2 in range(Lz):
                        if k1==k2==0: continue
                        ph=np.cos(2*np.pi*k1*np.arange(L)/L)[:,None]*np.cos(2*np.pi*k2*np.arange(Lz)/Lz)[None,:]
                        Gh=(G*ph).sum(); bd=1/((2-2*np.cos(2*np.pi*k1/L))/a+(2-2*np.cos(2*np.pi*k2/Lz))/ap); worst=min(worst,bd/Gh)
    print('smallest bound/value =',worst)
