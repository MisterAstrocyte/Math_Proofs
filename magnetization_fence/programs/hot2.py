"""kappa_L and the constant B for the tiles L=1..5 (L=5 from the output of cube.c)"""
import numpy as np, sys, itertools, os
HERE=os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0,HERE); import hot
def S5(fn,L=5):
    S=np.full((L**3,L**3),np.nan); ix=lambda p:p[0]+L*p[1]+L*L*p[2]
    R=[l.split() for l in open(fn)]
    ops=[(p,s) for p in itertools.permutations(range(3)) for s in itertools.product((0,1),repeat=3)]
    f=lambda q,o:tuple(L-1-q[o[0][i]] if o[1][i] else q[o[0][i]] for i in range(3))
    for r in R:
        a=tuple(map(int,r[:3])); b=tuple(map(int,r[3:6])); c=float(r[6])
        for o in ops: i=ix(f(a,o)); j=ix(f(b,o)); S[i,j]=c; S[j,i]=c
    return S
def kernel(K,L,S):
    B=hot.bonds(L); ix=lambda p:p[0]+L*p[1]+L*L*p[2]; t=np.tanh(K)
    y=np.array([ix(b[3]) for b in B]); x=np.array([ix(b[0]) for b in B]); M=t*S[np.ix_(y,x)]
    for i,b in enumerate(B):
        for j,c in enumerate(B):
            if c[0]==b[3] and c[1]==b[1] and c[2]==-b[2]: M[i,j]=0
    yx=np.array([b[3][0] for b in B]); xx=np.array([b[0][0] for b in B]); d=np.array([b[2] if b[1]==0 else 0 for b in B])
    return B,M,x,y,xx+d,yx
def run(K,L,S,frac=.98):
    B,M,x,y,out,inn=kernel(K,L,S); t=np.tanh(K); disp=out[None,:]-inn[:,None]
    rho=lambda k:max(abs(np.linalg.eigvals(M*np.exp(k*disp)))); r0=rho(0)
    if r0>=1: return r0,None,None,None
    lo,hi=0.,4.
    for _ in range(26):
        m=(lo+hi)/2
        if rho(m)<1: lo=m
        else: hi=m
    def total(k): # best start a: sum_z exp(k(z-a)_1) G <= ...
        zx=np.array([i%L for i in range(L**3)],float); W=S*np.exp(k*(zx[None,:]-zx[:,None])); s=W.sum(1)
        U=np.linalg.solve(np.eye(len(B))-M*np.exp(k*disp),s[y]); assert U.min()>0
        G=t*S[:,x]*np.exp(k*(out[None,:]-zx[:,None])); return float((s+G@U).min())
    return r0,lo,total(frac*lo),total(0.)
if __name__=='__main__':
    for K in map(float,sys.argv[1:]):
        for L in (1,2,3,4,5):
            try: S=hot.tile_corr(K,L) if L<5 else S5(os.path.join(HERE,'data','cube5_%.2f.txt')%K)
            except FileNotFoundError: continue
            r0,k,B,ch=run(K,L,S)
            print('K %.2f L %d rho0 %.4f'%(K,L,r0),'kappa %.5f  B(0.98 kappa) %.3f  chi <= %.3f'%(k,B,ch) if k else '-',flush=True)
