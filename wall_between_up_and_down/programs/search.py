"""The search that found the counterexamples: random small magnets, one and the same Kz for all columns, bonds K_xy inside the layers and b_x to the side walls (+ above, - below).
The magnets with the smallest dm/dKz above the wall are kept and changed a little, 120 rounds.  python3 search.py   (numpy, ten seconds)"""
import numpy as np, itertools, sys, time
def value(B,H,lk,b,V):
    n=len(lk); S=np.array(list(itertools.product((1,-1),repeat=B)),float); pr=list(itertools.combinations(range(B),2)); L=2*H
    D0=np.exp(sum(lk[:,i,None]*(S[:,p]*S[:,q])[None] for i,(p,q) in enumerate(pr))) if pr else np.ones((n,2**B)); U=np.exp(np.einsum('nx,sx->ns',b,S)); D=[D0/U]*H+[D0*U]*H
    G=S@S.T; T=np.exp(V[:,None,None]*G[None]); s1=S.sum(1)
    def run(sg):
        o=range(L) if sg<0 else range(L-1,-1,-1); v=None; out={}
        for j in o:
            if v is None: v=np.exp(sg*V[:,None]*s1[None]); d=v*sg*s1[None]
            else: d=np.einsum('nst,nt->ns',T,d)+np.einsum('nst,nt->ns',T*G[None],v); v=np.einsum('nst,nt->ns',T,v)
            v=v*D[j]; d=d*D[j]; c=v.max(1)[:,None]; v=v/c; d=d/c; out[j]=(v,d)
        return out
    a=run(-1); c=run(1); w=np.full(n,9.)
    for j in range(H,L):
        p=a[j][0]*c[j][0]/D[j]; dp=(a[j][1]*c[j][0]+a[j][0]*c[j][1])/D[j]; Z=p.sum(1); m=np.einsum('ns,sx->nx',p,S)/Z[:,None]; dm=np.einsum('ns,sx->nx',dp,S)/Z[:,None]-m*(dp.sum(1)/Z)[:,None]; w=np.minimum(w,np.where(1-m*m>1e-4,dm/(1-m*m+1e-300),9.).min(1))
    return w
rng=np.random.default_rng(11); t0=time.time(); tot=0
for B,H in ((2,2),(2,4),(3,2),(3,4),(3,6),(4,2),(4,3),(4,5),(5,2),(5,3)):
    P=B*(B-1)//2; N=3000 if B<4 else 1000 if B<5 else 300; best=(9.,)
    for rep in range(5):
        k=np.exp(rng.uniform(-4,1.2,(N,P)))*(rng.random((N,P))<.75); b=np.exp(rng.uniform(-5,1,(N,B)))*(rng.random((N,B))<.4); V=np.exp(rng.uniform(-3,.7,N)); w=value(B,H,k,b,V); tot+=N; i=w.argsort()[:50]; k,b,V,w=k[i],b[i],V[i],w[i]; s=.5
        for it in range(120):
            k2=np.clip(k*np.exp(s*rng.normal(size=k.shape))+(rng.random(k.shape)<.03)*rng.exponential(.5,k.shape),0,3); b2=np.clip(b*np.exp(s*rng.normal(size=b.shape))+(rng.random(b.shape)<.03)*rng.exponential(.3,b.shape),0,3); V2=np.clip(V*np.exp(s*rng.normal(size=V.shape)),.02,2.)
            w2=value(B,H,k2,b2,V2); tot+=len(w2); g=w2<w; k[g],b[g],V[g],w[g]=k2[g],b2[g],V2[g],w2[g]; s*=.975
        j=w.argmin()
        if w[j]<best[0]: best=(w[j],np.round(k[j],3),np.round(b[j],3),round(float(V[j]),3))
    print("base %d, %d layers on each side: %.2e"%(B,H,best[0]),*best[1:],"%.0fs"%(time.time()-t0),flush=True)
print(tot,"magnets")
