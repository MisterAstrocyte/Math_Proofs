"""The conjecture about stronger vertical bonds, attacked by a search.  Everything in part 1 and 2 is exact (fractions, standard Python).
   python3 counterexample.py      about 10 seconds; part 3 needs numpy"""
from fractions import Fraction as F
from itertools import product, combinations
def means(B,H,k,b,V):
    """B columns, layers 1-H..H.  k[(x,y)] = e^(2K_xy) inside every layer, b[x] = e^(2 b_x): bond of column x to a fixed side wall (+ above, - below), V[x] = e^(2 Kz) of column x.
    Fixed spins + above and - below.  Returns the mean spins of the layers 1..H for each column."""
    S=list(product((-1,1),repeat=B)); L=2*H; lo,hi=(-1,)*B,(1,)*B
    def D(s,j):
        w=F(1)
        for (x,y),q in k.items():
            if s[x]==s[y]: w*=q
        for x in range(B):
            if s[x]==(1 if j>=H else -1): w*=b[x]
        return w
    def t(s,u):
        w=F(1)
        for x in range(B):
            if s[x]==u[x]: w*=V[x]
        return w
    T={(s,u):t(s,u) for s in S for u in S}; f=[{s:T[lo,s]*D(s,0) for s in S}]
    for j in range(1,L): f.append({u:D(u,j)*sum(f[-1][s]*T[s,u] for s in S) for u in S})
    g={L-1:{s:T[s,hi] for s in S}}
    for j in range(L-2,-1,-1): g[j]={s:sum(T[s,u]*D(u,j+1)*g[j+1][u] for u in S) for s in S}
    Z=sum(f[-1][s]*T[s,hi] for s in S); return [[sum(f[j][s]*g[j][s]*s[x] for s in S)/Z for j in range(H,L)] for x in range(B)]
def show(name,a,c):
    print("  ",name); out=False
    for x in range(len(a)): out|=any(q<p for p,q in zip(a[x],c[x])); print("      column %d:"%x,", ".join("%.9f -> %.9f%s"%(float(p),float(q)," falls" if q<p else "") for p,q in zip(a[x],c[x])))
    return out
if __name__=='__main__':
    print("1. Two columns, four layers above and four below the wall, 16 spins.  e^(2K)=12 between the columns, e^(2b)=7/2 from column 0 to a side wall, the same Kz everywhere")
    k,b={(0,1):F(12)},[F(7,2),F(1)]; r=show("e^(2 Kz) from 10 to 15",means(2,4,k,b,[F(10)]*2),means(2,4,k,b,[F(15)]*2)); print("   a mean spin falls:",r)
    print("2. Three columns in a row without side walls, two layers above and two below, 12 spins.  e^(2K)=22; e^(2 Kz)=1000 in the outer columns, small in the middle one (column 0)")
    k,b={(0,1):F(22),(0,2):F(22)},[F(1)]*3; r=show("middle column from 1 to 11/10, the outer ones fixed",means(3,2,k,b,[F(1),F(1000),F(1000)]),means(3,2,k,b,[F(11,10),F(1000),F(1000)])); print("   a mean spin falls:",r)
    r=show("all three times 11/10, from 6/5, 1000, 1000",means(3,2,k,b,[F(6,5),F(1000),F(1000)]),means(3,2,k,b,[F(66,50),F(1100),F(1100)])); print("   a mean spin falls:",r)
    print("3. The cubic lattice itself: the same K for all bonds inside the layers and to the side walls.  Smallest dm/dKz, divided by 1-m^2, over all atoms above the wall and 81 pairs (K,Kz)")
    import numpy as np
    def grid(a,b,H,K,V):
        B=a*b; S=np.array(list(product((1,-1),repeat=B)),float); e=np.zeros(len(S)); side=np.zeros(B)
        for i in range(a):
            for j in range(b):
                for di,dj in ((1,0),(0,1),(-1,0),(0,-1)):
                    u,v=i+di,j+dj
                    if 0<=u<a and 0<=v<b: e+=S[:,i*b+j]*S[:,u*b+v]*(di+dj>0)
                    else: side[i*b+j]+=1
        L=2*H; c,s=np.exp(V),np.exp(-V); D=[np.exp(K*(e+q*(S@side))) for q in [-1]*H+[1]*H]; D=[d/d.max() for d in D]; s1=S.sum(1)
        def T(v):
            v=v.reshape((2,)*B)
            for x in range(B): p,q=v.take(0,x),v.take(1,x); v=np.stack([c*p+s*q,s*p+c*q],x)
            return v.reshape(-1)
        def dT(v):
            o=0; v=v.reshape((2,)*B)
            for y in range(B):
                w=v
                for x in range(B): p,q=w.take(0,x),w.take(1,x); z=-s if x==y else s; w=np.stack([c*p+z*q,z*p+c*q],x)
                o=o+w
            return o.reshape(-1)
        def run(sg):
            out={}; v=None
            for j in (range(L) if sg<0 else range(L-1,-1,-1)):
                if v is None: v=np.exp(sg*V*s1); d=v*sg*s1
                else: v,d=T(v),T(d)+dT(v)
                v=v*D[j]; d=d*D[j]; m=v.max(); v=v/m; d=d/m; out[j]=(v,d)
            return out
        A,C=run(-1),run(1); w=9
        for j in range(H,L): p=A[j][0]*C[j][0]/D[j]; dp=(A[j][1]*C[j][0]+A[j][0]*C[j][1])/D[j]; Z=p.sum(); m=p@S/Z; dm=dp@S/Z-m*dp.sum()/Z; w=min(w,(dm/(1-m*m)).min())
        return w
    for a,b,H in ((1,2,3),(1,3,4),(1,5,4),(2,2,4),(2,3,4),(3,3,2),(3,3,4),(3,3,7)):
        w,K,V=min((grid(a,b,H,K,V),K,V) for K in (.03,.0866,.15,.25,.35,.45,.6,.8,1.1) for V in (.05,.1,.2,.3,.4,.6,.8,1.1,1.5)); print("   base %d x %d, %d layers on each side: %.1e at K=%g, Kz=%g   %s"%(a,b,H,w,K,V,"no violation" if w>0 else "VIOLATION"))
