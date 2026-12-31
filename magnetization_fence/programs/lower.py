"""Lower fence with a certificate.  M^2 >= sum_x w_x G_D(x) - A*I(w),  A = t+1/t-2 g_D,  I(w) = int (w^)_+/E = sum w_x C(x) + int (w^)_-/E.
The last integral is bounded from above cell by cell: exact cell mean of -w^ where w^<0 in the whole cell, a Lipschitz bound in mixed cells, 1/E at the corner next to 0."""
import numpy as np, itertools, json, sys
import os
D=os.path.join(os.path.dirname(os.path.abspath(__file__)),'data')+os.sep
GR={tuple(map(int,k.split())):v for k,v in json.load(open(D+'green.json')).items()}
def load(K): 
    d={}
    for l in open(D+'bar_%s.txt'%K):
        a=l.split(); d[tuple(map(int,a[:3]))]=float(a[3])
    return d
def cells(n):
    I=np.array([(i,j,k) for i in range(n) for j in range(i+1) for k in range(j+1)]); mult=np.array([{3:6,2:3,1:1}[len(set(r))] for r in map(tuple,I)],float)
    return I,mult
def bound_neg(w,n=360):
    """upper bound of (1/pi^3) int_{[0,pi]^3} (w^)_- / E, by sums over n^3 cells (symmetry: i>=j>=k), one plane i after the other"""
    h=np.pi/n; idx=np.arange(n); mx=max(max(x) for x in w)
    co=np.array([np.cos((idx+.5)*h*m) for m in range(mx+1)]); si=np.array([np.sinc(m*h/2/np.pi) for m in range(mx+1)])
    e=2*(1-np.cos(idx*h)); lip=sum(abs(c)*sum(x) for x,c in w.items()); r=lip*h/2; tot=0.0
    J,Kk=np.tril_indices(n)                      # pairs j>=k
    for i in range(n):
        m=J<=i; j=J[m]; k=Kk[m]; wc=np.zeros(len(j)); av=np.zeros(len(j))
        for x,c in w.items():
            q=sorted(set(itertools.permutations(x))); s=sum(co[p[0]][i]*co[p[1]][j]*co[p[2]][k] for p in q)*(c/len(q))
            wc+=s; av+=s*si[x[0]]*si[x[1]]*si[x[2]]
        neg=wc+r<=0; mix=(~neg)&(wc-r<0)
        if not (neg|mix).any(): continue
        E=e[i]+e[j]+e[k]; mult=np.where((i==j)&(j==k),1,np.where((i==j)|(j==k),3,6))
        s=neg|mix; assert E[s].min()>0
        tot+=float((mult[s]*np.where(neg,-av,r-wc)[s]/E[s]).sum())
    return tot/n**3
def value(K,w,G,n=360):
    t=np.tanh(float(K)); A=t+1/t-2*G[(1,0,0)]
    assert abs(sum(w.values())-1)<1e-12 and all(v>=0 for x,v in w.items() if x!=(0,0,0))
    I=sum(c*GR[x] for x,c in w.items())+bound_neg(w,n)
    return sum(c*G[x] for x,c in w.items())-A*I, A, I
def lp(K,G,n=24):
    from scipy.optimize import linprog
    I,mult=cells(n); P=(I+.5)*np.pi/n; W=mult/n**3; E=(2*(1-np.cos(P))).sum(1); inv=W/E; inv[0]+=GR[(0,0,0)]-inv.sum()
    t=np.tanh(float(K)); A=t+1/t-2*G[(1,0,0)]; X=[x for x in G if x!=(0,0,0) and max(x)<=3]
    ch=lambda x: sum(np.prod(np.cos(P*np.array(p)),1) for p in itertools.permutations(x))/6
    c=np.zeros(len(inv)+1);c[0]=1
    r=linprog(c,A_ub=-np.array([np.r_[1,A*inv*ch(x)] for x in X]),b_ub=-np.array([G[x] for x in X]),A_eq=np.r_[1,A*inv][None],b_eq=[1],bounds=[(None,None)]+[(0,1)]*len(inv),method='highs')
    w={x:round(float(-v),4) for x,v in zip(X,r.ineqlin.marginals) if -v>5e-5}; w[(0,0,0)]=round(1-sum(w.values()),10)
    return r.fun,w
if __name__=='__main__':
    out={}
    for K in sys.argv[1:]:
        G=load(K); f,w=lp(K,G); v,A,I=value(K,w,G); one=1-A*GR[(0,0,0)]
        out[K]={'w':{' '.join(map(str,x)):c for x,c in w.items()},'M2':v}
        print(K,'LP %.5f certified %.5f  (one site: %.5f)  g_D %.5f A %.5f I %.6f'%(f,v,one,G[(1,0,0)],A,I),flush=True)
    json.dump(out,open(D+'weights_%s.json'%sys.argv[1],'w'),indent=1)
