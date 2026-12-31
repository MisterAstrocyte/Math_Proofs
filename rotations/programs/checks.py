# Checks of the examples in Section 4 of "Every scaling limit of the critical Ising magnet is invariant under rotations". Ordinary numbers. One thread.
import os; HERE=os.path.dirname(os.path.abspath(__file__))
import os
os.environ["OMP_NUM_THREADS"]="1"; os.environ["OPENBLAS_NUM_THREADS"]="1"
import numpy as np, itertools, json, time
rng=np.random.default_rng(5); out={}; t0=time.time()

def haf(M):
    n=len(M)
    if n==0: return 1.0
    s=0.0; r=list(range(1,n))
    for j in r:
        k=[a for a in r if a!=j]
        s=s+M[0][j]*haf([[M[a][b] for b in k] for a in k])
    return s

# ---------- Test 1: plane, one-point lists, covariance h(theta)/r^(2 lam) : which harmonics are mirror positive?
def gram1(cov,pts,swap):
    n=len(pts); G=np.zeros((n,n))
    for i in range(n):
        x,y=pts[i]; xx=(y,x) if swap else (-x,y)
        for j in range(n):
            G[i,j]=cov(pts[j][0]-xx[0],pts[j][1]-xx[1])
    d=np.sqrt(np.abs(np.diag(G))); return G/np.outer(d,d)
def cov_h(c,m,lam): return lambda a,b:(c+np.cos(m*np.arctan2(b,a)))/(a*a+b*b)**lam
def minE(c,m,lam):
    lo=[1e9,1e9]
    for tr in range(300):
        n=6; r=np.exp(rng.normal(0,1.5,n)); u=rng.uniform(-1.55,1.55,n)
        P=np.stack([r*np.cos(u),r*np.sin(u)],1)           # half plane x1>0
        w=np.pi/4; R=np.array([[np.cos(w),np.sin(w)],[-np.sin(w),np.cos(w)]])
        Q=P@R.T                                           # half plane x1>x2
        lo[0]=min(lo[0],np.linalg.eigvalsh(gram1(cov_h(c,m,lam),P,False))[0])
        lo[1]=min(lo[1],np.linalg.eigvalsh(gram1(cov_h(c,m,lam),Q,True))[0])
    return lo
out['test1_plane_min_eigenvalue_axial_diagonal']={'(2+cos8t)/r^8':minE(2,8,4.0),'(20+cos4t)/r^8':minE(20,4,4.0),'(20-cos4t)/r^8 as (-20+cos4t)*(-1)':None,
  '(20+cos8t)/r^6':minE(20,8,3.0),'1/r^6':minE(1,0,3.0)}
f=lambda a,b:(20-np.cos(4*np.arctan2(b,a)))/(a*a+b*b)**4
lo=[1e9,1e9]
for tr in range(300):
    n=6; r=np.exp(rng.normal(0,1.5,n)); u=rng.uniform(-1.55,1.55,n)
    P=np.stack([r*np.cos(u),r*np.sin(u)],1); w=np.pi/4; R=np.array([[np.cos(w),np.sin(w)],[-np.sin(w),np.cos(w)]])
    lo[0]=min(lo[0],np.linalg.eigvalsh(gram1(f,P,False))[0]); lo[1]=min(lo[1],np.linalg.eigvalsh(gram1(f,P@R.T,True))[0])
out['test1_plane_min_eigenvalue_axial_diagonal']['(20-cos4t)/r^8 as (-20+cos4t)*(-1)']=lo

# ---------- Test 2: sigma = sqrt(3) V_I : isotropic two-point function, four-point function not isotropic
De=1.25
def K(i,x): r2=x@x; return (1-2*x[i]**2/r2)/r2**De
def P2V(x): return sum(K(i,x) for i in range(3))
def P4V(X): return 3*sum(K(i,X[0]-X[1])*K(i,X[2]-X[3])+K(i,X[0]-X[2])*K(i,X[1]-X[3])+K(i,X[0]-X[3])*K(i,X[1]-X[2]) for i in range(3))
def Rz(t): c,s=np.cos(t),np.sin(t); return np.array([[c,-s,0],[s,c,0],[0,0,1.]])
def freqs(F,X,n=64):
    v=np.array([F(X@Rz(2*np.pi*k/n).T) for k in range(n)]); c=np.fft.fft(v)/n
    a=np.abs(c); M=a.max(); return {m:float(a[m]/M) for m in range(0,n//2+1) if a[m]/M>1e-9}
X=rng.normal(size=(4,3)); out['test2_V_frequencies_P4']=freqs(P4V,X)
out['test2_V_P2_minus_isotropic']=max(abs(P2V(x)*(x@x)**De-1) for x in rng.normal(size=(50,3)))
# mirror positivity in the diagonal plane x1=x2: F=[x,x+e1]-[x,x+e2], far from the plane
def sw(x): return np.array([x[1],x[0],x[2]])
def ax(x): return np.array([-x[0],x[1],x[2]])
e=np.eye(3)
for T in (2.,5.,20.,100.):
    b=np.array([T+1.,-T,0.]); L=[[b,b+e[0]],[b,b+e[1]]]
    G=np.array([[P4V([sw(a) for a in A]+B) for B in L] for A in L]); v=np.array([1,-1.]); out.setdefault('test2_V_diagonal_plane_<F,F>',{})[T]=float(v@G@v)
    b=np.array([T+1.,0.,0.]); L=[[b,b+e[0]],[b,b+e[1]]]
    G=np.array([[P4V([ax(a) for a in A]+B) for B in L] for A in L]); out.setdefault('test2_V_axial_plane_<F,F>',{})[T]=float(v@G@v)

# ---------- Test 3: sigma = sum_A J^A_A, J^A_i = a d_i b - b d_i a, free massless fields in space (size exactly 2)
def G0(x): return 1/np.sqrt(x@x)
def G1(i,x): return -x[i]/(x@x)**1.5
def G2(i,x): r2=x@x; return -1/r2**1.5+3*x[i]**2/r2**2.5
def cv(i,p,q,x):   # cov( d^p a(x1), d^q a(x2) ), x=x1-x2
    if p==0 and q==0: return G0(x)
    if p==1 and q==0: return G1(i,x)
    if p==0 and q==1: return -G1(i,x)
    return -G2(i,x)
def JJ(i,X):       # full correlator of J_i at the points X (one copy)
    n=len(X)
    if n==0: return 1.0
    if n%2: return 0.0
    tot=0.0
    for s in itertools.product((0,1),repeat=n):   # s=0: a d b ; s=1: -(da) b
        M=[[0.0 if j==k else cv(i,s[j],s[k],X[j]-X[k]) for k in range(n)] for j in range(n)]
        N=[[0.0 if j==k else cv(i,1-s[j],1-s[k],X[j]-X[k]) for k in range(n)] for j in range(n)]
        tot+=(-1)**sum(s)*haf(M)*haf(N)
    return tot
def PJ(X):
    n=len(X); C={}
    for i in range(3):
        for r in range(0,n+1,2):
            for S in itertools.combinations(range(n),r): C[i,S]=JJ(i,[X[k] for k in S])
    tot=0.0
    for asg in itertools.product(range(3),repeat=n):
        S=[tuple(k for k in range(n) if asg[k]==i) for i in range(3)]
        if any(len(s)%2 for s in S): continue
        tot+=C[0,S[0]]*C[1,S[1]]*C[2,S[2]]
    return tot
x=rng.normal(size=(20,3)); vals=[PJ(np.array([y,0*y]))*(y@y)**2 for y in x]
out['test3_J_P2_times_r^4 (min,max)']=[float(min(vals)),float(max(vals))]
out['test3_J_frequencies_P4']=freqs(PJ,rng.normal(size=(4,3)),n=32)
out['test3_J_frequencies_P6']=freqs(PJ,rng.normal(size=(6,3)),n=32)
out['seconds']=time.time()-t0
print(json.dumps(out,indent=1)); json.dump(out,open(os.path.join(HERE,'checks.json'),'w'),indent=1)
