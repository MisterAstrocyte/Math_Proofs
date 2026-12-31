# Second checks for the same paper (Sections 3 and 5). Ordinary numbers; the boosted Gram matrices with 50 digits.
import os; HERE=os.path.dirname(os.path.abspath(__file__))
import os
os.environ["OMP_NUM_THREADS"]="1"; os.environ["OPENBLAS_NUM_THREADS"]="1"
import numpy as np, json, time, itertools
import mpmath as mp
rng=np.random.default_rng(11); out={}; t0=time.time(); mp.mp.dps=50

# Note: the lists of Test 4 are not fast enough to show a violation; checks3.py (imaginary angles) shows them.
# ---------- Test 4: plane, one-point lists that look like fast states. P2=(c+s*cos(m*th))/r^(2 lam); diagonal plane: th -> th+pi/4
def mineig(c,s,m,lam,diag,n=22,tt=mp.mpf(1)/4,dy=mp.mpf(3)/10):
    sg=s*(mp.cos(m*mp.pi/4) if diag else 1)
    M=mp.matrix(n,n)
    for i in range(n):
        for j in range(n):
            a=2*tt; b=(j-i)*dy; r2=a*a+b*b; z=mp.mpc(a,b)
            M[i,j]=(c+sg*mp.re(z**m)/r2**(mp.mpf(m)/2))/r2**lam
    E=mp.eigsy(M,eigvals_only=True); return [mp.nstr(E[0],5),mp.nstr(E[n-1],5)]
T={}
for name,a in {'(2+cos8t)/r^8 (size 4)':(2,1,8,4),'(20+cos8t)/r^6 (size 3)':(20,1,8,3),'(20+cos8t)/r^7 (size 3.5)':(20,1,8,mp.mpf(7)/2),
               '(20+cos4t)/r^8':(20,1,4,4),'(20-cos4t)/r^8':(20,-1,4,4),'1/r^6':(1,0,8,3)}.items():
    T[name]={'axial':mineig(*a,False),'diagonal':mineig(*a,True)}
out['test4_[smallest,largest]_eigenvalue']=T

# ---------- Test 5: positivity at imaginary angles for two-point lists, Gaussian field with P2=(2+cos8t)/r^8 in the plane
def P2(x): r2=x@x; return (2+np.cos(8*np.arctan2(x[1],x[0])))/r2**4
def P4(X): return P2(X[0]-X[1])*P2(X[2]-X[3])+P2(X[0]-X[2])*P2(X[1]-X[3])+P2(X[0]-X[3])*P2(X[1]-X[2])
def rot(t): c,s=np.cos(t),np.sin(t); return np.array([[c,-s],[s,c]])
def cm(X,n=64):
    v=np.array([P4(X@rot(2*np.pi*k/n).T) for k in range(n)]); return np.fft.fft(v)/n     # v=sum c_m e^{i m theta}
L=[np.stack([rng.uniform(0.5,1.5,2),rng.uniform(-1,1,2)],1) for _ in range(5)]
ref=lambda C:C*np.array([-1,1.])
C=np.array([[cm(np.concatenate([ref(A),B])) for B in L] for A in L]); ms=np.array([m if m<=32 else m-64 for m in range(64)])
use=[k for k in range(64) if ms[k]%4==0 and abs(ms[k])<=16]
r5={}
for t in (-0.6,-0.3,0,0.3,0.6):
    for d in (0,1):
        G=sum(C[:,:,k]*np.exp(-ms[k]*t)*np.exp(1j*ms[k]*np.pi/4*d) for k in use)
        w=np.sqrt(np.abs(np.diag(G))); r5['t=%.1f %s'%(t,'diagonal' if d else 'axial')]=float(np.linalg.eigvalsh(G/np.outer(w,w))[0])
out['test5_smallest_eigenvalue_at_imaginary_angle']=r5
out['test5_frequencies_seen']=sorted(int(abs(ms[k])) for k in range(33) if np.abs(C[:,:,k]).max()>1e-9*np.abs(C).max())

# ---------- Test 6: strip of the Ising magnet in the plane (width 6, critical coupling): bounds at complex gaps
W=6; b=0.5*np.log(1+np.sqrt(2)); S=np.array(list(itertools.product((1,-1),repeat=W)),float)
row=np.exp(0.5*b*(S*np.roll(S,1,1)).sum(1)); V=row[:,None]*np.exp(b*S@S.T)*row[None,:]
E,U=np.linalg.eigh(V); H=-np.log(E/E[-1]); Om=U[:,-1]*np.sign(U[:,-1].sum())
sg=[U.T@np.diag(S[:,k])@U for k in range(W)]; om=U.T@Om      # spins in the eigenbasis
def P(gaps,ys):
    v=sg[ys[-1]]@om.astype(complex)
    for g,y in zip(gaps[::-1],ys[:-1][::-1]): v=sg[y]@(np.exp(-g*H)*v)
    return om@v
Sf=lambda t:max(abs(P([t],[0,k])) for k in range(W))
r6={'smallest eigenvalue of the row matrix':float(E[0])}
for d in (1,2,4):
    lamb=sum(Sf(d*j) for j in range(1,4000)); B=np.diag(np.exp(-d/2*H))@sg[0]@np.diag(np.exp(-d/2*H))
    worst={4:0.,6:0.}
    for k in worst:
        for tr in range(4000):
            g=d+np.exp(rng.normal(0,1.5,k-1)+1j*np.pi/2*rng.choice([-1,1],k-1)*(1-10**rng.uniform(-4,0,k-1)))
            worst[k]=max(worst[k],abs(P(list(g),list(rng.integers(0,W,k))))/lamb**(k/2))
    r6['d=%d'%d]={'norm of e^{-dH/2} s e^{-dH/2}':float(np.abs(np.linalg.eigvalsh(B)).max()),'bound (sum f(dj))^(1/2)':float(lamb**.5),
                  'max |P_4|/bound^4':worst[4],'max |P_6|/bound^6':worst[6]}
out['test6_strip']=r6
out['seconds']=time.time()-t0
print(json.dumps(out,indent=1)); json.dump(out,open(os.path.join(HERE,'checks2.json'),'w'),indent=1)
