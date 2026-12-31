# Third checks (agent "rotations"): mirror positivity at imaginary angles (Step 6 of section.tex) for fields that are NOT rotation invariant.
import os; HERE=os.path.dirname(os.path.abspath(__file__))
import os, sys, io, json, time
os.environ["OMP_NUM_THREADS"]="1"; os.environ["OPENBLAS_NUM_THREADS"]="1"
import numpy as np
src=open(os.path.join(HERE,'checks.py')).read().split('# ---------- Test 1')[0]; exec(src)       # imports, haf
body=open(os.path.join(HERE,'checks.py')).read()
exec(body[body.index('# ---------- Test 2'):body.index("X=rng.normal(size=(4,3)); out['test2_V_freq")])
exec(body[body.index('def G0(x)'):body.index("x=rng.normal(size=(20,3)); vals")])
rng=np.random.default_rng(3); out={}; t0=time.time()
def coeff(F,X,n):
    X=np.asarray(X); v=np.array([F(X@Rz(2*np.pi*k/n).T) for k in range(n)]); return np.fft.fft(v)/n
def table(F,lists,n,ts):
    N=len(lists); r=np.array([-1,1,1.]); C=np.array([[coeff(F,np.concatenate([A*r,B]),n) for B in lists] for A in lists])
    ms=np.array([m if m<=n//2 else m-n for m in range(n)]); use=[k for k in range(n) if ms[k]%4==0 and abs(ms[k])<n//2]
    res={}
    for d in (0,1):
        for t in ts:
            G=sum(C[:,:,k]*np.exp(-ms[k]*t+1j*ms[k]*np.pi/4*d) for k in use); w=np.sqrt(np.abs(np.diag(G))); G=G/np.outer(w,w)
            res['%s plane, t=%.2f'%('diagonal' if d else 'axial',t)]=float('%.4g'%np.linalg.eigvalsh((G+G.conj().T)/2)[0])
    return res
ts=(0,0.25,0.5,1.0,1.5)
def one(c,s,m,lam):
    def F(X): x=X[0]-X[1]; r2=x[0]**2+x[1]**2; return (c+s*np.cos(m*np.arctan2(x[1],x[0])))/r2**lam
    return F
pts=[np.array([[rng.uniform(.5,1.5),rng.uniform(-1,1),0.]]) for _ in range(5)]
for nm,a in {'(2+cos8t)/r^8 size 4':(2,1,8,4),'(20+cos8t)/r^6 size 3':(20,1,8,3),'(20+cos8t)/r^7.8 size 3.9':(20,1,8,3.9),'(20+cos4t)/r^8':(20,1,4,4),'(20-cos4t)/r^8':(20,-1,4,4)}.items():
    out['plane, one point: '+nm]=table(one(*a),pts,32,ts)
two=[np.stack([rng.uniform(.5,1.5,2),rng.uniform(-1,1,2),rng.uniform(-1,1,2)],1) for _ in range(4)]
out['V field, two points']=table(P4V,two,16,ts)
out['J field (free currents, size 2), two points']=table(PJ,two,16,ts)
out['seconds']=time.time()-t0
print(json.dumps(out,indent=1)); json.dump(out,open(os.path.join(HERE,'checks3.json'),'w'),indent=1)
