"""gap_check.py (ordinary high precision numbers, no proof): the gap between e_*(s) and the street, 1/8 < s < s0, with the order 4 family, e_3 = street + (s-1/8).
For each point: X_j > 0, a_n^(i) > 0 for n <= 12, sign changes of Phi_i on (0,1), and for the tail the number
   q = (int over z > z_last  of z^-2 k_b Phi  +  negative part) / total  at b = h_i+6  (q > 0 means: all a_n with n >= 3 are positive, Step 9 of Theorem 1)."""
import os as _os, sys as _sys; _sys.path.insert(0,_os.path.dirname(_os.path.abspath(__file__)))   # the modules lie next to this file
import sys, time, json, pathlib, numpy as np
from mpmath import mp, mpf, matrix, sin, pi, diag
from scipy.special import hyp2f1
from rigid import Rigid
mp.dps=50
P=lambda s,x: x**2*(4+x)*(1+x-2*s)-(x+1)*(x-4*s)*(3*x-4*s)*(4+4*s-x)
def estar(s):
    a,b=(4+4*s)/3,mpf(2)
    if P(s,a)>=0: return (8*s+2)/3
    for _ in range(60):
        m=(a+b)/2; a,b=(m,b) if P(s,m)<0 else (a,m)
    return 2+4*s-b
def Cmat(R):
    n=R.n; E=matrix(n,n); D=matrix(n,n)
    for i in range(n):
        for m in range(n): E[i,m]=R.eta[i][m]; D[i,m]=(-1)**m*R.eta[i][m]
    return D*E**-1
u=np.linspace(-14,14,561); z=1/(1+np.exp(-u)); x=1/(1+np.exp(u)); half=np.where(z<=.5)[0]; other=np.where(z>.5)[0]
def series(R,j,t):       # float evaluation, t in (0,1/2]
    y=t*t/(1-t); f=np.array([float(v) for v in R.f[j]]); return y**float(R.h[j]/2)*np.polyval(f[::-1],y)
def point(s,e2,e3,nm=12):
    R=Rigid(s,(e2/2,e3/2),N=26); A=[[R.a(i,k) for k in range(1,nm+1)] for i in range(4)]; C=Cmat(R); S=[sin(pi*(R.h[j]-R.s))**2 for j in range(4)]; CSC=C*diag(S)*C
    ok=min(R.X)>0 and min(min(r) for r in A)>0; ch=[]; q=[]
    # combinations near the double exponent lose digits, so the sums are taken in long double after rounding of exact coefficients
    Fz=[series(R,j,z[half]) for j in range(4)]; Fx=[series(R,j,x[other]) for j in range(4)]
    for i in range(4):
        v=np.empty(len(u)); v[half]=sum(float(CSC[i,k])*Fz[k] for k in range(4)); v[other]=sum(float(C[i,j]*S[j])*Fx[j] for j in range(4))*(z[other]/x[other])**float(R.s)
        sg=np.sign(v); c=np.where(sg[1:]!=sg[:-1])[0]; ch.append(len(c)); b=float(R.h[i])+6; w=np.exp(b*np.log(z)+np.log(hyp2f1(b,b,2*b,z)))/z*x; g=w*v; last=c[-1]+1 if len(c) else 0; q.append(float((g[last:].sum()+g[:last][g[:last]<0].sum())/g.sum()))
    return ok,ch,q,[float(t) for t in R.X],float(min(A[i][k]/A[0][k] for i in range(4) for k in range(1,nm))),[float(A[i][0]) for i in range(4)]
if __name__=='__main__':
    t0=time.time(); out=[]; bad=0
    for sg in np.r_[1e-4,3e-4,1e-3,np.arange(.002,.0244,.002),.0243]:
        s=mpf(1)/8+mpf(float(sg)); st=(8*s+2)/3; lo=estar(s)
        for fr in np.r_[0,.04,np.arange(.1,.96,.1),.95,.98,.995,.999]:
            e2=lo+(st-lo)*mpf(float(fr)); r=point(s,e2,st+mpf(float(sg))); good=r[0] and min(r[2])>0; bad+=not good; out.append((float(s),float(e2))+r)
            if not good: print('not ok',float(s),float(e2),r)
    print('points',len(out),'bad',bad,'; sign changes of Phi_1..4 seen:',[sorted(set(o[3][i] for o in out)) for i in range(4)],'; smallest q:',['%.3f'%min(o[4][i] for o in out) for i in range(4)],'; smallest a_n^(i)/a_n^(1), n>=2: %.4f'%min(o[6] for o in out),'%.0fs'%(time.time()-t0))
    json.dump(out,open(pathlib.Path(__file__).resolve().parent.parent/'data'/'gap_check.json','w'))
