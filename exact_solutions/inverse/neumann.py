"""neumann.py: K = K4 (1 + B R), B = explicit inverse of K4.  Norm of B R on l2_al (and its Hilbert-Schmidt norm) for several p: if it is < 1, the inverse exists by the geometric series, also beyond p = 1.498.  Ordinary numbers, N x N parts."""
import numpy as np, json
from mpmath import mp, mpf, gamma, loggamma, pi, re, exp
from rung import columns
mp.dps=25
def explicit(p,N):
    be,ga=mpf(p)/2+mpf(1)/4,mpf(p)/2-mpf(1)/4; c0=(gamma(be)/gamma(ga))**4
    def reg(u):
        h=mpf(u)/2; L=loggamma; return c0*exp(L(ga+h)-L(be+h)+L(1-be+h)-L(1-ga+h))*re(exp(L(ga-1j*h)+L(ga+1j*h)-L(be-1j*h)-L(be+1j*h)))
    qe=p-.5+2*np.arange(N); qo=p+.5+2*np.arange(N); v=np.array([float(reg(q)*(2/pi)*4*mpf(q)**3) for q in qe]); u=np.array([float((1/reg(q))*(2/pi)*4*mpf(q)**3) for q in qo]); return qe,qo,u[:,None]*v/(4*qo[:,None]**3*(qo[:,None]**4-qe**4))
if __name__=='__main__':
    out={}
    for p in (1.,1.25,1.5,2.,3.,5.,8.):
        r=[]
        for N in (60,120,240):
            qe,qo,B=explicit(p,N); R1=columns(p,p+1+2*np.arange(N),2*N-1)[1]; K=R1[0::2]; K4=4*qo**3/(qo**4-qe[:,None]**4); R=K-K4; X=B@R
            r.append([float(f(X*(qo[:,None]/qo)**al)) for al in (0.,.5,1.) for f in (lambda A:np.linalg.norm(A,2),lambda A:np.linalg.norm(A))]+[float(np.linalg.norm(B*(qo[:,None]/qe)**.5,2))])
        out[str(p)]=r; print('p=%.2f  |BR| spectral / Hilbert-Schmidt, N=60,120,240:  '%p+'   '.join('al=%.1f: %s'%(al,', '.join('%.4f/%.4f'%(q[2*i],q[2*i+1]) for q in r)) for i,al in enumerate((0.,.5,1.)))+'    |B| (al=.5) %.3f'%r[-1][-1],flush=True)
    json.dump(out,open('neumann.json','w'))
