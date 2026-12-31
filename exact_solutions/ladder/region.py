"""region.py: the proof of prove.py on boxes: for every (e,g) in a rectangle there is an exact solution with the fields 0, e, D_0, D_1, ...  (p = 1)"""
import os; HERE=os.path.dirname(os.path.abspath(__file__))
import sys, time, json, numpy as np
sys.path.insert(0,HERE); import prove as pr
from prove import arb, fmpq, hull
pr.num.EXTRA=150
def slopes(e,g,cen,N):
    """d c/d e, d c/d g in ordinary numbers"""
    gam,P,c,J=cen; ns=2*np.arange(N)+1; h=1e-5; nue=e-1; hB=lambda nu: 4/np.pi**2*(2*nu+1)*np.cos(np.pi*nu/2)**2
    f=lambda e: np.r_[pr.num.Btab(e-1,ns)[:,0],pr.num.rtab(e-1,2*N-1)[ns][:,0]]; xe=-np.linalg.solve(J,g*(f(e+h)-f(e-h))/(2*h)); xg=-np.linalg.solve(J,f(e)); d=(hB(ns+gam+h)-hB(ns+gam-h))/(2*h)*P; b=hB(ns+gam)
    return (g*(hB(nue+h)-hB(nue-h))/(2*h)+d@xe[:N]+b@xe[N:], hB(nue)+d@xg[:N]+b@xg[N:])
def box(e0,e1,g0,g1,N=16,verbose=False):
    e=hull(e0,e1); g=hull(g0,g1); em=float((e0+e1)/2); gm=float((g0+g1)/2); he=float(e1-e0)/2; hg=float(g1-g0)/2
    try: cen=pr.center(em,gm,N); cen=cen+slopes(em,gm,cen,N)
    except Exception as x: return None
    c=cen[2]; rho_g=.04*c*c+.03*c+1.3*(abs(cen[4])*he+abs(cen[5])*hg); rho_P=.25+.6*c
    for k in range(4):
        r=pr.prove(e,g,N=N,rho_g=rho_g,rho_P=rho_P,M=801,verbose=verbose,Ke=800,K1=400,Kf=200,cen=cen[:4])
        if r is None: return None
        if r['ok'] and r['unique']: return r
        lo,hi=r['tail_gam']; need=max(hi-c,c-lo); rho_g=max(rho_g,1.25*need); rho_P=max(rho_P,1.2*r['tail_P'])
        if rho_g>.95*c: return None
    return None
if __name__=='__main__':
    for (e,g) in ((1.5,.5),(1.5,1.),(1.25,1.),(1.75,1.),(1.5,.1)):
        for h in (.005,.01,.02,.04):
            t=time.time(); q=lambda x: fmpq(round(x*1000),1000); r=box(q(e-h),q(e+h),q(g-h),q(g+h)); print(e,g,'half width',h,None if r is None else (r['ok'],r['unique'],'%.3f'%r['contraction'],'rad gam_0 %.1e P_0 %.1e'%(r['rad_gam'][0],r['rad_P'][0]),'tail c',np.round(r['tail_gam'],3)),'%.2fs'%(time.time()-t),flush=True)
