"""more.py: the proof at some other points (e,g) and the enclosure of the limit c = lim n(n+1) gam_n = sum_i P_i (4/pi^2)(2 nu_i+1) cos^2(pi nu_i/2)"""
import os; HERE=os.path.dirname(os.path.abspath(__file__))
import sys, json
sys.path.insert(0,HERE); import prove as pr
from prove import *
def limit_c(r,M=20001):
    """from the finite part (hull) and the sharper tail  gam_n in tail_gam/X_n, |P_n-2| <= tail_P/sqrt(X_n)"""
    q=lambda s: fmpq(*[int(x) for x in s.split('/')]) if '/' in s else fmpq(int(s)); e,g=q(r['e0']),q(r['g0']); hB=lambda nu: four*(2*nu+1)*(pi*nu/2).cos()**2; s=arb(g)*hB(arb(e)-1)
    for j in range(r['N']): s+=(arb(r['P'][j])+pm(arb(r['rad_P'][j])))*(2*(2*j+1)+1+2*(arb(r['gam'][j])+pm(arb(r['rad_gam'][j]))))*Cf(arb(r['gam'][j])+pm(arb(r['rad_gam'][j])))
    lo,hi=r['tail_gam']; lo=lo*(1-1e-12); hi=hi*(1+1e-12)
    for n in range(r['n1']+2,M+1,2): X=arb(n*(n+1)); G=hull(lo,hi)/X; s+=(2+pm(arb(r['tail_P'])/X.sqrt()))*(2*n+1+2*G)*Cf(G)
    return s+hull(0,arb(2.01)*arb(hi)**2*2/(4*arb(M)**2)*1.01)
if __name__=='__main__':
    out=[]
    for e,g,N in ((fmpq(3,2),fmpq(1,2),40),(fmpq(3,2),fmpq(1,4),40),(fmpq(3,2),fmpq(3,4),40),(fmpq(5,4),fmpq(1,2),40),(fmpq(7,4),fmpq(1,2),40),(fmpq(3,2),fmpq(1),50),(fmpq(7,4),fmpq(5,4),40)):
        cen=pr.center(float(e),float(g),N); c=cen[2]; rg=.6*c*c/N+.012*c; rp=.1+.12*c; r=None
        for k in range(4):
            r=pr.prove(e,g,N=N,rho_g=rg,rho_P=rp,M=4001,verbose=False,cen=cen)
            if r is None or (r['ok'] and r['unique']): break
            lo,hi=r['tail_gam']; rg=max(rg,1.3*max(hi-c,c-lo)); rp=max(rp,1.3*r['tail_P'])
        if r is None: print(e,g,'no proof'); continue
        r['e0']=str(e); r['g0']=str(g); L=limit_c(r); r['limit']=[float(L.lower()),float(L.upper())]; out.append(r)
        print('e',e,'g',g,'N',N,'proved',r['ok'],'unique',r['unique'],'%.3f'%r['contraction'],'D',['%.7f+-%.0e'%(2*j+2+r['gam'][j],r['rad_gam'][j]) for j in range(4)],'P',['%.6f+-%.0e'%(r['P'][j],r['rad_P'][j]) for j in range(4)],'tail',['%.4f'%x for x in r['tail_gam']],'%.3f'%r['tail_P'],'limit c in [%.6f, %.6f]'%tuple(r['limit']),flush=True)
    json.dump(out,open(HERE+'/more.json','w'))
