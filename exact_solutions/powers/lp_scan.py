
import os, sys, time
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from lpgrid import *
def lp(s,N,nmax=5,lmax=14,amax=None,box=200,gap=None,objective='P2s',cache={}):
    """minimise the strength of the scalar 2s with no scalar below 2s; returns (P2s / GFF value 2, solution, dual)"""
    S,M,orb=setup(s,N,amax)
    key=(s,N,nmax,lmax,amax)
    if key not in cache: cache[key]=rows(S,N,M,orb,nmax,lmax)
    rw,fam=cache[key]
    Aeq=[];beq=[];Aub=[];bub=[];lab_eq=[];lab_ub=[];obj=None
    for (at,l,v,g) in rw:
        A=Fr(S-at,N)
        if l==0 and 2*A<2*s: Aeq.append(v);beq.append(-g);lab_eq.append((at,l))
        elif l==0 and 2*A==2*s: obj=(np.array(v),g); Aub.append([-x for x in v]);bub.append(g);lab_ub.append((at,l))
        else: Aub.append([-x for x in v]);bub.append(g);lab_ub.append((at,l))
    r=linprog(obj[0],A_ub=np.array(Aub),b_ub=np.array(bub),A_eq=np.array(Aeq) if Aeq else None,b_eq=np.array(beq) if Aeq else None,bounds=[(-box,box)]*len(orb),method='highs')
    if r.status!=0: return r.status,None,None,None
    val=(r.fun+obj[1])/obj[1]
    sol=[(orb[i],round(float(r.x[i]),6)) for i in range(len(orb)) if abs(r.x[i])>1e-9]
    dual=[(lab_ub[i],float(r.ineqlin.marginals[i])) for i in range(len(lab_ub)) if abs(r.ineqlin.marginals[i])>1e-9]
    return r.status,val,sol,dual

if __name__=='__main__':
    # smallest strength of the scalar 2s (divided by the free value 2) if there is no scalar below 2s; grid of exponents with step 1/N; twists up to 2s+10, spins <= 14
    import lpgrid
    for d,list_ in ((3,((Fr(5,4),8),(Fr(5,4),16),(Fr(3,2),8),(Fr(7,4),8),(Fr(15,8),8),(Fr(19,10),10),(Fr(2),4),(Fr(5,2),2),(Fr(3),2))),(4,((Fr(5,2),4),(Fr(11,4),4),(Fr(3),2)))):
        lpgrid.H3=fmpq(d,2)+fmpq(1,10**24)
        for s,N in list_:
            st,val,sol,dual=lp(s,N,5,14,amax=s-Fr(d-2,2),cache={})
            print('d=%d s=%s step 1/%d : %s'%(d,s,N,'%.6f'%val if val is not None else 'solver status %s'%st),flush=True)
