"""line1.py: the inverse at the free fermion on a line, in the basis of the rungs.  Fields D_n = p+1+2n with strength 2 (units a(D)), kappa = -1.
(1) exact response to one new field at D: square system with Nf fields and 2 Nf rungs, kappa fixed;  (2) smallest sup norm with N equations (linear program);  (3) norms of the whole inverse as a matrix, sup norm and weighted l2 norm."""
import numpy as np, json, sys, time
from scipy.optimize import linprog
from rung import rm, columns
def fermion(p,Nf,M): Ds=p+1+2*np.arange(Nf); R,R1=columns(p,Ds,M); return Ds,2*R,2*R1
def inverse(p,Nf):
    """matrix of the square system: unknowns (x_0..,y_0..), rungs 0..2Nf-1"""
    Ds,X,Y=fermion(p,Nf,2*Nf-1); A=np.hstack([X,Y]); return Ds,A,np.linalg.inv(A)
def lpnorm(A,b,free=None):
    """min t: |z_i| <= t, A z + free*k = -b   (z scaled so that the norm is the sup norm)"""
    m,n=A.shape; F=np.zeros((m,0)) if free is None else free[:,None]; k=F.shape[1]
    # variables z = u - v... use z = t*s form: variables (z, k, t), constraints z - t <= 0, -z - t <= 0
    from scipy import sparse
    I=sparse.identity(n,format='csr'); o=sparse.csr_matrix(np.ones((n,1))); Z=sparse.csr_matrix((n,k))
    Aub=sparse.vstack([sparse.hstack([I,Z,-o]),sparse.hstack([-I,Z,-o])]).tocsr(); c=np.zeros(n+k+1); c[-1]=1
    r=linprog(c,A_ub=Aub,b_ub=np.zeros(2*n),A_eq=np.hstack([A,F,np.zeros((m,1))]),b_eq=-b,bounds=[(None,None)]*(n+k)+[(0,None)],method='highs'); return (r.fun if r.status==0 else np.nan),r
if __name__=='__main__':
    t0=time.time(); out={}
    for p in (1.,1.5,2.):
        Nf=500; Ds,A,B=inverse(p,Nf); print('p',p,'cond',np.linalg.cond(A),'%.0fs'%(time.time()-t0),flush=True)
        # (1) single fields
        tab=[]
        for D in list(np.arange(max(p-1,1)+.05,p+12,.25))+[p+20.,p+20.5,p+21,p+40.,p+40.5,p+80.,p+80.3,p+160.,p+160.5,p+320.]:
            r=2*rm(p,D,2*Nf-1)[0]; z=-B@r; x,y=z[:Nf],z[Nf:]; n=np.arange(Nf); k=int(np.argmax(abs(x))); j=int(np.argmax(abs(y))); tab.append([float(D),float(abs(x).max()),k,float(abs(y).max()),j,float(y[0]),float(y[40]),float(y[80])])
        T=np.array(tab); i=int(np.argmax(np.maximum(T[:,1],T[:,3]))); print('  largest answer to one field: x %.4f at D=%.3f, y %.4f at D=%.3f'%(T[:,1].max(),T[np.argmax(T[:,1]),0],T[:,3].max(),T[np.argmax(T[:,3]),0]))
        for q in tab[::4]+tab[-10:]: print('   D %.2f  sup|x| %.4f (n=%d)  sup|y| %.4f (n=%d)  y_0 %.2e y_40 %.2e y_80 %.2e'%tuple(q))
        out[str(p)]=tab
    json.dump(out,open('line1.json','w'))
