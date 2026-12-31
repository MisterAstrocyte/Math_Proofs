"""entropy.py: the most random solution at one pair (s,e) in the plane, no gap.   Among all solutions of the first equations (fields on a fine grid of allowed sizes) the one with the largest entropy relative to a free field is taken:
minimize sum tr(M ln M - M ln M0 - M + M0), M0 = strengths of the generalized free field spread evenly over the sizes (one field per length 2 and tower).  Unique (strictly convex).  Dual: Newton in y (one number per equation).
Compared: allowed range [min,max] of a few numbers, the most random value, the exact value of the magnet."""
import sys,time,json; sys.path.insert(0,'.'); t0=time.time()
from room import *
from tail import free, freei
import clarabel; from scipy import sparse
def setup(L,s,e,d=2,ref=(.125,1.),step=.1,EM=24.,LM=20,atoms=1.,G0=2.,Tmin=True):
    F=Room(L,d=d,ref=ref,G0=G0,dens=.3); h=d/2; E=[];O=[];w=[];wo=[]
    for l in range(0,LM+1):
        lo=(G0 if l==0 else l+d-2.); g=[lo]; 
        while g[-1]<EM+(l if l>8 else 0)*0: g.append(g[-1]+step*(1+.15*(g[-1]-lo)))
        g=np.array(g); q=np.gradient(g); q[0]*=.5 if False else 1.
        if l%2==0: E+=[(l,x) for x in g]; w+=list(q)
        O+=[(l,max(x,lo+1e-3)) for x in g]; wo+=list(q)
    V,Q,one=F.vectors(s,e,E+[(0,e)],O+[(0,s)]); D=np.array([q[1] for q in E]); l=np.array([q[0] for q in E]); w=np.array(w); wo=np.array(wo); Do=np.array([q[1] for q in O]); lo_=np.array([q[0] for q in O])
    nn=lambda D,l,a:np.maximum((D-2*a-l)/2,0.); ps=np.array([2*freei(s,s,float(nn(a,b,s)),b,h) for b,a in zip(l,D)])*w/2; pe=np.array([2*freei(e,e,float(nn(a,b,e)),b,h) for b,a in zip(l,D)])*w/2; po=np.array([freei(s,e,max((a-s-e-b)/2,0.),b,h) for b,a in zip(lo_,Do)])*wo/2
    Y=np.concatenate([V[:-1],(V[-1]+np.array([Q[-1],0*Q[-1],0*Q[-1]]))[None]]); M0=np.c_[np.append(ps,2.*atoms),np.append(pe,2.*atoms)]; return F,E,O,Y,Q[:-1],one,M0,po
def center(Y,Q,one,M0,po,it=400,tol=1e-11):
    """Newton for Psi(y)=sum tr exp(ln M0 - Y y) + sum po exp(-Q y) - one.y"""
    N=len(one); la,lc=np.log(M0[:,0]),np.log(M0[:,1]); lp=np.log(po); y=np.zeros(N)
    def val(y,full=False):
        a=la-Y[:,0]@y; b=-Y[:,1]@y; c=lc-Y[:,2]@y; m=(a+c)/2; r=np.sqrt((a-c)**2/4+b*b); k1,k2=m+r,m-r; po_=lp-Q@y
        if max(k1.max(),po_.max())>300: return (np.inf,)*6 if full else np.inf
        e1,e2,p=np.exp(k1),np.exp(k2),np.exp(po_); f=e1.sum()+e2.sum()+p.sum()-one@y
        if not full: return f
        th=.5*np.arctan2(2*b,a-c); x,z=np.cos(th),np.sin(th); d11=(x*x)[:,None]*Y[:,0]+(2*x*z)[:,None]*Y[:,1]+(z*z)[:,None]*Y[:,2]; d22=(z*z)[:,None]*Y[:,0]-(2*x*z)[:,None]*Y[:,1]+(x*x)[:,None]*Y[:,2]; d12=(x*z)[:,None]*(Y[:,2]-Y[:,0])+(x*x-z*z)[:,None]*Y[:,1]
        ph=np.where(r>1e-9,(e1-e2)/np.maximum(2*r,1e-300),e1); g=-(e1@d11+e2@d22+p@Q)-one; H=(d11*e1[:,None]).T@d11+(d22*e2[:,None]).T@d22+2*(d12*ph[:,None]).T@d12+(Q*p[:,None]).T@Q
        M=np.c_[x*x*e1+z*z*e2,x*z*(e1-e2),z*z*e1+x*x*e2]; return f,g,H,M,p,np.sqrt(g@g)
    for i in range(it):
        f,g,H,M,p,n=val(y,True)
        if n<tol: break
        w,U=np.linalg.eigh(H); w=np.maximum(w,1e-15*w.max()); dy=-U@((U.T@g)/w); t=1.
        while val(y+t*dy)>f+1e-4*t*(g@dy)+1e-13*abs(f) and t>1e-12: t*=.5
        if t<=1e-12: break
        y=y+t*dy
    return y,M,p,n,i
def rng_(Y,Q,one,c,big=1.):
    """smallest and largest value of the linear function c=(ce (k,3), co) of the strengths over all solutions on the grid"""
    k=len(Y); m=len(Q); N=len(one); nrm=np.maximum(np.abs(Y).max((1,2)),1e-300); nq=np.maximum(np.abs(Q).max(1),1e-300); A=np.concatenate([(Y/nrm[:,None,None]).transpose(0,1,2).reshape(3*k,N)*np.tile([1.,1.,1.],k)[:,None],Q/nq[:,None]]).T       # unknowns a,b',c with M=[[a,b/2],[b/2,c]] -> a*Y0 + b*Y1 + c*Y2, det: 4ac >= b^2
    ce,co=c; q=np.concatenate([(ce/nrm[:,None]).reshape(-1),co/nq]); st=clarabel.DefaultSettings(); st.verbose=False; st.max_iter=200; st.tol_gap_abs=st.tol_gap_rel=1e-9; st.tol_feas=1e-10; R=[]
    G=sparse.block_diag([sparse.csc_matrix(-np.array([[1.,0,1.],[1.,0,-1.],[0,1.,0]]))]*k+[-sparse.eye(m)],format='csc'); K=sparse.vstack([sparse.csc_matrix(A),G],format='csc'); b=np.concatenate([-one,np.zeros(3*k+m)]); cone=[clarabel.ZeroConeT(N)]+[clarabel.SecondOrderConeT(3)]*k+[clarabel.NonnegativeConeT(m)]
    for sg in (1,-1): r=clarabel.DefaultSolver(sparse.csc_matrix((len(q),len(q))),sg*q,K,b,cone,st).solve(); R.append((sg*r.obj_val,str(r.status)))
    return R
