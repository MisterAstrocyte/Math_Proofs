"""corners.py plane|space L n out.json    random corner solutions: at one allowed pair (s,e) maximize a random smooth direction c(size, spin) of the strengths; list the fields; statistics of neighbours at equal spin"""
import sys,time,json; sys.path.insert(0,'.'); t0=time.time()
from room import *
import clarabel; from scipy import sparse
def corner(P,ce,co,big=1.):
    Pa,Pb,Pc,Ln,o=P; k,m,N=len(Pa),len(Ln),len(o); A=np.empty((3*k,N)); A[0::3]=Pa+Pc; A[1::3]=Pa-Pc; A[2::3]=2*Pb; c=np.empty(3*k); c[0::3]=ce[:,0]+ce[:,2]; c[1::3]=ce[:,0]-ce[:,2]; c[2::3]=2*ce[:,1]
    st=clarabel.DefaultSettings(); st.verbose=False; st.tol_gap_abs=st.tol_gap_rel=1e-10; st.tol_feas=1e-10; st.max_iter=200
    r=clarabel.DefaultSolver(sparse.csc_matrix((N,N)),-o,sparse.csc_matrix(-np.vstack([Ln,A])),-np.concatenate([co,c]),[clarabel.NonnegativeConeT(m)]+[clarabel.SecondOrderConeT(3)]*k,st).solve(); z=np.array(r.z); ze=z[m:].reshape(-1,3); y=np.array(r.x); res=o+z[:m]@Ln+(ze[:,0]+ze[:,1])@Pa+(ze[:,0]-ze[:,1])@Pc+2*ze[:,2]@Pb
    return z[:m],np.c_[ze[:,0]+ze[:,1],ze[:,2],ze[:,0]-ze[:,1]],float(np.linalg.norm(res)),str(r.status)
def merge(D,w,cut):
    """neighbouring grid points -> one field (centre of the weight)"""
    i=np.argsort(D); D,w=D[i],w[i]; j=np.flatnonzero(w>cut); out=[]
    if not len(j): return out
    g=[[j[0]]]
    for x in j[1:]:
        if x==g[-1][-1]+1: g[-1].append(x)
        else: g.append([x])
    return [(float((D[q]*w[q]).sum()/w[q].sum()),float(w[q].sum())) for q in map(np.array,g)]
if __name__=='__main__':
    mode,L,n,out=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),sys.argv[4]; LIM=float(sys.argv[5]) if len(sys.argv)>5 else 400.
    F=Room(L,d=2,ref=(.125,1.),G0=2.,dens=2.5) if mode=='plane' else Room(L,dens=2.5); p=(.125,1.) if mode=='plane' else (.5181489,1.412625); P=F.table(*p); rng=np.random.default_rng(3); print(mode,L,F.N,len(F.ev),len(F.od),'%.0f s'%(time.time()-t0),flush=True); R=[]
    le,De=np.array([q[0] for q in F.ev]+[0]),np.array([q[1] for q in F.ev]+[p[1]]); lo,Do=np.array([q[0] for q in F.od]),np.array([q[1] for q in F.od])
    def smooth(l,D):
        o=np.zeros(len(D))
        for a in np.unique(l):
            i=l==a; f=rng.normal(0,1.5,6); ph=rng.uniform(0,2*np.pi,6); g=rng.normal(0,1,6)/np.sqrt(3); o[i]=np.sum(g[:,None]*np.cos(f[:,None]*D[i]+ph[:,None]),0)
        return o
    for q in range(n):
        ce=np.c_[smooth(le,De),smooth(le,De)*.5,smooth(le,De)]; co=smooth(lo,Do); zo,ze,res,st=corner(P,ce,co); S=zo.sum()+ze[:,0].sum()+ze[:,2].sum(); sol=[]
        for l in range(0,13):
            if l%2==0: i=np.flatnonzero(le==l); sol+=[('even',l,a,b) for a,b in merge(De[i],(ze[i,0]+ze[i,2]),1e-7*S)]
            i=np.flatnonzero(lo==l); sol+=[('odd',l,a,b) for a,b in merge(Do[i],zo[i],1e-7*S)]
        R.append(dict(res=res,status=st,S=float(S),fields=sol)); 
        if q%10==0: print(q,st,'rest %.1e strength %.2f fields %d  %.0f s'%(res,S,len(sol),time.time()-t0),flush=True); json.dump(dict(mode=mode,L=L,p=p,sol=R),open(out,'w'))
        if time.time()-t0>LIM: break
    json.dump(dict(mode=mode,L=L,p=p,sol=R),open(out,'w')); print('done',len(R),'%.0f s'%(time.time()-t0))
