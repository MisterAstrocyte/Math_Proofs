"""room.py: the twin of flat.py for three dimensions (and, as a test, for two).   Which sizes (s,e) of sigma and epsilon pass the first equations of the whole system <ssss>, <eeee>, <ssee>, <sese>?
Blocks: recursion (4) of the paper "islands of several scalars" (two different outer sizes, every integer dimension), 31 digits (pairs of doubles, room.c); solver with 16 digits.  Ordinary numbers, not proved.

    from room import *
    F=Room(9)                          # d=3; sigma the only odd and epsilon the only even scalar below 3; everything else as far as unitarity allows
    F=Room(9,G2=5.5)                   # T couples like s:e, every other field with spin 2 has size >= 5.5
    F=Room(9,G2=5.5,gaps={('even',4):5.0226})     # and spin 4 from 5.0226 on.   gaps: (sector, spin) -> smallest size
    d=F.ask(.5181489,1.412625)         # distance of the identity from the cone of the allowed fields; < 1e-9 = allowed
    d,(ds,de)=F.slope(s,e)             # distance and its gradient (envelope theorem), only for d > 0
    F.fields()                         # sizes, spins, strengths of the last nearest combination of allowed fields
    P=F.table(s,e); distance(*P)       # same rows as flat.py: Pa,Pb,Pc,Ln,o, and the slow solver of flat.py (Clarabel) for checks
"""
import os
for k_ in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'): os.environ.setdefault(k_,'1')
import ctypes, numpy as np, time, sys
from fractions import Fraction as Fr
from scipy.linalg import lapack
H=os.path.dirname(os.path.abspath(__file__))+'/'; R_=ctypes.CDLL(H+'roomlib.so'); vp=lambda a:a.ctypes.data_as(ctypes.c_void_p); cd=ctypes.c_double; cz=ctypes.c_size_t
def dd(x):
    h=float(x); return h,float(x-Fr(h))
def ddarr(X):
    X=np.asarray(X,object); h=np.array([float(x) for x in X.ravel()]); l=np.array([float(x-Fr(y)) for x,y in zip(X.ravel(),h)]); return h.reshape(X.shape),l.reshape(X.shape)
def precond(R):
    N=R.shape[1]//16; U=np.zeros((N,16*N),np.uint8); R=np.ascontiguousarray(R); bad=R_.precond(len(R),N,vp(R),vp(U)); assert bad==0,bad; return U
def distance(Pa,Pb,Pc,Ln,o,tol=1e-11,say=False,big=1.):
    """the solver of flat.py (Clarabel, interior points): min |e-o|^2 with [[Pa e,Pb e],[Pb e,Pc e]] >= 0 and Ln e >= 0.  Returns |e|, e, smallest value on a field, steps, status"""
    import clarabel; from scipy import sparse
    ne,no,n=len(Pa),len(Ln),len(o); A=np.empty((3*ne,n)); A[0::3]=Pa+Pc; A[1::3]=Pa-Pc; A[2::3]=2*Pb
    st=clarabel.DefaultSettings(); st.verbose=say; st.tol_gap_abs=st.tol_gap_rel=tol; st.tol_feas=tol; st.max_iter=200
    s=clarabel.DefaultSolver(sparse.csc_matrix(np.eye(n)),-o*big,sparse.csc_matrix(-np.vstack([Ln,A])),np.zeros(no+3*ne),[clarabel.NonnegativeConeT(no)]+[clarabel.SecondOrderConeT(3)]*ne,st).solve(); e=np.array(s.x)/big
    wa,wb,wc,wo=Pa@e,Pb@e,Pc@e,Ln@e; mn=min(wo.min(),np.min((wa+wc)/2-np.sqrt((wa-wc)**2/4+wb*wb))); return np.sqrt(e@e),e,mn,s.iterations,str(s.status)
class Blocks:
    """sums over the layers and their link to the derivatives, dimension d (integer), order L"""
    def __init__(s,d,L,J=1700):
        s.d,s.L,s.J=d,L,J; nu2=s.nu2=d-2; q1=L//2+1
        b=[Fr(1)]                                       # t coth t = sum b_k t^(2k)
        co=[Fr(1)]; si=[Fr(1)]
        for k in range(1,q1+1): co.append(co[-1]/((2*k-1)*(2*k))); si.append(si[-1]/((2*k)*(2*k+1)))
        for k in range(1,q1+1): b.append(co[k]-sum(b[i]*si[k-i] for i in range(k)))
        g=np.empty((J,q1),object)
        for j in range(J):
            x=[Fr(1)]
            for q in range(q1-1): x.append((j*(j+nu2)*x[q]-nu2*sum(b[k]*2*(q+1-k)*x[q+1-k] for k in range(1,q+1)))/((2*q+2)*(2*q+1+nu2)))
            g[j]=x
        s.gh,s.gl=ddarr(g)
        w=np.empty(2*J+2*L+4,object); w[:]=Fr(0)
        for j in range(J+1):
            w[2*j]=Fr(1) if j==0 else Fr(j+nu2,2*j+nu2)
            w[2*j+1]=Fr(0) if j==0 else Fr(j,2*j+nu2)
        for p in range(1,L+1): w[2*J+2*p]=Fr(1,p+1)
        s.wh,s.wl=ddarr(w)
        # t = (ln(1+X)+ln(1+Y))/2, del = (ln(1+X)-ln(1+Y))/2 : table of t^p del^(2q) (the 1/p! sits in the sums)
        n=L+1; ln=[Fr(0)]+[Fr((-1)**(k+1),k) for k in range(1,n)]; T=np.full((n,n),Fr(0),object); D=np.full((n,n),Fr(0),object)
        for k in range(1,n): T[k,0]=T[0,k]=ln[k]/2; D[k,0]=ln[k]/2; D[0,k]=-ln[k]/2
        def mu(A,B):
            C=np.full((n,n),Fr(0),object)
            for i in range(n):
                for j in range(n-i):
                    if A[i,j]!=0: C[i:,j:]=C[i:,j:]+A[i,j]*B[:n-i,:n-j]
            for i in range(n):
                for j in range(n):
                    if i+j>L: C[i,j]=Fr(0)
            return C
        one=np.full((n,n),Fr(0),object); one[0,0]=Fr(1); D2=mu(D,D); tp=[one]; dq=[one]
        for p in range(L): tp.append(mu(tp[-1],T))
        for q in range(L//2): dq.append(mu(dq[-1],D2))
        s.pq=[(p,q) for p in range(L+1) for q in range(L//2+1) if p+2*q<=L]; s.M=len(s.pq); assert s.M==R_.npq(L)
        K=np.array([mu(tp[p],dq[q]) for p,q in s.pq],object); h,l=ddarr(K); s.K0=np.zeros(h.size*16,np.uint8); R_.dd2q(h.size,vp(h),vp(l),vp(s.K0)); s.layers=0
    def sums(s,D,l,A=None,B=None):
        """A, B: outer differences (doubles or pairs), one per field"""
        D=np.asarray(D,float); l=np.asarray(l,np.int32); z=np.zeros(len(D)); A=z if A is None else np.broadcast_to(np.asarray(A,float),D.shape); B=z if B is None else np.broadcast_to(np.asarray(B,float),D.shape); o=np.argsort(l,kind='stable')
        D_,l_,A_,B_=(np.ascontiguousarray(x[o]) for x in (D,l,A,B)); h=np.empty((len(D),s.M)); lo=np.empty((len(D),s.M)); m=R_.moments(len(D),vp(D_),vp(l_),vp(A_),vp(z),vp(B_),vp(z),s.nu2,s.L,s.J,vp(s.gh),vp(s.gl),vp(s.wh),vp(s.wl),vp(h),vp(lo)); assert m>0,'too many layers'; s.layers=max(m,s.layers)
        H_=np.empty_like(h); L_=np.empty_like(lo); H_[o]=h; L_[o]=lo; return H_,L_
    def link(s,p,par,sgn=0,U=None):
        n0=R_.count(s.L,par); N=n0 if U is None else U.shape[0]; o=np.zeros((s.M,16*N),np.uint8); R_.link_(s.L,par,sgn,vp(s.K0),cd(p[0]),cd(p[1]),N,None if U is None else vp(U),vp(o)); return o
    def rows(s,S,A,quad=False):
        N=A.shape[1]//16; h,l=np.ascontiguousarray(S[0]),np.ascontiguousarray(S[1]); o=np.empty((len(h),N)); oq=np.zeros((len(h),16*N),np.uint8) if quad else None; R_.apply_(len(h),s.M,N,vp(h),vp(l),vp(A),vp(o),None if oq is None else vp(oq)); return oq if quad else o
def two(a,b,f=1.):
    """a+b exactly as a pair, times a power of two"""
    h=a+b; t=h-a; return h*f,((a-(h-t))+(b-t))*f
_cache={}
class Room:
    def __init__(s,L,d=3,G0=3.,G0odd=None,G2=None,gaps=None,SM=None,ref=(.5181489,1.412625),dens=1.,fast=None,big=None):
        """fast=(b1,b2,n): the odd blocks are interpolated in b = e-s from n Chebyshev nodes on [b1,b2] (needs a few seconds at the start, then a table costs about 20 ms)"""
        s.L,s.d,s.G0,s.G2=L,d,G0,G2; s.G0o=G0 if G0odd is None else G0odd; s.gaps=dict(gaps or {}); SM=SM or 2*L+6; key=(d,L)
        if key not in _cache: _cache[key]=Blocks(d,L)
        s.B=_cache[key]; t=[0.]; x=.02
        while x<60: t.append(x); x+=(.03+.09*x)/dens
        t+=[80.,120.,200.,400.]; tt=[.002,.005,.01]+t[1:]; big=big or [int(v) for v in (SM*1.25,SM*1.6,SM*2.1,SM*3,SM*5,SM*12)]
        s.ev=[]; s.od=[]
        for l in list(range(0,SM+1))+[2*(b//2) for b in big]:
            if l%2==0:
                lo=G0 if l==0 else float(l+d-2); g=s.gaps.get(('even',l),lo)
                if l==2 and G2 is not None: g=max(g,G2)
                s.ev+=[(l,g)]+[(l,lo+v) for v in t if lo+v>g+1e-3]
            lo=s.G0o if l==0 else float(l+d-2); g=s.gaps.get(('odd',l),None)
            s.od+=[(l,lo+v) for v in (t if l==0 else tt) if g is None or lo+v>g+1e-3]+([] if g is None else [(l,g)])
        for b in big: s.od+=[(2*(b//2)+1,2*(b//2)+1.+d-2+v) for v in tt]
        s.ev.sort(); s.od.sort(); s.Se=s.B.sums([D for _,D in s.ev],[l for l,_ in s.ev]); s.U=None; s.ref=ref; s.fast=None; s.warm=None; s.tests=0; s.bo=None
        s.table(*ref)
        if fast: s.prepare(*fast)
    def prepare(s,b1,b2,n):
        x=np.cos(np.pi*(np.arange(n)+.5)/n); s.nodes=(b1+b2)/2+(b2-b1)/2*x; s.fast=(b1,b2,n); s.Fo=s._nodes(s.od)
    def _nodes(s,O):
        D=np.array([q[1] for q in O]); l=np.array([q[0] for q in O]); n=len(s.nodes); f=len(D); D_=np.tile(D,n); l_=np.tile(l,n); b=np.repeat(s.nodes,f)
        return [np.array(x).reshape(n,f,s.B.M) for S in (s.B.sums(D_,l_,b,b),s.B.sums(D_,l_,-b,b)) for x in S]
    def oddsums(s,b,O=None):
        """sums of the odd fields for G^(b,b) and G^(-b,b)"""
        if O is None and s.bo is not None and s.bo[0]==b and s.bo[1]==len(s.od): return s.bo[2]
        if s.fast and O is None:
            assert s.fast[0]-1e-9<=b<=s.fast[1]+1e-9,('b outside of the prepared range',b); X=[]; f=s.Fo[0].shape[1]; z=np.zeros(len(s.nodes))
            for h,l in ((s.Fo[0],s.Fo[1]),(s.Fo[2],s.Fo[3])):
                oh=np.empty((f,s.B.M)); ol=np.empty((f,s.B.M)); R_.mix_(cz(f*s.B.M),len(s.nodes),vp(s.nodes),vp(z),cd(b),cd(0.),vp(h),vp(l),vp(oh),vp(ol)); X.append((oh,ol))
        else:
            O=s.od if O is None else O; D=[q[1] for q in O]; l=[q[0] for q in O]; X=[s.B.sums(D,l,b,b),s.B.sums(D,l,-b,b)]
            if O is not s.od: return X
        s.bo=(b,len(s.od),X); return X
    def raw(s,sg,ep,ie=None,io=None,U=None):
        """rows (a,b,c) of the even fields and (d,e) of the odd ones at (sg,ep); ie, io: only these fields; the last even rows are epsilon, identity, T; the last odd row is sigma"""
        L,B=s.L,s.B; b=ep-sg; U=U or s.U; ps,pe,pm=(sg,0.),(ep,0.),two(sg,ep,.5); Se=s.Se if ie is None else (s.Se[0][ie],s.Se[1][ie])
        x=B.sums([ep,float(s.d)],[0,2]); one=np.zeros((1,B.M)); one[0,0]=1; S=[np.vstack([Se[0],x[0][:1],one,x[0][1:]]),np.vstack([Se[1],x[1][:1],0*one,x[1][1:]])]
        if io is None: X=s.oddsums(b)
        else: X=s.oddsums(b,[s.od[i] for i in io]) if len(io) else [(np.zeros((0,B.M)),)*2]*2
        y=s.oddsums(b,[(0,sg)]); X=[(np.vstack([X[k][0],y[k][0]]),np.vstack([X[k][1],y[k][1]])) for k in (0,1)]
        if U is None: return S,X,ps,pe,pm
        ln=lambda p,par,sgn,u:B.link(p,par,sgn,u); a=B.rows(S,ln(ps,1,0,U[0])); bb=B.rows(S,ln(pe,1,0,U[1])); c=B.rows(S,ln(pm,0,0,U[2])); d=B.rows(X[0],ln(ps,0,1,U[2]))*2.**(ep-sg); e=B.rows(X[1],ln(pm,1,0,U[3]))
        l=np.array([q[0] for q in (s.od if io is None else [s.od[i] for i in io])]+[0]); return a,bb,c,d,e*((-1.)**l)[:,None]
    def table(s,sg,ep,ie=None,io=None):
        """all rows at one pair of sizes, in comparable coordinates (as in flat.py)"""
        if s.U is None:
            S,X,ps,pe,pm=s.raw(sg,ep); B=s.B; q=lambda S,p,par,sgn:B.rows(S,B.link(p,par,sgn),True); cut=lambda S,k:(S[0][:-k],S[1][:-k])
            s.U=[precond(q(cut(S,3),ps,1,0)),precond(q(cut(S,3),pe,1,0)),precond(np.vstack([q(cut(S,3),pm,0,0),q(cut(X[0],1),ps,0,1)])),precond(q(cut(X[1],1),pm,1,0))]
        a,b,c,d,e=s.raw(sg,ep,ie,io); n1,n2,n3=a.shape[1],c.shape[1],e.shape[1]; N=2*n1+n2+n3; s.N=N; k=len(a)
        Pa=np.zeros((k,N)); Pb=np.zeros((k,N)); Pc=np.zeros((k,N)); Pa[:,:n1]=a; Pc[:,n1:2*n1]=b; Pb[:,2*n1:2*n1+n2]=c/2; Q=np.zeros((len(d),N)); Q[:,2*n1:2*n1+n2]=-d; Q[:,2*n1+n2:]=e
        one=np.concatenate([a[-2],b[-2],c[-2],np.zeros(n3)]); T=np.concatenate([sg*sg*a[-1],ep*ep*b[-1],sg*ep*c[-1],np.zeros(n3)]); Pa[-3]+=2.**(ep-sg)*Q[-1]       # epsilon together with sigma: the same coupling; factors 2^-size are left out in the rows
        Pa,Pb,Pc=Pa[:-2],Pb[:-2],Pc[:-2]; u=1/np.linalg.norm(Pa,axis=1); x=1/np.linalg.norm(Pc,axis=1); s.scale=(u,x,1/np.linalg.norm(Q[:-1],axis=1),1/np.linalg.norm(T),np.linalg.norm(one)); Pa=Pa*u[:,None]; Pc=Pc*x[:,None]; Pb=Pb*np.sqrt(u*x)[:,None]
        Ln=[Q[:-1]*s.scale[2][:,None]]
        if s.G2 is not None: Ln.append(T[None,:]*s.scale[3])
        return Pa,Pb,Pc,np.vstack(Ln),one/s.scale[4]

    # ---- the distance with few fields: Clarabel on a coarse list plus the neighbours of the fields that carried weight before; fields where the functional is negative are added ----
    def groups(s):
        g=lambda O:np.flatnonzero(np.r_[True,np.diff([q[0] for q in O])!=0]); s.ge,s.go=g(s.ev),g(s.od); s.warm=None
        def coarse(n,g,k,extra):
            m=np.zeros(n+extra,bool); b=np.append(g,n)
            for q in range(len(g)): m[b[q]:b[q+1]:k]=True; m[b[q+1]-1]=True
            m[n:]=True; return m
        s.ce=coarse(len(s.ev),s.ge,5,1); s.co=coarse(len(s.od),s.go,5,1 if s.G2 is not None else 0)
    def near(s,P,goal=0.,rounds=5,tol=1e-3):
        """distance |e| of the identity from the cone of the allowed fields, e = functional.  s.e; s.wo (weights of the linear rows), s.we (2x2 matrices a,b,c of the even fields) in the normalization of the rows"""
        import clarabel; from scipy import sparse
        Pa,Pb,Pc,Ln,o=P; N=len(o)
        if getattr(s,'ce',None) is None or len(s.ce)!=len(Pa): s.groups()
        me,mo=s.ce.copy(),s.co.copy()
        if s.warm is not None: me|=s.warm[0]; mo|=s.warm[1]
        def near_(m,j,v):                                           # index j and both neighbours
            m[j]=True; m[np.maximum(j-1,0)]=True; m[np.minimum(j+1,len(m)-1)]=True
        for r in range(rounds):
            ie,io=np.flatnonzero(me),np.flatnonzero(mo); k=len(ie); A=np.empty((3*k,N)); A[0::3]=Pa[ie]+Pc[ie]; A[1::3]=Pa[ie]-Pc[ie]; A[2::3]=2*Pb[ie]; big=1e3
            st=clarabel.DefaultSettings(); st.verbose=False; st.tol_gap_abs=st.tol_gap_rel=1e-11; st.tol_feas=1e-11; st.max_iter=100
            so=clarabel.DefaultSolver(sparse.csc_matrix(np.eye(N)),-o*big,sparse.csc_matrix(-np.vstack([Ln[io],A])),np.zeros(len(io)+3*k),[clarabel.NonnegativeConeT(len(io))]+[clarabel.SecondOrderConeT(3)]*k,st).solve(); e=np.array(so.x)/big; z=np.array(so.z)/big; d=np.sqrt(e@e)
            if d<goal: break
            wa,wb,wc=Pa@e,Pb@e,Pc@e; h=(wa+wc)/2-np.sqrt((wa-wc)**2/4+wb*wb); wo=Ln@e; zo=z[:len(io)]; ze=z[len(io):].reshape(-1,3); t=tol*d*d/max(1.,zo.sum()+2*ze[:,0].sum())+1e-14; g=min(h.min(),wo.min())
            if g>-t: break
            near_(me,np.flatnonzero((h<-t)&(np.r_[np.inf,h[:-1]]>=h)&(np.r_[h[1:],np.inf]>=h)),h); near_(mo,np.flatnonzero((wo<-t)&(np.r_[np.inf,wo[:-1]]>=wo)&(np.r_[wo[1:],np.inf]>=wo)),wo)
        zo=z[:len(io)]; ze=z[len(io):].reshape(-1,3); s.wo=np.zeros(len(Ln)); s.wo[io]=zo; s.we=np.zeros((len(Pa),3)); s.we[ie]=np.c_[ze[:,0]+ze[:,1],ze[:,2],ze[:,0]-ze[:,1]]
        a=np.zeros(len(Pa),bool); b=np.zeros(len(Ln),bool); S_=zo.sum()+2*ze[:,0].sum(); near_(a,np.flatnonzero(2*s.we[:,[0,2]].sum(1)>1e-6*S_),None); near_(b,np.flatnonzero(s.wo>1e-6*S_),None); s.warm=(a,b) if d>1e-7 else s.warm; s.e=e; s.info=(r+1,len(ie),len(io),str(so.status)); s.tests+=1; return float(d)
    # ---- questions ----
    def ask(s,sg,ep,rounds=1,goal=0.,**k):
        """distance at one pair of sizes; < 1e-9 or so = the first equations have a solution.  rounds > 1: fields between the grid points are added where the functional is smallest; stops when the distance is < goal"""
        t0=time.time(); o=None; s.pt=(sg,ep)
        for r in range(rounds):
            s.P=P=s.table(sg,ep); d=s.near(P,goal=goal,**k)
            if d<goal or r==rounds-1 or not s.refine(P,s.e): break
            if o is not None and d>.9*o: break
            o=d
        s.last=(d,r+1,time.time()-t0); return d
    def refine(s,P,e,sep=2e-4,rel=.02):
        """new fields between the grid points, where the functional e has a small local minimum in the size (parabola through three neighbours), as in flat.py"""
        wa,wb,wc,wo=P[0]@e,P[1]@e,P[2]@e,P[3]@e; lam=(wa+wc)/2-np.sqrt((wa-wc)**2/4+wb*wb); new=([],[])
        for k,(L_,v) in enumerate(((s.ev,lam),(s.od,wo))):
            l=np.array([q[0] for q in L_]); D=np.array([q[1] for q in L_]); v=v[:len(L_)]; q=np.arange(1,len(D)-1); m=(l[q-1]==l[q])&(l[q+1]==l[q])&(v[q]<=v[q-1])&(v[q]<=v[q+1])&(D[q+1]-D[q-1]<8)&(v[q]<rel*np.maximum(v[q-1],v[q+1])+1e-300)
            for i in q[m]:
                h1,h2=D[i]-D[i-1],D[i+1]-D[i]; s1,s2=(v[i]-v[i-1])/h1,(v[i+1]-v[i])/h2; c=(s2-s1)/(h1+h2)
                if c<=0: continue
                x=(D[i-1]+D[i])/2-s1/(2*c); x=min(max(x,D[i]-.5*h1),D[i]+.5*h2)
                if min(abs(D[i-1]-x),abs(D[i]-x),abs(D[i+1]-x))>sep: new[k].append((int(l[i]),float(x)))
        s.insert(*new); return len(new[0])+len(new[1])
    def insert(s,E,O):
        """add even and odd fields to the lists (the lists stay sorted)"""
        def order(old,new): L_=old+new; return sorted(range(len(L_)),key=lambda i:L_[i]),L_
        if E: x=s.B.sums([q[1] for q in E],[q[0] for q in E]); i,L_=order(s.ev,E); s.ev=[L_[j] for j in i]; s.Se=(np.vstack([s.Se[0],x[0]])[i],np.vstack([s.Se[1],x[1]])[i])
        if O:
            i,L_=order(s.od,O)
            if s.fast: y=s._nodes(O); s.Fo=[np.ascontiguousarray(np.concatenate([a,b],1)[:,i]) for a,b in zip(s.Fo,y)]          # C order: the C program reads the memory directly
            s.od=[L_[j] for j in i]; s.bo=None
        s.groups()
    def slope(s,sg,ep,h=1e-6,**k):
        """distance and its gradient (envelope theorem: only the rows move, weights and functional stay): d grad d = e . (moved sum - e)/h"""
        d=s.ask(sg,ep,**k); w=(s.we,s.wo); e=s.e; ie=np.flatnonzero(w[0][:,0]+w[0][:,2]>0); g=[]
        def sm(P): return P[4]+w[0][:,0]@P[0]+2*w[0][:,1]@P[1]+w[0][:,2]@P[2]+w[1]@P[3]
        b0=e@sm(s.P)
        for ds,de in ((h,0.),(0.,h)): g.append((e@sm(s.table(sg+ds,ep+de))-b0)/h/d)
        s.bo=None; return d,np.array(g)
    def norm(s,l):
        """standard normalization z^((D-l)/2) zb^((D+l)/2) for z << zb << 1, in units of r^D C_l"""
        x=1.; nu=(s.d-2)/2
        for i in range(l): x*=(2*nu+i)/(nu+i) if s.d>2 or i else 1.
        return x*(2. if s.d==2 and l else 1.)
    def vectors(s,sg,ep,E,O):
        """contributions of fields with strength 1 in the standard normalization: even fields (l,D) -> three rows (ss, se, ee), odd fields (l,D) -> one row; and the identity.  Sum of everything = 0 for a solution"""
        B,U=s.B,s.U; b=ep-sg; ps,pe,pm=(sg,0.),(ep,0.),two(sg,ep,.5); N=s.N; o=B.M; one=np.zeros((1,o)); one[0,0]=1; x=B.sums([q[1] for q in E],[q[0] for q in E]) if len(E) else (np.zeros((0,o)),)*2; S=(np.vstack([x[0],one]),np.vstack([x[1],0*one])); r=lambda S,p,par,sgn,u:B.rows(S,B.link(p,par,sgn,u))
        a,bb,c=r(S,ps,1,0,U[0]),r(S,pe,1,0,U[1]),r(S,pm,0,0,U[2]); n1,n2=a.shape[1],c.shape[1]; k=len(a); V=np.zeros((k,3,N)); V[:,0,:n1]=a; V[:,2,n1:2*n1]=bb; V[:,1,2*n1:2*n1+n2]=c/2; f=np.array([s.norm(q[0])*2.**-q[1] for q in E]+[1.]); V*=f[:,None,None]; Q=np.zeros((len(O),N))
        if len(O):
            D=[q[1] for q in O]; l=np.array([q[0] for q in O]); X=B.sums(D,l,b,b),B.sums(D,l,-b,b); Q[:,2*n1:2*n1+n2]=-r(X[0],ps,0,1,U[2])*2.**(ep-sg); Q[:,2*n1+n2:]=r(X[1],pm,1,0,U[3])*((-1.)**l)[:,None]; Q*=np.array([s.norm(int(q[0]))*2.**-q[1] for q in O])[:,None]
        return V[:-1],Q,V[-1].sum(0)+V[-1,1]
    def fields(s,cut=1e-9):
        """fields of the last nearest point with their strengths in the standard normalization: [(sector, spin, size, ss, se, ee)] or [('odd', spin, size, strength)]"""
        u,x,q,t,o=s.scale; R=[]
        for i,(a,b,c) in enumerate(s.we):
            if a+c>cut: l,D=s.ev[i] if i<len(s.ev) else (0,s.pt[1]); f=o*2.**D/s.norm(l); R.append(('even',l,D,a*u[i]*f,b*np.sqrt(u[i]*x[i])*f,c*x[i]*f))
        for i,w in enumerate(s.wo):
            if w>cut and i<len(s.od): l,D=s.od[i]; R.append(('odd',l,D,w*q[i]*o*2.**D/s.norm(l)))
            elif w>cut: f=w*t*o*2.**s.d/s.norm(2); sg,ep=s.pt; R.append(('even',2,float(s.d),f*sg*sg,f*sg*ep,f*ep*ep))
        return R
def hunt(F,start=None,box=(.5005,.6,1.,1.7),goal=3e-9,tests=60,rng=None,say=False):
    """from a (blind) start into the island: descent with memory (BFGS) on ln(distance).  Returns (s,e), distance, path.  In space with G2=5.5 and spin 4 >= 5.0226 it needed 10 to 29 tests for 75 equations.  F.prepare(b1,b2,12) for the range of e-s of the box makes it fast"""
    box=np.array(box); W=np.array([box[1]-box[0],box[3]-box[2]]); rng=rng or np.random.default_rng(); x=rng.random(2) if start is None else (np.array(start)-box[[0,2]])/W; P=lambda x:(box[0]+W[0]*x[0],box[2]+W[1]*x[1]); refl=lambda x:np.where(np.abs(x)%2>1,2-np.abs(x)%2,np.abs(x)%2)
    def E(x):
        s,e=P(x); d,g=F.slope(s,e,goal=goal)
        if goal<=d<1e-6: d=min(d,F.ask(s,e,rounds=3,goal=goal))
        return np.log(max(d,goal*.5)),g*W
    e,g=E(x); path=[P(x)+(float(np.exp(e)),)]; H=None; a=1.; n=1
    while e>np.log(goal) and n<tests:
        if H is None: H=np.eye(2)*.05/np.linalg.norm(g)
        p=-H@g
        if p@g>=0: H=np.eye(2)*.02/np.linalg.norm(g); p=-H@g
        y=refl(x+a*p*min(1,.3/np.linalg.norm(p))); f,q=E(y); n+=1; ok=f<e; path.append(P(y)+(float(np.exp(f)),)); s_,z=y-x,q-g; c=s_@z
        if ok and c>1e-12*np.linalg.norm(s_)*np.linalg.norm(z): r=1/c; A=np.eye(2)-r*np.outer(s_,z); H=A@H@A.T+r*np.outer(s_,s_)
        a=1. if ok else a*.3
        if a<1e-6: H=None; a=1.
        if ok: x,e,g=y,f,q
        if say: print(n,'%.7f %.7f %.2e'%path[-1],flush=True)
    return P(x),float(np.exp(e)),path
