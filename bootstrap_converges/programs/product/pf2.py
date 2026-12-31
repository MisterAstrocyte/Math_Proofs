"""linear programs with product functionals  omega^-_a (z) x omega^+_b (zbar)  (Mazac 2016, Paulos 2019, Ghosh and Zheng 2023) in the plane and in space.
Second version: tables from tab2.py, every functional divided only by its own pole; columns with exact recursions (col3b.c), about 14 digits.
A block in space is a sum of blocks in the plane (Hogervorst 2016), G3(D,l) = sum_{n,j} A_nj(D,l) G2(D+2n,j)."""
import os, sys, pickle, ctypes, math, time, numpy as np
HERE=os.path.dirname(os.path.abspath(__file__)); vp=lambda a:a.ctypes.data_as(ctypes.c_void_p)
LC=ctypes.CDLL(HERE+'/conv.so'); DDL=ctypes.CDLL(HERE+'/dd21.so'); C16=ctypes.CDLL(HERE+'/col3b_16.so'); C24=ctypes.CDLL(HERE+'/col3b_24.so')
def toQ(h,l=None):
    h=np.ascontiguousarray(h,float).ravel(); l=np.zeros_like(h) if l is None else np.ascontiguousarray(l,float).ravel(); o=np.zeros(16*h.size,np.uint8); LC.toQ(h.size,vp(h),vp(l),vp(o)); return o
def frQ(q):
    q=np.ascontiguousarray(q); n=q.size//16; h=np.zeros(n); l=np.zeros(n); LC.frQ(n,vp(q),vp(h),vp(l)); return h,l
def gr(h):
    """Gamma(h+1/2)/(sqrt(pi) Gamma(h+1))"""
    h=np.array(h,float,copy=True); f=np.ones_like(h)
    for _ in range(26):
        m=h<24
        if not m.any(): break
        f=np.where(m,f*(h+1)/(h+.5),f); h=np.where(m,h+1,h)
    x=h+.25; y=1/(x*x); return f*0.56418958354775628695/np.sqrt(x)*(1+y*(-1./64+y*(21./8192+y*(-671./524288+y*(180323./134217728+y*(-20898423./8589934592.+y*(7426362705./1099511627776.)))))))
class Tab:
    """one type of functionals at one size of sigma: omega_i(h) = 2 sin^2(pi(h-2D-off)/2) * u_i(h) * 4^h ; u_i(h) returned by u()"""
    def __init__(s,D,off,M,names,c,one,cut): s.D=D; s.off=off; s.M=M; s.names=names; s.c=c; s.one=one; s.pw=4*D+2+2*off; s.hn=[2*D+off+2*k for k in range(M)]; s.lev=np.array([n for _,n in names],np.int32); s.kind=np.array([2 if a=='a' else 1 for a,_ in names]); s.code=np.array(s.lev+1000*(s.kind==1),np.int32); s.cut=np.array(cut,float)
    def smooth(s,h):
        x=1/(h+1); o=np.empty((len(s.names),h.size)); k=np.clip(np.searchsorted(s.cut,x,side='right')-1,0,len(s.cut)-2)
        for q in range(len(s.cut)-1):
            I=np.where(k==q)[0]
            if not I.size: continue
            a,b=s.cut[q],s.cut[q+1]; t=(2*x[I]-a-b)/(b-a); c=s.c[q]; b1=np.zeros((c.shape[0],I.size)); b2=np.zeros_like(b1)
            for m in range(c.shape[1]-1,0,-1): b1,b2=2*t*b1-b2+c[:,m:m+1],b1
            o[:,I]=t*b1-b2+c[:,:1]
        return o
    def u(s,h):
        h=np.asarray(h,float); f=gr(h)*np.exp((1-s.pw)*np.log(h+1)); R=np.array([(h+q+1)/(h-q) for q in s.hn]); fac=R[s.lev]; fac=np.where((s.kind==2)[:,None],fac*fac,fac)
        if s.off==0: fac=np.where((s.lev>0)[:,None],fac*R[0],fac)
        return s.smooth(h)*f*fac
class Fun:
    """tables at several sizes of sigma, interpolated between them; cut(M): only the levels n_- + n_+ < M"""
    def __init__(s,f):
        d=pickle.load(open(f,'rb')); s.M=d['M']; s.CUT=d['cut']; s.S=[float(x) for x,_ in d['tables']]; s.T=[t for _,t in d['tables']]; s.cut(s.M)
    def cut(s,M):
        na,nb=s.T[0]['-B']['names'],s.T[0]['+F']['names']; s.pairs=[(i,j) for i,a in enumerate(na) for j,b in enumerate(nb) if a[1]+b[1]<M]; s.N=len(s.pairs); s.ia=np.array([p[0] for p in s.pairs]); s.ib=np.array([p[1] for p in s.pairs]); return s
    def at(s,ds):
        s.at_s=ds; L=[np.prod([(ds-b)/(a-b) for b in s.S if b!=a]) for a in s.S]; r={}
        for typ,off in (('-B',0),('+F',1)): t=s.T[0][typ]; r[typ]=Tab(ds/2,off,s.M,t['names'],[sum(l*T[typ]['c'][q] for l,T in zip(L,s.T)) for q in range(len(s.CUT)-1)],sum(l*np.array(T[typ]['one']) for l,T in zip(L,s.T)),s.CUT)
        return r
def one(F,T): return T['-B'].one[F.ia]*T['+F'].one[F.ib]
def col2(F,T,D,l):
    """columns in the plane: arrays D, l -> matrix (points x functionals), a positive factor per point is free"""
    D=np.asarray(D,float); l=np.asarray(l,float); h=(D-l)/2; b=(D+l)/2; m,p=T['-B'],T['+F']; mh,mb,ph,pb=m.u(h),m.u(b),p.u(h),p.u(b); return (mh[F.ia]*pb[F.ib]+mb[F.ia]*ph[F.ib]).T
def colinf(F,T,h):
    """infinite spin at fixed h = (size - spin)/2 in the plane"""
    m,p=T['-B'],T['+F']; a=m.smooth(np.array([1e13]))[:,0]; return (a[F.ia][:,None]*p.u(np.asarray(h,float))[F.ib]).T
GX2,GW2=np.polynomial.legendre.leggauss(40)
def col3c(F,T,D,l):
    """columns in space"""
    m,p=T['-B'],T['+F']; D=np.ascontiguousarray(D,float); L=np.ascontiguousarray(l,np.int32); n1,n2=len(m.names),len(p.names); nf,lib=(16,C16) if max(n1,n2)<=16 else (24,C24); J=max(c.shape[1] for c in m.c+p.c); assert max(n1,n2)<=nf
    def pk(t):
        o=np.zeros((len(t.c),len(t.names),J))
        for g,c in enumerate(t.c): o[g,:,:c.shape[1]]=c
        return np.ascontiguousarray(o)
    c1,c2=pk(m),pk(p); out=np.zeros((D.size,n1,nf)); lib.col3b(D.size,vp(D),vp(L),n1,n2,J,len(m.cut)-1,F.M,vp(m.cut),vp(c1),vp(c2),vp(m.code),vp(p.code),ctypes.c_double(F.at_s),GX2.size,vp(GX2),vp(GW2),vp(out)); return out[:,F.ia,F.ib]
_W={}
KK=(1,2,4,8,16,32)
def winf(t,m0=20):
    """weights of omega^+ at t/2 + m for infinite spin at fixed twist t, m = 0..32 M: they do not depend on the size of sigma.
    w(m) = sum_{p+n=m} a_p a_n (c+p)_n (d)_n / ((c)_n (d+p)_n), a_k = (1/2)_k/k!, c = t/2, d = (t-1)/2: a convolution"""
    key=round(float(t),12)
    if key not in _W:
        M=int(m0+.8*t); n=KK[-1]*M+1; j=np.arange(n-1.); c=t/2; d=(t-1)/2
        if d<=1e-12: w=2*np.cumprod(np.concatenate([[1.],(j+.5)/(j+1)])); w[0]=1.
        else: b=np.cumprod(np.concatenate([[1.],(j+.5)/(j+1)*((d+j)/(c+j))])); w=np.convolve(b,b)[:n]*np.cumprod(np.concatenate([[1.],(c+j)/(d+j)]))
        _W[key]=(M,w)
    return _W[key]
def colinf3(F,T,tau):
    """infinite spin at fixed twist tau = size - spin in space: only omega^-(infinity) and a sum of omega^+ at tau/2 + p + n.
    The rest of the sum after m terms is m^-(2 s + 3) (A log m + B)(1 + O(1/m)): five steps of extrapolation"""
    m,p_=T['-B'],T['+F']; a=m.smooth(np.array([1e13]))[:,0]; out=[]; q=2*F.at_s+3
    for t in np.atleast_1d(np.asarray(tau,float)):
        M,w=winf(t); cs=np.cumsum(p_.u(t/2+np.arange(KK[-1]*M+1.))*w,axis=1); y=[cs[:,k*M] for k in KK]
        for e in (q,q,q+1,q+1,q+2): z=2.**e; y=[(z*y[i+1]-y[i])/(z-1) for i in range(len(y)-1)]
        out.append(y[0])
    V=np.array(out).T; return (a[F.ia][:,None]*V[F.ib]).T
class LP:
    """columns C (points x N, any positive scale), right side -one. Phase one: smallest sum of artificial strengths"""
    def __init__(s,b,r=None): s.b=np.asarray(b,float); s.N=s.b.size; s.r=np.ones(s.N) if r is None else r
    def solve(s,C,grp,bas=None,cost=None,tol=1e-12,maxit=200000,keep=None):
        n=len(C); C=C/np.abs(C).max(axis=1)[:,None]; col=toQ(C); b=toQ(-s.b/np.abs(s.b).max()); bs=np.arange(n,n+s.N).astype(np.int32) if bas is None else np.array(bas,np.int32); xB=np.zeros(16*s.N,np.uint8); al=np.zeros(16*s.N,np.uint8); red=np.zeros(n); art=np.zeros(16*s.N*s.N,np.uint8) if keep is None else keep; st=ctypes.c_int(0 if keep is None else 1); t=ctypes.c_double(tol); cost=np.zeros(n) if cost is None else np.asarray(cost,float)
        it=DDL.simplexdd2(s.N,n,vp(col),vp(cost),vp(b),vp(bs),vp(xB),vp(al),maxit,ctypes.byref(t),0,vp(red),vp(art),ctypes.byref(st),vp(np.asarray(grp,np.int32)),int(max(grp))+1); x,_=frQ(xB)
        return dict(it=it,ph=st.value,bs=bs,x=x,red=red,al=frQ(al),art=art,t=float(sum(abs(x[k]) for k in range(s.N) if bs[k]>=n)),C=C)
