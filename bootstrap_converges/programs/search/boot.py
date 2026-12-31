
import ctypes,os,time,numpy as np
W=os.path.dirname(os.path.abspath(__file__))
LB=ctypes.CDLL(W+'/block.so');LC=ctypes.CDLL(W+'/conv.so');LP=ctypes.CDLL(W+'/lp2.so');DDL=ctypes.CDLL(W+'/dd.so')
vp=lambda a:a.ctypes.data_as(ctypes.c_void_p)
r4=4*(3-2*2**.5)
def toQ(h,l=None):
    h=np.ascontiguousarray(h,float).ravel(); l=np.zeros_like(h) if l is None else np.ascontiguousarray(l,float).ravel(); o=np.zeros(16*h.size,np.uint8); LC.toQ(h.size,vp(h),vp(l),vp(o)); return o
def frQ(q):
    q=np.ascontiguousarray(q); n=q.size//16; h=np.zeros(n); l=np.zeros(n); LC.frQ(n,vp(q),vp(h),vp(l)); return h,l
def blocksQ(nu,Dq,l,L,nmax):
    l=np.asarray(l,np.int32); M=sum(L-2*k+1 for k in range(L//2+1)); out=np.zeros(16*M*len(l),np.uint8)
    LB.blocks(ctypes.c_double(nu),len(l),vp(Dq),vp(l),L,nmax,vp(out)); return out.reshape(len(l),-1)
def blocks(nu,D,l,L,nmax): return blocksQ(nu,toQ(np.atleast_1d(np.asarray(D,float))),np.atleast_1d(l),L,nmax)
class Boot:
    """table of blocks on a grid in Delta. g0: smallest dimension allowed for an even spin 0 field"""
    def __init__(s,L,S,g0=1.0,dens=1.0,Dmax=60,nu=0.5,nmax=None):
        s.nu=nu;s.L=L;s.nmax=nmax or int(110+8*L);s.D=[];s.l=[]
        for l in range(0,S+1,2):
            lo=g0 if l==0 else l+2*nu; t=0
            while t<Dmax: s.D.append(lo+t); s.l.append(l); t+=(0.03+0.045*t)/dens
        s.g=blocks(nu,s.D,s.l,L,s.nmax); M=s.g.shape[1]//16; e=np.zeros(M); e[0]=1; s.idg=toQ(e).reshape(1,-1)
    def F(s,g,ds):
        N=ctypes.c_int(); g=np.ascontiguousarray(g); LP.cross2(len(g),s.L,ctypes.c_double(ds),vp(g),None,ctypes.byref(N)); o=np.zeros((len(g),16*N.value),np.uint8); LP.cross2(len(g),s.L,ctypes.c_double(ds),vp(g),vp(o),ctypes.byref(N)); return o,N.value
def table(L,S,**k):
    """block tables are slow to make: keep them in a file"""
    import pickle; f=f"{W}/table_{L}_{S}_{'_'.join(str(v) for v in k.values())}.pkl"
    if os.path.exists(f): return pickle.load(open(f,'rb'))
    b=Boot(L,S,**k); pickle.dump(b,open(f,'wb')); return b
def merge(ops,tol=0.02):
    out=[]
    for s,d,p in ops:
        if out and out[-1][0]==s and d-out[-1][1]<tol and not (s==2 and abs(out[-1][1]-3)<1e-9): o=out[-1]; w=o[2]+p; out[-1]=(s,(o[1]*o[2]+d*p)/w,w)
        else: out.append((s,d,p))
    return out
def refine_points(D,l,red,iT,sep):
    new=[]; DA=np.array(D);LA=np.array(l)
    for s in sorted(set(l)):
        I=np.where(LA==s)[0]; I=I[I!=iT]; I=I[np.argsort(DA[I])]; d=DA[I]; r=red[I]
        for q in range(1,len(I)-1):
            if r[q]<=r[q-1] and r[q]<=r[q+1]:
                h1=d[q]-d[q-1];h2=d[q+1]-d[q]
                if min(h1,h2)<sep: continue
                s1=(r[q]-r[q-1])/h1; s2=(r[q+1]-r[q])/h2; c2=(s2-s1)/(h1+h2)
                if c2<=0: continue
                dn=(d[q-1]+d[q])/2-s1/(2*c2); dn=min(max(dn,d[q]-0.5*h1),d[q]+0.5*h2)
                if abs(dn-d[q])>sep: new.append((float(dn),int(s)))
    return new
class Prob:
    def __init__(s,B): s.B=B; s.D=list(map(float,B.D)); s.l=list(map(int,B.l)); s.g=B.g.copy(); s.bas=None; s.first=True; s.iT=[i for i in range(len(s.D)) if s.l[i]==2 and abs(s.D[i]-(2*B.nu+2))<1e-12][0]
    def solve(s,ds,rounds=30,tol=1e-11,sep=1e-5,verbose=0,maxit=100000,tl=600):
        B=s.B; t0=time.time(); col,N=B.F(s.g,ds); rhs,_=B.F(B.idg,ds); hb,lb=frQ(rhs[0]); b=toQ(-hb,-lb); its=0; art=np.zeros(16*N*N,np.uint8); keep=0; ph1=0
        if s.bas is None: s.bas=np.arange(N)+10**7
        for rd in range(rounds):
            nc=len(s.D); cost=np.zeros(nc); cost[s.iT]=1; bs=np.array([x-10**7+nc if x>=10**7 else x for x in s.bas],np.int32)
            xB=np.zeros(16*N,np.uint8); al=np.zeros(16*N,np.uint8); red=np.zeros(nc); st=ctypes.c_int(keep); t=ctypes.c_double(tol)
            it=DDL.simplexdd2(N,nc,vp(col),vp(cost),vp(b),vp(bs),vp(xB),vp(al),maxit,ctypes.byref(t),verbose,vp(red),vp(art),ctypes.byref(st),vp(np.array([a//2 for a in s.l],np.int32)),max(s.l)//2+1)
            if it<0: s.bas=None; return dict(ok=False,it=it,rd=rd)
            its+=it; x,_=frQ(xB); s.bas=np.array([x_-nc+10**7 if x_>=nc else x_ for x_ in bs]); s.red=red; s.al=al; keep=1; ph=st.value; ph1+=ph
            pT=float(sum(x[k] for k in range(N) if bs[k]==s.iT)); new=refine_points(s.D,s.l,red,s.iT,sep)
            if verbose: print('  round',rd,'phase',2-ph,'its',it,'new',len(new),'sum art %.2e'%sum(abs(x[k]) for k in range(N) if bs[k]>=nc),flush=True)
            if not new or rd==rounds-1 or time.time()-t0>tl: break
            ng=blocks(B.nu,[a for a,_ in new],[q for _,q in new],B.L,B.nmax); nF,_=B.F(ng,ds); col=np.concatenate([col,nF]); s.g=np.concatenate([s.g,ng]); s.D+=[a for a,_ in new]; s.l+=[q for _,q in new]
        if ph: s.bas=None; return dict(ok=False,it=its,rd=rd,ph=1,art=float(sum(abs(x[k]) for k in range(N) if bs[k]>=nc)))
        ops=sorted((s.l[j],s.D[j],float(x[k])) for k,j in enumerate(bs) if j<nc and x[k]>1e-30)
        return dict(ok=True,it=its,rd=rd,ph1=ph1,new=len(new),pT=pT,c=ds**2/pT*(r4**(2*B.nu+2)),ops=ops,N=N,t=time.time()-t0,nc=len(s.D))
def pr(ds,r,n=11):
    print('%.6f'%ds,'N%d it %d rd %d new %d nc %d %.1fs c=%.8f'%(r['N'],r['it'],r['rd'],r['new'],r['nc'],r['t'],r['c']),[(s,round(d,4)) for s,d,p in merge(r['ops'])][:n],flush=True) if r['ok'] else print(ds,r,flush=True)
