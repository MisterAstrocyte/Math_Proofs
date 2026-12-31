# Exact full sums on small random magnets: the inequalities used in Section 4 and Appendix C of the paper.  Ordinary numbers.
import numpy as np, itertools, json, os
W=os.path.join(os.path.dirname(os.path.abspath(__file__)),'')
rng=np.random.default_rng(7)
def spins(n):
    k=np.arange(2**n,dtype=np.int64); return (1-2*((k[:,None]>>np.arange(n))&1)).astype(np.float64)
def grid(dims):
    s=list(itertools.product(*[range(d) for d in dims])); ix={a:i for i,a in enumerate(s)}
    return s,[(ix[a],ix[tuple(a[q]+(q==k) for q in range(len(dims)))]) for a in s for k in range(len(dims)) if a[k]+1<dims[k]]
w0=dict(griffiths=9e9,lebowitz=9e9,newman=9e9,slope=0.,invisible=0.,entropy=0.); pairs=0
for trial in range(60):
    s,b=grid([(3,4),(2,2,3),(3,3),(2,5),(2,2,2)][trial%5]); n=len(s); S=spins(n)
    J=rng.uniform(0,1.0,len(b))*rng.choice([0.3,0.7,1.2]); B=np.array([S[:,i]*S[:,j] for i,j in b]); w=np.exp(J@B); w/=w.sum()
    C=(S*w[:,None]).T@S; mb=B@w; K=(B*w)@B.T-np.outer(mb,mb); w0['griffiths']=min(w0['griffiths'],K.min())
    for x,(i,j) in enumerate(b):
        for y,(k,l) in enumerate(b): w0['lebowitz']=min(w0['lebowitz'],C[i,k]*C[j,l]+C[i,l]*C[j,k]-K[x,y]); pairs+=1
    h=rng.uniform(0,1,len(b))*(rng.uniform(size=len(b))<0.7); a=rng.uniform(0,1,n)
    M2=(S@a)**2; EM=M2@w; w0['newman']=min(w0['newman'],3-(M2**2@w)/EM**2); H=h@B-h@mb; V=(H**2)@w; F=M2/EM
    w0['slope']=max(w0['slope'],abs(F@(w*H))/np.sqrt(2*V))
    for t in (0.01,0.05,0.2,0.5,1.0):
        tm=min(t,np.min(J/np.maximum(h,1e-12))); q=w*np.exp(-tm*H); Z=q.sum(); p=np.log(Z); q/=Z
        w0['entropy']=max(w0['entropy'],abs(np.sum(w*np.log(w/q))-p))
        if p>1e-12: w0['invisible']=max(w0['invisible'],abs(F@w-F@q)/np.sqrt(8*p))
print('smallest slack / largest share of the bound:',w0,'pairs',pairs)
# formula (1): random clusters against bond energies on a 2x3 box
s,b=grid((2,3)); n=len(s); S=spins(n); m=len(b); beta=0.6; p=1-np.exp(-2*beta); B=np.array([S[:,i]*S[:,j] for i,j in b]); w=np.exp(beta*B.sum(0)); w/=w.sum()
om=np.array(list(itertools.product([0,1],repeat=m)))
def cl(o):
    par=list(range(n))
    def f(x):
        while par[x]!=x: x=par[x]
        return x
    for k,(i,j) in enumerate(b):
        if o[k]: par[f(i)]=f(j)
    return sum(f(x)==x for x in range(n))
wo=np.array([p**o.sum()*(1-p)**(m-o.sum())*2.0**cl(o) for o in om]); wo/=wo.sum(); mo=wo@om; Ko=(om*wo[:,None]).T@om-np.outer(mo,mo)
mb=B@w; K=(B*w)@B.T-np.outer(mb,mb); print('formula (1), largest error',np.max(np.abs(Ko-p**2/4*K-np.diag(p*(1-p)*(1+mb)/2))))
# the periodic cube 3x3x3 from the exact counts
E,M,g=np.loadtxt(W+'cube3.txt').T; r=[]
for be in np.linspace(0,0.6,121):
    w=g*np.exp(be*(E-81)); w/=w.sum(); e=E@w; V=((E-e)**2)@w; r.append((be,V,((M**2)*(E-e))@w/((M**2)@w)/np.sqrt(2*V)))
r=np.array(r); print('3x3x3: largest slope/sqrt(2Var)',r[:,2].max(),'at',r[r[:,2].argmax(),0],'; at 0.22:',r[44,2],'; largest variance at beta',r[r[:,1].argmax(),0])
