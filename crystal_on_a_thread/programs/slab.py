"""Limits for the free energy of the cubic Ising magnet from threads.  Needs gcc; thread.c and site.c are compiled at the first use.
upper(p,q,r,K)            limits for ln lambda of the thread; the second number is an upper limit for f
lower(par,e,m,k,(p,q),K)  lower limit for f, formula (7) of the paper: thick slab with m+1 layers minus thin slab with m layers on the thread (p,q)
    par = (K1, h1, K2, K3, h3): outer layer (coupling, field), coupling between outer and next layer, next layer (coupling, field)
    e   = changes of the first and last row of the thick slab"""
import os, subprocess
HERE=os.path.dirname(os.path.abspath(__file__)); os.environ.setdefault("OMP_WAIT_POLICY","passive")
def program(name):
    p=os.path.join(HERE,name)
    if not os.path.exists(p): subprocess.run(["gcc","-O3","-march=native","-fopenmp","-o",p,p+".c","-lm"],check=True)
    return p
def upper(p,q,r,K,tol=2e-8,rounds=400):
    o=subprocess.run([program("thread"),str(p),str(q),str(r),repr(float(K)),str(rounds),repr(tol)],capture_output=True,text=True).stdout.split()
    return float(o[-2])-1e-8,float(o[-1])+1e-8
def site(N,ups,tol=1e-8,maxc=4000):
    """N spins in the memory; ups: one cycle of updates (place, coupling to the old spin there, field, [(place, coupling), ...])"""
    s="%d %d\n"%(N,len(ups))+"".join("%d %r %r %d "%(j,float(Ko),float(h),len(nb))+" ".join("%d %r"%(b,float(J)) for b,J in nb)+"\n" for j,Ko,h,nb in ups)
    o=subprocess.run([program("site"),str(maxc),repr(tol)],input=s,capture_output=True,text=True).stdout.split()
    return float(o[0]),float(o[1])
def thin(Kl,hl,Kp,p,q,tol=1e-8):
    """slab with the layers i (coupling Kl[i], field hl[i], coupling Kp[i] to the next layer); column n is joined to n-p and n-q. ln of the growth per column"""
    m=len(Kl); ix=lambda i,n:i*q+n%q; ups=[]
    for n in range(q):
        for i in range(m): ups.append((ix(i,n),Kl[i],hl[i],[(ix(i,n-p),Kl[i])]+([(ix(i-1,n),Kp[i-1])] if i else [])))
    a,b=site(m*q,ups,tol*q); return a/q,b/q
def thick(Kl,hl,Kp,k,edge,tol=1e-8):
    """the same layers, k rows with free ends, endless in the third direction; first and last row: edge = (couplings along the row, fields, couplings between the layers)"""
    e3,eh,ep=edge; m=len(Kl); ix=lambda i,j:i*k+j; ups=[]
    for j in range(k):
        out=j in (0,k-1)
        for i in range(m):
            nb=([(ix(i,j-1),Kl[i])] if j else [])+([(ix(i-1,j),(ep if out else Kp)[i-1])] if i else [])
            ups.append((ix(i,j),e3[i] if out else Kl[i],eh[i] if out else hl[i],nb))
    return site(m*k,ups,tol)
def layers(par,m,K):
    """(thin slab with m layers), (thick slab with m+1 layers)"""
    K1,h1,K2,K3,h3=par
    if m==3: return ([K1,K3,K1],[h1,h3,h1],[K2,K2]), ([K1,(K3+K)/2,(K3+K)/2,K1],[h1,h3/2,h3/2,h1],[K2,K,K2])
    if m==4: return ([K1,K3,K3,K1],[h1,h3,h3,h1],[K2,K,K2]), ([K1,K3,K,K3,K1],[h1,h3,0,h3,h1],[K2,K,K,K2])
def edges(n,e):
    Kl,hl,Kp=n; M=len(Kl); a,b,fi,fo,cp=e; o=(0,M-1)
    return [(b if i in o else a)*Kl[i] for i in range(M)],[(fo if i in o else fi)+hl[i] for i in range(M)],[cp*x for x in Kp]
def lower(par,e,m,k,pq,K,tol=1e-8):
    assert min(par)>=0
    d,n=layers(par,m,K); E=edges(n,e)
    return thick(*n,k+1,E,tol)[0]-thick(*n,k,E,tol)[1]-thin(*d,*pq,tol)[1]
