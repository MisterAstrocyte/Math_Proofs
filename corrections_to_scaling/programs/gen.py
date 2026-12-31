# finds good approximations (no proof here): fixed point, eigenvectors, eigenvalues.  Writes data_72.json:  python3 gen.py 72   (needs mpmath, about one minute)
import os; os.chdir(os.path.dirname(os.path.abspath(__file__)))
import json, math, sys, time
from mpmath import mp, mpf, matrix, lu_solve
mp.dps=80
M=int(sys.argv[1]) if len(sys.argv)>1 else 60
kap=mpf(2)**(-mpf(5)/3); rk=mp.sqrt(kap)
g=[mpf(1)]
for q in range(2*M+3): g.append(g[-1]*(q+mpf(1)/2))
def A(k,p): return g[k+p]/(g[k]*g[p])
kp=[kap**q for q in range(2*M+2)]
bi=[[mpf(math.comb(q,m)) for m in range(M)] for q in range(2*M)]
def Q(f,h):
    ff=[f[i]/g[i] for i in range(M)]; hh=[h[i]/g[i] for i in range(M)]
    v=[kp[q]*g[q]*mp.fsum(ff[k]*hh[q-k] for k in range(max(0,q-M+1),min(q,M-1)+1)) for q in range(2*M-1)]
    return [mp.fsum(bi[q][m]*v[q] for q in range(m,2*M-1)) for m in range(M)]
def Lmat(h,odd=0):
    W=matrix(M,M)
    V=[[2*h[k]*A(k,p+odd)*kp[k+p]*(rk if odd else 1) for k in range(M)] for p in range(M)]
    for p in range(M):
        for m in range(M):
            W[m,p]=mp.fsum(bi[k+p][m]*V[p][k] for k in range(max(0,m-p),M))
    return W
t=time.time()
b=mpf('1.17903017044626973250396899327518785974')
h=[b**l/(mpf(2)**l*math.factorial(l)) for l in range(M)]
for i in range(24): h=Q(h,h); h=[x/h[0] for x in h]
s=Q(h,h)[0]; h=[x/s for x in h]
for i in range(9):
    F=[x-y for x,y in zip(Q(h,h),h)]; print(i,mp.nstr(max(abs(x) for x in F),5),flush=True)
    if max(abs(x) for x in F)<mpf(10)**(-74): break
    L=Lmat(h); 
    for j in range(M): L[j,j]-=1
    d=lu_solve(L,matrix(F)); h=[h[j]-d[j] for j in range(M)]
print('fixed point',time.time()-t,flush=True)
out={'M':M,'h':[mp.nstr(x,75) for x in h]}
sig=mpf(5)/2
for odd in (0,1):
    L=Lmat(h,odd); D=[sig**j for j in range(M)]
    X=matrix(M,M)
    for i in range(M):
        for j in range(M): X[i,j]=L[i,j]*D[i]/D[j]
    E,ER=mp.eig(X); idx=sorted(range(M),key=lambda j:-mp.re(E[j]))
    print('eig',odd,time.time()-t,flush=True)
    out['lam%d'%odd]=[mp.nstr(mp.re(E[j]),60) for j in idx]
    print([mp.nstr(mp.re(E[j]),25) for j in idx[:12]], 'max imag', mp.nstr(max(abs(mp.im(E[j])) for j in range(M)),5))
    B=matrix(M,M)
    for n,j in enumerate(idx):
        c=[mp.re(ER[i,j]) for i in range(M)]; k=max(range(M),key=lambda i:abs(c[i]))
        for i in range(M): B[i,n]=c[i]/c[k]
    S=B**-1
    PP=[]; SS=[]
    for n in range(M):
        u=max(abs(S[n,l]) for l in range(M))      # dual norm of the left eigenvector (scaled coordinates)
        SS.append([mp.nstr(S[n,l]/u*D[l],50,min_fixed=1,max_fixed=0) for l in range(M)])
        PP.append([mp.nstr(B[l,n]*u/D[l],50,min_fixed=1,max_fixed=0) for l in range(M)])
        if n<6: print(n,'norm of right vector',mp.nstr(mp.fsum(abs(B[l,n]*u) for l in range(M)),6))
    print('norm S',mp.nstr(max(mp.fsum(abs(mpf(SS[n][l]))/D[l] for n in range(M)) for l in range(M)),6),'norm P',mp.nstr(max(mp.fsum(abs(mpf(PP[n][l]))*D[l] for l in range(M)) for n in range(M)),6))
    out['vec%d'%odd]=PP; out['cov%d'%odd]=SS
    print('done',odd,time.time()-t,flush=True)
json.dump(out,open('data_%d.json'%M,'w'))
