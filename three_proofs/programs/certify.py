"""certify.py: yes-certificates on the line with ball arithmetic (python-flint).
A certificate is (s, e, g, fields D_1.., strengths p_1..) with rational numbers; the strengths of the first |N| fields of the list "solve" are not given: they are the solution of R_m = 0 for the rungs 2s+m < g.
proves: all strengths > 0, R_m = 0 for the rungs below g, R_m > 0 for all others (finitely many by balls, the rest by the bound |U_m| <= (|sig|+beta)/D_m)."""
import os; DATA=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','data','')
from flint import arb, fmpq, ctx, arb_mat
import json, sys
ctx.prec=160
def Q(x): return x if isinstance(x,fmpq) else fmpq(*map(int,str(x).split('/'))) if '/' in str(x) else fmpq(int(x)) if '.' not in str(x) else fmpq(int(str(x).replace('.','')),10**len(str(x).split('.')[1]))
def setup(p,D):
    """p = 2s, D: rational.  returns lam, sig, nu*, beta  (balls), checks lam > nu*"""
    lam=arb(D*(D-1)); sig=arb(2*D-1)*(arb(D-p)).sin_pi()/arb.pi(); E=p+D*(D-1)-(p-fmpq(1,2))**2; b=(p-1)**2; A2=fmpq(1,2)-b-2*E; A0=-fmpq(3,8)+b/2-E/2+b*E
    # nu_m = |A2 q^2 + A0| / (((q-1)^2+E)((q+1)^2+E)),  q = m+p-1/2 ; sup over all m >= 0: for q >= q0 >= 1, E >= 0: (q^2-1)^2+2E(q^2+1)+E^2 =: Z
    best=arb(0)
    for m in range(0,60):
        q=m+p-fmpq(1,2); v=abs(arb((A2*q*q+A0)/(((q-1)**2+E)*((q+1)**2+E)))); best=best.max(v)
    q=60+p-fmpq(1,2); assert E>=0; tail=arb((abs(A2)*q*q+abs(A0))/((q*q-1)**2)); best=best.max(tail)       # for q >= q60: |A2 q^2+A0|/((q^2-1)^2) falls
    assert lam>best; return lam,sig,best,abs(sig)*best/(lam-best)
def column(p,D,K,M):
    """r_0..r_M as balls; the walk is solved on 0..K with the enclosure of U_(K+1)"""
    lam,sig,nu,beta=setup(p,D); den=lambda m: arb(m*m+(2*p-1)*m+p+D*(D-1))
    A=[arb((m+1)*(p+m)*(2*p+m-1)/(2*(2*p+2*m-1))) for m in range(K+1)]; C=[arb(m*(p+m-1)*(2*p+m-2)/(2*(2*p+2*m-1))) for m in range(K+1)]
    UK=(-1)**(K+2)*sig/den(K+1)+arb(0,(beta/den(K+1)).abs_upper()) if False else (-1)**(K+2)*sig/den(K+1)+arb(0,float((beta/den(K+1)).upper())*1.0000001)
    # A U_(m+1) - (A+C+lam) U_m + C U_(m-1) = (-1)^m sig ; forward elimination U_m = x_m U_(m+1) + y_m
    x=[];y=[]
    for m in range(K+1):
        d=A[m]+C[m]+lam-(C[m]*x[m-1] if m else 0); x.append(A[m]/d); y.append(((C[m]*y[m-1] if m else 0)-(-1)**m*sig)/d)
    U=[None]*(K+2); U[K+1]=UK
    for m in range(K,-1,-1): U[m]=x[m]*U[m+1]+y[m]
    r=[]
    for m in range(M+1): r.append(U[m]+(-1)**m*sig/arb((p+m-D)*(p+m+D-1)))
    return r,abs(sig)+beta,abs(sig),den
def check(c,K=240,M=160,verbose=False):
    s,e,g=Q(c['s']),Q(c['e']),Q(c['g']); p=2*s; assert p>=1
    N=[m for m in range(20) if p+m<g]; Ds=[Q(x) for x in c['fields']]; ps=[None if x is None else arb(Q(x)) for x in c['strengths']]
    assert Ds[0]==e and all(D>=g for D in Ds[1:]) and all((D-p).q!=1 for D in Ds) and all(p+m!=g for m in range(20))
    cols=[column(p,D,K,M) for D in Ds]; un=[i for i,x in enumerate(ps) if x is None]; assert len(un)==len(N)
    if N:
        A=arb_mat(len(N),len(N),[cols[i][0][m] for m in N for i in un]); b=arb_mat(len(N),1,[-1-sum((ps[i]*cols[i][0][m] for i in range(len(Ds)) if i not in un),arb(0)) for m in N]); X=A.solve(b)
        for k,i in enumerate(un): ps[i]=X[k,0]
    if not all(x>0 for x in ps): return False,'strength not positive',ps
    lo=None
    for m in range(M+1):
        if m in N: continue
        R=1+sum((x*cl[0][m] for x,cl in zip(ps,cols)),arb(0))
        if not R>0: return False,'rung %d'%m,ps
        v=float(R.lower()); lo=v if lo is None else min(lo,v)
    # all m > M: |r_m| <= (|sig|+beta)/D_m + |sig|/((p+m-D)(p+m+D-1)), falling in m if p+M > D
    assert all(p+M>D+1 for D in Ds); m=M+1; t=sum((x*(cl[1]/cl[3](m)+cl[2]/arb((p+m-D)*(p+m+D-1))) for x,cl,D in zip(ps,cols,Ds)),arb(0))
    if not t<1: return False,'tail',ps
    return True,min(lo,float((1-t).lower())),ps
if __name__=='__main__':
    L=json.load(open(sys.argv[1] if len(sys.argv)>1 else DATA+'certificates_line.json')); n=0
    for c in L:
        ok,v,ps=check(c); n+=ok; print(c['s'],c['e'],'proved' if ok else 'NOT proved',v if ok else v,len(c['fields']),'fields')
    print(n,'of',len(L),'proved')
