"""rigid.py: S3-symmetric Fuchsian equations of order n = 4, 5 (rigid), exponents h_1=0,h_2,..,h_n of the F_i at z=0 (h_n fixed by the Fuchs relation).
F_i = y^(h_i/2) sum f_m y^m, y = z^2/(1-z).  X_i from crossing at z=1/2.  a(i,n) = coefficient of k_(h_i+2n)."""
from mpmath import mp, mpf, rf, factorial, matrix, lu_solve
def esym(v):
    p=[mpf(1)]
    for x in v: p=[(p[i] if i<len(p) else 0)+(x*p[i-1] if i>0 else 0) for i in range(len(p)+1)]
    return p
class Rigid:
    def __init__(o,s,hs,N=40,J=7):
        s=mpf(s); n=len(hs)+2; tot={4:2+8*s/3,5:(10+10*s)/3}[n]; h=[mpf(0)]+[mpf(x) for x in hs]; h.append(tot-sum(h)); o.s,o.h,o.n,o.J=s,h,n,J
        al=[(x-s)/2 for x in h]; be=[s/6+mpf(j)/3 for j in range(n)]; ea=esym(al); eb=esym(be)
        Q0=[(-1)**(n-m)*ea[n-m] for m in range(n+1)]; Q2=[eb[n-m] for m in range(n+1)]
        r=2*n-5; g=mpf(3)/4+(n-2)*(n-4); q=[None]*(n+1); q[n]=mpf(-2); q[n-1]=-(Q0[n-1]+Q2[n-1]); assert abs(q[n-1]+2*Q2[n-1]-r)<1e-20
        q[n-2]=g-Q0[n-2]-Q2[n-2]; B=Q2[n-1]; R2p=q[n-2]+2*Q2[n-2]; S=lambda a:a*(a-1)//2
        A=mpf(1)/2-n+3; w=-n*A*(A-1)*(A-2)-(S(n)+B+(n-1)*r)*A*(A-1)-((n-2)*g+S(n-1)*r+R2p)*A-S(n-2)*g; q[n-3]=w-Q0[n-3]-Q2[n-3]
        if n==4: x=-be[0]; q[0]=-sum(q[m]*x**m for m in range(1,n+1))
        else:
            x1,x2=-be[0],-be[1]; K1=sum(q[m]*x1**m for m in range(2,n+1)); K2=sum(q[m]*x2**m for m in range(2,n+1)); q[1]=-(K1-K2)/(x1-x2); q[0]=-K1-q[1]*x1
        ev=lambda Q,x: sum(Q[m]*x**m for m in range(n+1)); o.f=[]; o.Q=(Q0,q,Q2)
        for i in range(n):
            c=[mpf(1)]
            for k in range(1,N+1): c.append(-(ev(q,al[i]+k-1)*c[k-1]+(ev(Q2,al[i]+k-2)*c[k-2] if k>1 else 0))/ev(Q0,al[i]+k))
            f=[mpf(0)]*(N+1)
            for k in range(N+1):
                e0=s-3*h[i]/2-3*k; co=c[k]*(mpf(27)/4)**k; b=mpf(1)
                for m in range(N+1-k): f[k+m]+=co*b; b*=(e0-m)/(m+1)
            o.f.append(f)
        o.solveX()
    def solveX(o):
        n=o.n; N=len(o.f[0])-1; J=o.J; H=mpf(1)/2
        mul=lambda a,b:[sum(a[i]*b[k-i] for i in range(k+1)) for k in range(J+1)]
        def powser(a,p):
            r=[a[0]**p]
            for k in range(1,J+1): r.append(sum((p*j-(k-j))*a[j]*r[k-j] for j in range(1,k+1))/(k*a[0]))
            return r
        z=[H,mpf(1)]+[mpf(0)]*(J-1); om=[H,mpf(-1)]+[mpf(0)]*(J-1); y=mul(mul(z,z),powser(om,mpf(-1))); o.eta=[]
        for i in range(n):
            P=[mpf(0)]*(J+1)
            for m in range(N,-1,-1): P=mul(P,y); P[0]+=o.f[i][m]
            o.eta.append(mul(mul(P,powser(y,o.h[i]/2)),powser(z,-o.s)))
        eqs=[(a,b) for a in range(J+1) for b in range(a+1,J+1) if (a+b)%2==1]; eqs.sort(key=lambda t:(t[0]+t[1],t[0])); eqs=[(0,1),(0,3),(1,2),(2,3)]+[t for t in eqs if t not in ((0,1),(0,3),(1,2),(2,3))]; M=matrix(n-1,n-1); R=matrix(n-1,1)
        for r,(a,b) in enumerate(eqs[:n-1]):
            R[r]=-o.eta[0][a]*o.eta[0][b]
            for i in range(1,n): M[r,i-1]=o.eta[i][a]*o.eta[i][b]
        X=lu_solve(M,R); o.X=[mpf(1)]+[X[i] for i in range(n-1)]; o.defect=max(abs(sum(o.X[i]*o.eta[i][a]*o.eta[i][b] for i in range(n))) for a,b in eqs[n-1:n+4])
    def a(o,i,nn):
        ka=o.h[i]/2
        return sum(o.f[i][m]*mpf(4)**(-(nn-m))*rf(ka+m,nn-m)**2/(factorial(nn-m)*rf(2*ka+nn+m-mpf(1)/2,nn-m)) for m in range(nn+1))
