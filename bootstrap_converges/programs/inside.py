"""python3 inside.py line.json     finite solutions in one dimension away from the middle point, against the limits of Theorem 4 (ordinary numbers with 50 digits)
S = value of the four-point function in the middle, t = 2s, x = E - t, B_k = binom(max(1,t)+k-1, k); every limit is the one with delta = 0
1. slow growth, part (i): the left side divided by B_k S, for all odd k up to L
2. the terms with E >= 2L + t, part (iii), and the error of the other terms at four places, part (iv); then the factor per order, which the theorem puts at z^2
3. the whole solutions, no term left out: the factor per order is close to |v| with v = w/(1+sqrt(1-w^2)), w = 2z-1
4. the bound on the first field: L * (bound - exact), and its limit from fits with powers and logarithms of L"""
import sys, json, math
from mpmath import mp, mpf, sqrt, log, matrix, lu_solve, binomial, hyp2f1
mp.dps=50
PLACES=('0.6','0.75','0.9','0.97')
def terms(r,nmax=400):
    """all terms q (2z)^E of the solution: E = size + n, q = strength * share of the term in the block at the middle point; the field 1 is E = 0, q = 1"""
    T=[(mpf(0),mpf(1))]
    for S,P in zip(r['sizes'],r['strengths']):
        S,P=mpf(S),mpf(P); a=mpf(1); c=[a]
        for n in range(1,nmax): a=a*(S+n-1)**2/((2*S+n-1)*n)/2; c.append(a)
        t=sum(c); T+=[(S+n,P*x/t) for n,x in enumerate(c) if P*x/t>mpf(10)**-70]
    return T
def B(tau,k): return binomial(tau+k-1,k)
def light(T,L,t,z):
    """error of the terms with E < 2L+t at the point z, divided by S, and its limit"""
    S=sum(q for _,q in T); tau=max(mpf(1),t)
    e=abs(sum(q*2**E*((1-z)**t*z**E-z**t*(1-z)**E) for E,q in T if E<2*L+t))/S
    return e, 2*(2*L+1)*B(tau,L+1)*z**(2*L)*(2*z*(1-z))**t*(2*(1-z))**(-tau)
if __name__=='__main__':
    D=json.load(open(sys.argv[1])); get={(r['s'],r['N']):r for r in D}; worst=[]
    for s in (.25,.5,1.):
        print('size of sigma',s); last=None
        for N in (4,6,8,10,12,16,20,30,40):
            r=get[s,N]; L=2*N-1; t=2*mpf(s); tau=max(mpf(1),t); T=terms(r); S=sum(q for _,q in T); X=[(E-t,q) for E,q in T]; b=[mpf(1)]*len(X); g=[]
            for k in range(1,L+1):
                b=[y*(x-k+1)/k for (x,_),y in zip(X,b)]
                if k%2: g.append(sum(q*y for (x,q),y in zip(X,b) if x>=k)/S/B(tau,k))
            hv=sum(q for E,q in T if E>=2*L+t)/S; hl=2*L*B(tau,L)/mpf(4)**L; assert max(g)<=1 and hv<=hl
            row=[light(T,L,t,mpf(z)) for z in PLACES]; assert all(e<=l for e,l in row); worst+=[l/e for e,l in row]
            fac='' if last is None else '  factor per order '+' '.join('%.3f'%float((e/f)**(mpf(1)/(L-last[0]))) for (e,_),(f,_) in zip(row,last[1])); last=(L,row)
            print('  L = %2d  (i) %.3f to %.3f   (iii) %.1e, limit %.1e   (iv) '%(L,float(min(g)),float(max(g)),float(hv),float(hl))+'  '.join('z=%s: %.1e, limit %.1e'%(z,float(e),float(l)) for z,(e,l) in zip(PLACES,row))+fac)
    print('z^2 = '+' '.join('%.4f'%float(mpf(z)**2) for z in PLACES)+'   limit divided by error, over all cases: %.0f to %.0f'%(float(min(worst)),float(max(worst))))
    print('whole solutions (blocks as hypergeometric functions), relative error')
    for s in (.25,.5,1.):
        for z in ('0.8','0.9','0.95'):
            z=mpf(z); w=2*z-1; v=w/(1+sqrt(1-w*w)); e=[]; t=2*mpf(s)
            for N in (10,20,40):
                r=get[s,N]; G=lambda y: 1+sum(mpf(P)*(2*y)**mpf(S)*hyp2f1(mpf(S),mpf(S),2*mpf(S),y)/hyp2f1(mpf(S),mpf(S),2*mpf(S),mpf(1)/2) for S,P in zip(r['sizes'],r['strengths'])); a=(1-z)**t*G(z); b=z**t*G(1-z); e.append((2*N-1,abs(a-b)/b))
            use=[x for x in e if x[1]>mpf(10)**-25]; k=(use[-1][1]/use[0][1])**(mpf(1)/(use[-1][0]-use[0][0]))
            print('  size of sigma %.2f  z = %.2f  |v| = %.4f   '%(s,float(z),float(v))+' '.join('L%d %.1e'%(L,float(x)) for L,x in e)+'   factor per order %.3f'%float(k),flush=True)
    print('bound on the first field')
    for s in (.25,.5,1.):
        R=[(2*r['N']-1,mpf(r['sizes'][0])-2*mpf(s)-1) for r in D if r['s']==s and r['N']>=8]
        def fit(basis,m):
            P=R[-m:]; A=matrix(m,m); b=matrix(m,1)
            for i,(L,e) in enumerate(P):
                for j in range(m): A[i,j]=basis(j,mpf(L))
                b[i]=e
            return lu_solve(A,b)
        logs=[lambda L:1/L]+[(lambda L,k=k,i=i: log(L)**i/L**k) for k in (2,3,4) for i in range(k-1,-1,-1)]
        print('  size of sigma %.2f  L*(bound - exact): %.6f at L = 79;  for L -> infinity: '%(s,float(R[-1][0]*R[-1][1]))+'  '.join('%d terms, with logarithms %.6f, powers only %.6f'%(m,float(fit(lambda j,L: logs[j](L),m)[0]),float(fit(lambda j,L: L**-(j+1),m)[0])) for m in (6,8,10)))
    print('5/pi = %.6f'%(5/math.pi))
