"""python3 inside_space.py ends.json     finite solutions in space away from the middle point, against the limits of Theorem 4 (ordinary numbers, double precision)
Solutions at the right ends for the gaps 4 and 5 behind the stress tensor, 21 to 136 equations.  Every term of a block is z^a zbar^b with a + b = size + n.
Blocks: sum of terms r^(D+n) P_j(cos) with coefficients >= 0 from the Casimir recursion in three dimensions, r = sqrt(z zbar), cos = (z+zbar)/(2r).
Unit of the strengths in ends.json: (4 r)^size with r = 3 - 2 sqrt 2.  The factor to the strength of the paper (share at the middle point) is printed first."""
import sys, json, math, numpy as np
R4=4*(3-2*2**.5); nu=.5; ORDER={21:11,36:15,55:19,78:23,105:27,136:31}; memo={}
def coeffs(D,l,nmax=300):
    """A[n][j] >= 0: the block is sum_n r^(D+n) sum_j A[n][j] P_j(cos), A[0] = P_l, P_j(1) = 1"""
    k=(l,round(D,12))
    if k in memo: return memo[k]
    J=l+nmax+3; A=np.zeros(J+2); A[l]=1; C0=D*(D-2*nu-2)+l*(l+2*nu); out=[A]; j=np.arange(J+2,dtype=float)
    for n in range(1,nmax+1):
        E=D+n-1; B=np.zeros(J+2); i=j[:-1]; B[1:]+=.5*(E+i)**2*(i+2*nu)/(2*(i+nu))*A[:-1]; i=j[1:]; B[:-1]+=.5*(E-i-2*nu)**2*i/(2*(i+nu))*A[1:]
        En=D+n; den=.5*(En*(En-2*nu-2)+j*(j+2*nu)-C0); ok=np.abs(den)>1e-12; B=np.where(ok,B/np.where(ok,den,1),0); B[l+n+1:]=0; A=B; out.append(A)
    memo[k]=np.array(out); return memo[k]
def legendre(x,J):
    P=np.empty(J); P[0]=1; P[1]=x
    for j in range(1,J-1): P[j+1]=((2*j+1)*x*P[j]-j*P[j-1])/(j+1)
    return P
def parts(f,z,y,below=None):
    """all terms (E, value) of the four-point function at the point (z, zbar) = (z, y), the field 1 included"""
    r=math.sqrt(z*y); c=(z+y)/(2*r); out=[(0.,1.)]
    for l,D,p in f:
        A=coeffs(D,l); n=len(A) if below is None else max(0,min(len(A),math.ceil(below-D)))
        if n: v=A[:n]@legendre(c,A.shape[1]); out+=list(zip(D+np.arange(n),p/R4**D*v*r**(D+np.arange(n))))
    return out
def total(f,z,y): return math.fsum(v for _,v in parts(f,z,y))
def B(t,k): return math.exp(math.lgamma(t+k)-math.lgamma(t)-math.lgamma(k+1))
def error(f,s,L,z,y):
    """error of the terms with E < 2L+2s at the point (z,y), divided by the value in the middle"""
    a=((1-z)*(1-y))**s; b=(z*y)**s; cut=2*L+2*s; S=total(f,.5,.5)
    return abs(math.fsum([a*v for E,v in parts(f,z,y,cut) if E<cut]+[-b*v for E,v in parts(f,1-z,1-y,cut) if E<cut]))/S
if __name__=='__main__':
    ends=json.load(open(sys.argv[1]))['ends']; ratio=[]
    for l,D in ((2,4.),(2,5.),(2,3.)): print('spin %d size %g: factor %.5f'%(l,D,total([(l,D,1.)],.5,.5)-1))
    for g in (4.,5.):
        R=sorted([(ORDER[r['N']],r) for r in ends if r['gap']==g and r['N'] in ORDER],key=lambda q:q[0])
        x=[(a,sum(p*(total([(l,D,1.)],.5,.5)-1) for l,D,p in r['fields'] if l==2 and abs(D-g)<.02)) for a,r in R]; print('gap %g: strength of the extra field at the gap  '%g+'  '.join('L%d %.3e'%q for q in x))
        print('  on the line z = zbar: error of the terms with E < 2L+2s, and the limit of Theorem 4'); last=None
        for L,r in R:
            f,s=r['fields'],r['lo']; t=2*s; T=parts(f,.5,.5); S=math.fsum(v for _,v in T); hv=math.fsum(v for E,v in T if E>=2*L+t)/S; hl=2*L*B(t,L)/4.**L; row=[]
            for z in (.6,.75,.9,.97): e=error(f,s,L,z,z); l=2*(2*L+1)*B(t,L+1)*z**(2*L+t); assert e<=l or e<1e-12; row.append((e,l)); ratio+=[l/e] if e>1e-12 else []
            fac='' if last is None else '  factor per order '+' '.join('%.3f'%((e/q)**.25) if e>1e-12 else '-' for (e,_),(q,_) in zip(row,last)); last=row; assert hv<=hl
            print('    L = %2d  heavy terms %.1e, limit %.1e   '%(L,hv,hl)+'  '.join('z=%g: %.1e, limit %.1e'%(z,e,l) for z,(e,l) in zip((.6,.75,.9,.97),row))+fac)
        print('  in the square: error of the terms with E < 2L+2s at (z, zbar), factor per order, and ((1+r)/2)^2 with r = max |2z-1|')
        for z,y in ((.75,.6),(.75,.4),(.9,.7),(.9,.5),(.9,.3)):   # on z + zbar = 1 the equation holds by symmetry
            e=[(L,error(r['fields'],r['lo'],L,z,y)) for L,r in R]; ok=[q for q in e if q[1]>1e-12]; m=max(abs(2*z-1),abs(2*y-1))
            print('    (%g, %g)  '%(z,y)+' '.join('L%d %.1e'%q for q in e)+'   factor %.3f   law %.4f'%((ok[-1][1]/ok[0][1])**(1/(ok[-1][0]-ok[0][0])),((1+m)/2)**2),flush=True)
    print('z^2 = 0.36 0.5625 0.81 0.9409   limit divided by error on the line, over all cases: %.0f to %.0f'%(min(ratio),max(ratio)))
