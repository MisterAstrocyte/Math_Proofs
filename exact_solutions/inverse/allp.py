"""allp.py p1 p2 step : bounded inverse on l2 (al = 0) also for larger p, by a geometric series, in ball arithmetic.   K = K4 + R,  K4^-1 = B,  |B| |R|_HS < 1  =>  K^-1 exists, norm <= |B|/(1-|B||R|).
B_kj = h(q_j)/h(q'_k) * (4/pi^2) [1/(q'-q) - 1/(q'+q) + 2q/(q'^2+q^2)],   h(u) = (u/2)^2 G(x1) G(x2) |G(z)|^2,  G(x) = Gamma(x)/Gamma(x+1/2),  x1 = p/2-1/4+u/2, x2 = u/2+3/4-p/2, z = p/2-1/4+iu/2.
|1/(q'-q)| <= pi/2 (Hilbert), |1/(q'+q)| <= pi/2 (Hilbert), third matrix by the Schur test with q^(-1/2): <= (pi/sqrt2) sqrt((1+m1)(1+m2)).
R: from the bound (9) of paper 3: |R| <= 2q' |1/2-(p-1)^2|/(D (q^2+q'^2)) + 2q' nu_n/((lam_n-nu_n) D),  D = q^2+q'^2+1/2-(p-1)^2."""
import sys, json, time
from flint import arb, acb, fmpq, ctx
ctx.prec=80
PI=arb.pi(); up=lambda x: arb(x.abs_upper())
def hull(a,b): return arb(a).union(arb(b))
def G(x):
    """Gamma(x)/Gamma(x+1/2) falls with x (log-convexity): the two ends of the ball are enough"""
    f=lambda x: (x.lgamma()-(x+arb(1)/2).lgamma()).exp(); return f(x.lower()).union(f(x.upper()))
def G2(re,im):
    z=acb(re,im); w=z.lgamma()-(z+arb(1)/2).lgamma(); return (2*w.real).exp()
def h(p,u): return (u/2)**2*G(p/2-arb(1)/4+u/2)*G(u/2+arb(3)/4-p/2)*G2(p/2-arb(1)/4,u/2)
def tail_h(p,U):
    """|h(u)-1| for all u >= U, y = u/2 >= U/2.   (i) x-1/4 < (Gamma(x+1/2)/Gamma(x))^2 < x for x >= 1/2 (Watson; upper part: log-convexity).
    (ii) Stirling: log Gamma(z) = (z-1/2) log z - z + log(2 pi)/2 + R, |R| <= 1/(6|z|) for Re z > 0;  hence |log(|G(z)|^2 |z|)| <= 7/(6|z|) <= 7/(6y).
    The real factors are monotone in y with the limit 1, so max(1,.) and min(1,.) at y = U/2 are bounds for all larger y"""
    y=U/2; g=p/2-arb(1)/4; hi=(arb(7)/(6*y)).exp(); lo=(-arb(7)/(6*y)).exp()*(y/(y*y+g*g).sqrt())
    for x in (g+y,y+arb(3)/4-p/2): hi*=(y/(x-arb(1)/4)).sqrt().max(arb(1)); lo*=(y/x).sqrt().min(arb(1))
    return up(hi-1).max(up(1-lo))
def bound(p,J=20,M=40):
    # |B|
    a,b=arb(0),arb(0)
    for j in range(J): a=a.max(up(h(p,p-arb(1)/2+2*j))); b=b.max(up(1/h(p,p+arb(1)/2+2*j)))
    t=tail_h(p,p-arb(1)/2+2*J); a=a.max(1+t); b=b.max(1/(1-t)); q0=p+arb(1)/2
    # Schur: sum over q (step 2) of 2 q^(1/2)/(q'^2+q^2) <= (1/2) int + max;  max at q = q'/sqrt 3
    m1=up((2*(1/arb(3).sqrt()).sqrt()/(arb(4)/3))/q0/(PI/arb(2).sqrt()))
    # sum over q' (step 2) of 2q q'^(-1/2)/(q'^2+q^2): falling; <= (1/2) int_(q0-2)^oo, and if q0 < 2 add the first term
    m2=arb(0) if q0>2 else up(arb(3)**(arb(3)/4)/2/q0/(PI/arb(2).sqrt()))          # largest value of 2 q^(3/2) q0^(-1/2)/(q0^2+q^2) over q
    nB=a*b*4/PI**2*(PI+PI/arb(2).sqrt()*((1+m1)*(1+m2)).sqrt())
    # |R|_HS
    e=up(arb(1)/2-(p-1)**2); bb=(p-1)**2; S=arb(0)
    def nu(c):
        v=arb(0)
        for m in range(25): q=m+p-arb(1)/2; v=v.max(up(((arb(1)/2-bb-2*c)*q*q-arb(3)/8+bb/2-c/2+bb*c)/(((q-1)**2+c)*((q+1)**2+c))))
        q=25+p-arb(1)/2; return v.max(up((up(arb(1)/2-bb-2*c)*q*q+up(-arb(3)/8+bb/2-c/2+bb*c))/((q*q-1)**2)))
    for n in range(M):
        Q=p+arb(1)/2+2*n; lam=Q*Q-arb(1)/4; c=p+lam-(p-arb(1)/2)**2; assert c>0; v=nu(c); assert lam>v,(p,n); f=v/(lam-v)
        for m in range(M):
            q=p-arb(1)/2+2*m; s=q*q+Q*Q; D=s+arb(1)/2-bb; S+=up(2*Q*e/(D*s)+2*Q*f/D)**2
        # rest m >= M: D >= s/2 and s >= q^2+Q^2 >= q^2
        q=p-arb(1)/2+2*M; k=up(2*Q*e*2)/ (q*q) + up(4*Q*f); S+=k*k*(1/q**4+1/(6*(q-0)**3)*1)       # sum 1/q^4 (step 2) <= first + int/2
    # n >= M: nu <= 1/2+(c/2+3/8+bb*(c+1))/(c+1)^2 <= 1.5+bb, lam >= Q^2/2;  |R| <= (4e+8(1.5+bb))... /(Q s) ; sum over m of 1/s^2 <= 1/Q^4 + pi/(8 Q^3)
    Q=p+arb(1)/2+2*M; k=up(4*e+2*2*4*(arb(3)/2+bb)); S+=k*k*(1/Q**2)*(1/Q**4+PI/(8*Q**3))*(1+Q/2)
    return nB,S.sqrt()
if __name__=='__main__':
    p1,p2,st=[fmpq(*[int(v) for v in (x.split('/')+['1'])[:2]]) for x in sys.argv[1:4]]; t0=time.time(); p=p1; ok=True; worst=0; out=[]
    while p<p2:
        r=min(p+st,p2); nB,nR=bound(hull(arb(p),arb(r))); x=up(nB*nR); good=bool(x<1); ok&=good; worst=max(worst,float(x)); out.append([float(arb(p)),float(arb(r)),float(up(nB)),float(up(nR)),float(x)]); p=r
        if not good or len(out)%20==1: print('p in [%.4f,%.4f]: |B| <= %.4f |R| <= %.4f product <= %.4f %s'%(*out[-1],'' if good else 'NOT < 1'),flush=True)
        if time.time()-t0>400: print('time'); break
    print('covered up to',float(arb(p)),'all < 1:',ok,'largest product %.4f'%worst,'largest inverse of K <= %.3f'%max(b/(1-x) if x<1 else 1e9 for _,_,b,_,x in out),'%.0f s'%(time.time()-t0)); json.dump(out,open('allp_%s.json'%(sys.argv[1].replace('/','_')),'w'))
