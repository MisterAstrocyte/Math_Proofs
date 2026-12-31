"""Repeats the numbers of the paper "Corrections to scaling in a hierarchical magnet" (V. Dang, 28 December 2026).
   python3 check.py        a few seconds: Theorems 2, 3 and 5, the constants of Lemma 8, tests, the simulated cubes
   python3 improved.py     about 3 minutes: Theorem 1 (a), the improved magnet            (last output: improved_log.txt)
   python3 amps.py         about 10 minutes: Theorem 1 (b), Table 1, the seven magnets    (last output: amps_log.txt)
Needs numpy.  Parts 1 to 4 use whole numbers and exact fractions only.  The other parts are tests in ordinary arithmetic."""
import os; os.chdir(os.path.dirname(os.path.abspath(__file__)))
import json, math, sys, time
from fractions import Fraction as Fr
import numpy as np
import spec, local, ratios
from spec import ONE, dec, fmt
t0=time.time()
def head(s): print('\n== %s   [%.0f s]'%(s,time.time()-t0),flush=True)
head('1. fixed point and spectrum: exact enclosures (norm sum (5/2)^l |x_l|)')
D=spec.load(72); spec.fixedpoint(D)
print(' even sector'); E,re=spec.spectrum(D,0,26)
print(' odd sector'); O,ro=spec.spectrum(D,1,25)
# the two exact odd eigenvalues lie in the first two odd discs
def cmp_pow2(num,den,x,r):                          # is |2^(num/den)-x|<=r ?
    return (x-r)**den<=Fr(2)**num<=(x+r)**den
assert cmp_pow2(5,6,O[0],ro[0]) and cmp_pow2(1,6,O[1],ro[1]); print(' 2^(5/6) and 2^(1/6) lie in the first two odd discs')
n=min(D.n0); assert all(E[i]-re[i]>O[i]+ro[i] and O[i]-ro[i]>E[i+1]+re[i+1] for i in range(n-1)); print(' even and odd eigenvalues alternate for the first',n-1,'pairs')
def om(x,r):                                         # -3 log2 with proved digits: compare 2^(-3 p/q) with fractions
    v=-3*math.log2(float(x)); s=v
    from fractions import Fraction as F
    # Newton in high precision with the series of ln
    def ln(y):
        k=0
        while y>F(4,3): y/=2; k+=1
        while y<F(2,3): y*=2; k-=1
        z=(y-1)/(y+1); z=F(int(z*2**200),2**200); t=z; a=F(0); j=1; z2=F(int(z*z*2**200),2**200)
        while abs(t)>F(1,2**190): a+=t/j; t=F(int(t*z2*2**200),2**200); j+=2
        return 2*a,k
    l2=ln(F(4,3))[0]*0; z=F(1,3); t=z; j=1
    while t>F(1,2**190): l2+=t/j; t/=9; j+=2
    l2*=2; a,k=ln(x); return -3*(a/l2+k)
print(' exponents y with eigenvalue 2^(y/3) (with proved errors):')
er=lambda x,r: Fr(44,10)*r/(x-r)+Fr(1,10**40)          # 3/ln 2 < 4.4
for nm,X,R0 in (('even',E,re),('odd ',O,ro)):
    for i in range(8): print('   ',nm,i,dec(-om(X[i],R0[i]),22),'+-',fmt(er(X[i],R0[i])+Fr(1,10**22)))
w=om(E[2],re[2]); print('  omega =',dec(w,24),'   nu =',dec(1/-om(E[1],re[1]),20),'   omega*nu =',dec(w/-om(E[1],re[1]),20))
# trace: sum of all eigenvalues = sum of the diagonal
tr=[sum(Fr(int(D.L[o][0][p,p]),ONE) for p in range(72)) for o in (0,1)]
print(' sum of the 72 approximate eigenvalues and of the diagonal: even',dec(sum(E),18),dec(tr[0],18),' odd',dec(sum(O),18),dec(tr[1],18))
head('2. the fixed point lies in the region of the universality paper, so it is the same one (Section 4)')
R=json.load(open('region.json')); u=1<<192; hh=[Fr(int(x),u) for x in R['hhat']]; vv=[Fr(int(x),u) for x in R['v']]; el=[Fr(int(x),u) for x in R['ell']]
f=[Fr(int(x),int(D.h[0])) for x in D.h]; g=[f[l]-(hh[l] if l<len(hh) else 0) for l in range(72)]; wl=[1,Fr(396,100),Fr(170,100),Fr(128,100),Fr(172,100),Fr(179,100),Fr(154,100),Fr(118,100)]+[1]*64
lg=sum(a*b for a,b in zip(el,g)); pg=sum(wl[l]*Fr(43,25)**l*abs(g[l]-lg*(vv[l] if l<len(vv) else 0)) for l in range(72)); print(' |l(f-h)| =',fmt(abs(lg)),'<= 4e-6 ;  |P(f-h)| =',fmt(pg),'<= 4e-4'); assert abs(lg)<Fr(39,10**7) and pg<Fr(39,10**5)
head('3. constants near the fixed point (norm sum (43/25)^l |x_l|)'); K=local.constants(D)
head('4. universal ratios'); out=ratios.main(D,K)
for nm in ('amps.json','improved.json'):
    try: A=json.load(open(nm))
    except OSError: continue
    print(' from',nm)
    if nm=='improved.json': print('  ',A)
    else:
        for k,v in A.items(): print('  ',k,': beta_c =',v[0][:34],' B =',(ratios.I(Fr(v[4])-Fr(1,10**20),Fr(v[5])+Fr(1,10**20))*out['dq2']*K.h0).show(10))
head('5. complete graph: q_n, r_n at beta_c against the formula (floating point)')
q=math.gamma(.25)**4/(8*math.pi**2)
def pred(k2,k4,k6):
    g4=-k4/(24*k2**2); g6=-k6/(720*k2**3); t=g6*g4**-1.5; return q,3*q,-math.sqrt(q)*((3-1.25*q)*t+4*(3-q)*math.sqrt(g4)),-math.sqrt(q)*(2.25*t+12*q*math.sqrt(g4))
def exact(n,p):                                      # spins 0,+-1, P(+-1)=p ; p=1: +-1 only
    lf=np.array([math.lgamma(i+1) for i in range(n+1)]); L=np.full(n+1,-np.inf)
    for s in range(n+1):
        k=np.arange(0,(n-s)//2+1); z=n-2*k-s
        if p==1: k=k[z==0]; z=z[z==0]
        if len(k): 
            e=lf[n]-lf[k]-lf[k+s]-lf[z]+(2*k+s)*math.log(p/2)+(z*math.log(1-p) if p<1 else 0); m=e.max(); L[s]=m+math.log(np.exp(e-m).sum())
    S=np.arange(n+1.); L+=S*S/(2*n*p); w=np.exp(L-L.max()); w[0]/=2; A=[(w*S**(2*j)).sum()/w.sum() for j in range(4)]; return A[2]/A[1]**2,A[3]/A[1]**3
for p in (1,.6,.4):
    P=pred(p,p-3*p*p,p-15*p*p+30*p**3); v={}
    for n in (400,1600,6400): a=exact(n,p); v[n]=[(a[i]-P[i])*math.sqrt(n) for i in (0,1)]
    print('  P(+-1)=%.1f: formula %.5f %.5f ; from n=1600 and 6400, extrapolated: %.5f %.5f'%(p,P[2],P[3],*[2*v[6400][i]-v[1600][i] for i in (0,1)]))
print('  q* = %.10f, determinant -15q^2+45q-27 = %.6f'%(q,-15*q*q+45*q-27))
head('6. orbits of the magnet +-1: the direction of the correction, from the exact doubling map')
from orbit import Orb
o=Orb(60,500); h=o.start([1],[1],Fr('1.1790301704462697325118740973671712022536'))
As,Cs=(float((out[x].a+out[x].b)/2) for x in 'ac')
for n in range(1,101):
    h=o.step(h)
    if n in (20,40,60,80): 
        x=[Fr(int(t),o.ONE) for t in h[:4]]; Q=2*x[2]/x[1]**2; Rr=6*x[3]/x[1]**3; a=(3-Q)/6; c=(Rr-15*Q+30)/120
        A0=(out['a'].a+out['a'].b)/2; C0=(out['c'].a+out['c'].b)/2; print('  level',n,': a-a* =',fmt(a-A0),' (c-c*)/(a-a*) =',dec((c-C0)/(a-A0),12))
print('  three magnets, |q_n - q*| after 10, 20, 30, 40 doublings, and the last factor per doubling (Figure 1a)')
QS=(out['q'].a+out['q'].b)/2; o2=Orb(60,400)
for nm,a,w,b in (('1,-1',[1],[1],'1.179030170446269732511874097367171202253686'),('1,0 (x8),-1',[1,0],[1,4],'2.703379641900018418832049772351802501620164'),('improved',[1,0],[1,Fr('3.068726297552424309750029337625')],'2.473913727197670512550505337020')):
    h=o2.start(a,w,Fr(b)); d=[]
    for n in range(40): h=o2.step(h); d.append(Fr(2*int(h[2])*int(h[0]),int(h[1])**2)-QS)
    print('   %-12s'%nm,[fmt(d[n-1]) for n in (10,20,30,40)],dec(d[39]/d[38],8))
from decimal import Decimal as De, getcontext
getcontext().prec=40; G=[De(x) for x in ('3.06872629755242420975','3.06872629755242440975')]
print('  improved magnet: share of atoms with a spin 1/(1+g*) =',str(1/(1+G[0]))[:18],' D* = ln 2g* between',str((2*G[0]).ln())[:20],'and',str((2*G[1]).ln())[:20])
head('7. test of the enclosures: 8 atoms with the spins 1,0,-1, all 6561 states counted directly (floating point)')
import itertools
from orbcert import Cert
C=Cert(D,K); b,g=2.4739137271976705,3.0687262975524243; k0=2**(-5/3)
def en(s):
    if len(s)==1: return 0.,s[0],(g if s[0]==0 else .5),0
    m=len(s)//2; a=en(s[:m]); c=en(s[m:]); n=a[3]+1; t=a[1]+c[1]; return a[0]+c[0]+k0**n*t*t/2,t,a[2]*c[2],n
Z={}
for s in itertools.product((-1,0,1),repeat=8): e,t,w,_=en(s); Z[t]=Z.get(t,0)+w*math.exp(b*e)
z=sum(Z.values()); x=C.start([1,0],[1,Fr(g)],Fr(b))
for i in range(3): x=C.step(x)
lo,hi,_=C.hull(x,x); h8=[sum(w*(b*k0**3*t*t/2)**l for t,w in Z.items())/z/math.factorial(l) for l in range(7)]; dv=max(abs(h8[l]/float(Fr(int(lo[l]),C.ONE))-1) for l in range(7)); print('  h_0..h_6 agree up to',fmt(dv)); assert dv<1e-12
head('8. simulated cubes at K_c (measured)')
def ac(m): q=m[1]/m[0]**2; r=m[2]/m[0]**3; return np.array([(3-q)/6,(r-15*q+30)/120])
star=np.array([(3-1.6036)/6,(3.1053-15*1.6036+30)/120])
for L in (8,12,16,24,32):
    x=np.loadtxt('cubes_%02d.txt'%L)[:,3:6]; n=len(x); t=x.sum(0); e=ac(t/n); j=np.array([ac((t-y)/(n-1)) for y in x]); C=(n-1)/n*(j-j.mean(0)).T@(j-j.mean(0)); d=e-star; g=d[1]/d[0]; z=np.array([-g,1])
    print('  L=%2d  a=%.5f(%.5f) c=%.5f(%.5f)   (c-c*)/(a-a*) = %.4f(%.4f)'%(L,e[0],C[0,0]**.5,e[1],C[1,1]**.5,g,(z@C@z)**.5/abs(d[0])))
print('\nall checks passed   [%.0f s]'%(time.time()-t0))
