"""checks_theorem1.py: tests of Theorem 1 (order 3) with numbers.  Nothing here is needed for the proof.
 crossing; Theorem 1(b) against the finite sums a_n, n <= 9, at random points; polynomial identities with fractions; the formulas for C, p_j, CSC; the dual pair; the inversion formula.
usage: python checks_theorem1.py [number of random points, default 1500]      (about 1.5 minutes)"""
import sys, time, random
from fractions import Fraction as Fr
import mpmath as m
from mpmath import mp, mpf, mpc, gamma, rgamma, rf, sin, cos, pi, factorial, matrix, diag, quad, hyp2f1
P=lambda s,x: x**2*(4+x)*(1+x-2*s)-(x+1)*(x-4*s)*(3*x-4*s)*(4+4*s-x)
class Fam:
    def __init__(o,s,e):
        o.s=s=mpf(s); o.e=e=mpf(e); o.h=h=[mpf(0),e/2,1+2*s-e/2]
        o.p=[-sin(pi*(3*h[j]/2-s))/4/mp.fprod(sin(pi*(h[j]-h[k])/2) for k in range(3) if k!=j) for j in range(3)]
        o.rho=[mpf(2)**h[i]*mp.fprod(gamma(1+(h[i]-h[j])/2) for j in range(3) if j!=i)*rgamma(3*h[i]/2-s) for i in range(3)]
        o.X=[o.p[j]/o.p[0]*(o.rho[0]/o.rho[j])**2 for j in range(3)]; o.S=[sin(pi*(x-s))**2 for x in h]
        o.C=[[(1 if i==j else 0)-2*o.p[j]*o.rho[i]/o.rho[j] for j in range(3)] for i in range(3)]
    def F(o,i,z):
        h=o.h; s=o.s; y=z*z/(1-z); a=h[i]/2; j,k=[q for q in range(3) if q!=i]
        return z**h[i]*(1-z)**(-a)*mp.hyper([a-s,a+h[1]-s,a+h[2]-s],[1+(h[i]-h[j])/2,1+(h[i]-h[k])/2],-y/4)
    def a(o,i,n):
        h=o.h; s=o.s; ka=h[i]/2; j,k=[q for q in range(3) if q!=i]; b1=1+(h[i]-h[j])/2; b2=1+(h[i]-h[k])/2
        return sum(mpf(-1)**r*mpf(4)**(-n)*rf(ka-s,r)*rf(ka+h[1]-s,r)*rf(ka+h[2]-s,r)/(factorial(r)*rf(b1,r)*rf(b2,r))*rf(ka+r,n-r)**2/(factorial(n-r)*rf(2*ka+n+r-mpf(1)/2,n-r)) for r in range(n+1))
def main(N):
    t=time.time(); mp.dps=30; random.seed(1); w=mpf(0)
    for s,e in ((.2,.9),(.125,.6),(.3,1.4),(.45,1.8),(.7,1.9),(.125,.95)):
        f=Fam(s,e); z=mpc('0.45','0.2'); g=lambda z: sum(f.X[i]*abs(f.F(i,z))**2 for i in range(3))/abs(z)**(2*f.s); w=max(w,abs(g(z)-g(1-z)))
        z=mpf('0.62'); w=max([w]+[abs((1-z)**-f.s*f.F(i,1-z)-sum(f.C[i][j]*z**-f.s*f.F(j,z) for j in range(3))) for i in range(3)])
    print('crossing and the matrix C, largest error',m.nstr(w,2))
    bad=0; neg=0
    for _ in range(N):
        s=mpf(random.uniform(.003,.999)); lo,hi=2*s,min(mpf(2),(8*s+2)/3); e=lo+(hi-lo)*mpf(random.random()); f=Fam(s,e); real=all(f.a(i,n)>=0 for i in range(3) for n in range(1,10)); thm=P(s,e)>=0 and P(s,2+4*s-e)>=0; bad+=(real!=thm); neg+=not real
        if e<=4*s and not real: bad+=1
    print('Theorem 1(b) against a_n, n <= 9:',N,'random points,',neg,'with a negative strength, disagreements:',bad)
    wrong=0
    for _ in range(300):
        s=Fr(random.randint(1,999),1000); L=Fr(random.randint(1,9999),1000); e=Fr(random.randint(1,2999),1000); e1=2+4*s-e; l=(4+4*s)/3; st=(8*s+2)/3; d1=lambda x:16*x**3-3*(4+30*s)*x**2+2*(-8+28*s+80*s**2)*x+64*s+16*s**2-64*s**3
        c=[P(s,Fr(2))==96*s**2*(3-2*s),P(s,l)==Fr(64,81)*(1+s)*(-14+87*s+45*s**2-2*s**3),P(s,st)==Fr(32,81)*(5+2*s)*(8*s-1)*(5*s+2)*(s+1),P(s,2-2*s)==-16*s*(6-57*s+106*s**2-47*s**3),d1(l)==Fr(32,27)*(-4+24*s+Fr(129,2)*s**2+23*s**3),
           P(s,L*s)==s**2*(8*(8*L-8-L**2)+s*(-4*L**3+28*L**2+16*L-64)+s**2*(L**3*(L-2)+L*(L-4)**2*(3*L-4))),P(s,L)==4*L**4-(4+30*s)*L**3+(-8+28*s+80*s**2)*L**2+(64*s+16*s**2-64*s**3)*L-64*s**2*(1+s),48*l**2-(24+180*s)*l-16+56*s+160*s**2==Fr(112,3)-Fr(136,3)*s+Fr(16,3)*s**2]
        def a1(i):
            h=[Fr(0),e/2,e1/2]; ka=h[i]/2; j,k=[q for q in range(3) if q!=i]; return Fr(1,4)*(ka**2/(2*ka+Fr(1,2))-(ka-s)*(ka+h[1]-s)*(ka+h[2]-s)/((1+(h[i]-h[j])/2)*(1+(h[i]-h[k])/2)))
        try: c+=[a1(0)==s*(e-2*s)*(2+2*s-e)/((4-e)*(4-e1))]+[a1(i)==P(s,x)/(32*(x+1)*(x+4)*(1+x-2*s)) for i,x in ((1,e),(2,e1))]
        except ZeroDivisionError: pass
        wrong+=not all(c)
    print('polynomial identities with fractions: wrong at',wrong,'of 300'); w=mpf(0); mp.dps=25; mono=True
    for _ in range(12):
        s=mpf(random.uniform(.03,.6)); lo,hi=2*s,min(mpf(2),(8*s+2)/3); e=lo+(hi-lo)*mpf(random.uniform(.05,.95)); f=Fam(s,e); h=f.h; C=matrix(f.C); M=C*diag(f.S)*C
        for i in range(3):
            for j in range(3):
                if i!=j: k=3-i-j; w=max(w,abs(M[i,j]-4*f.p[j]*f.rho[i]/f.rho[j]*cos(pi*(h[k]-h[i])/2)*cos(pi*(h[k]-h[j])/2)*cos(pi*(h[i]+h[j])/2)))
        g=Fam((2+8*s-3*e)/4,2+4*s-2*e); H=lambda i,z: z**-s*f.F(i,z)
        for z in (mpf('.2'),mpf('.5'),mpf('.8')): W=H(0,z)*m.diff(lambda t:H(1,t),z)-m.diff(lambda t:H(0,t),z)*H(1,z); w=max(w,abs((z*(1-z))**((h[1]+1)/2)*W/h[1]/(z**-g.s*g.F(0,z))-1))
        V=[[f.F(i,mpf(k)/40) for k in range(1,40)] for i in range(3)]; mono=mono and all(V[a][k+1]/V[b][k+1]>V[a][k]/V[b][k] for a,b in ((1,0),(2,0),(2,1)) for k in range(38))
    print('CSC formula and dual pair, largest error',m.nstr(w,2),'; the quotients grow:',mono); mp.dps=15; w=mpf(0)
    for s,e in ((.2,.9),(.125,.95),(.3,.7)):
        f=Fam(s,e)
        for i in range(3):
            for n in (1,2): b=f.h[i]+2*n; I=quad(lambda x: x**(b-2)*hyp2f1(b,b,2*b,x)*(x/(1-x))**f.s*sum(f.C[i][j]*f.S[j]*f.F(j,1-x) for j in range(3)),[0,.05,.5,.95,1]); w=max(w,abs(2*gamma(b)**4/(pi**2*gamma(2*b)*gamma(2*b-1))*I/f.a(i,n)-1))
    print('inversion formula, largest relative error',m.nstr(w,2),'   %.0fs'%(time.time()-t))
if __name__=='__main__': main(int(sys.argv[1]) if len(sys.argv)>1 else 1500)
