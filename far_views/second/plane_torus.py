# Periodic squares L x L in the plane, exact partition function (Kaufman 1949): skewness of the energy and second derivative of the effective coupling J_b = artanh u.
from mpmath import mp, mpf, cosh, sinh, tanh, log, acosh, cos, pi, asinh
mp.dps=50
def logZ(K,n):
    a=cosh(2*K)**2/sinh(2*K); g=lambda l: (2*K+log(tanh(K))) if l==0 else acosh(a-cos(l*pi/n)); P=[mpf(1)]*4
    for r in range(n):
        x=n*g(2*r+1)/2; y=n*g(2*r)/2; P[0]*=2*cosh(x); P[1]*=2*sinh(x); P[2]*=2*cosh(y); P[3]*=2*sinh(y)
    return log(sum(P)/2)+mpf(n*n)/2*log(2*sinh(2*K))
Kc=asinh(1)/2
def ders(K,n):
    h=mpf(10)**-10; f=[logZ(K+j*h,n) for j in (-2,-1,0,1,2)]; d1=(f[3]-f[1])/(2*h); d2=(f[3]-2*f[2]+f[1])/h**2; d3=(f[4]-2*f[3]+2*f[1]-f[0])/(2*h**3); N=2*n*n
    u=d1/N; up=d2/N; upp=d3/N; return u,d2,d3/d2**mpf(1.5),(upp+2*u*up**2/(1-u**2))/(1-u**2)
for n in (4,8,16,32,64):
    u,V,sk,J2=ders(Kc,n); q=[ders(Kc*mpf(j)/40,n)[2] for j in range(4,41)]
    print('L',n,'at beta_c: Var/L^2',mp.nstr(V/n**2,6),'skewness',mp.nstr(sk,5),"J_b''",mp.nstr(J2,6),' smallest skewness for 0.1 <= beta/beta_c <= 1:',mp.nstr(min(q),5))
