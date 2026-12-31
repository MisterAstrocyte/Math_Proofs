"""check_cor.py: a solution of Corollary 2 in numbers: p = 1.2 (s = .6), new field e = 1.5 with strength g = 0.5 a(e); one heavy field per interval of length 2, all of them moved.  Test of the crossing equation with the blocks alone."""
import numpy as np
from mpmath import mp, mpf, hyp2f1, gamma, loggamma, exp, log
from rung import rm, columns
mp.dps=30
p,e,g=1.2,1.5,.5; Nf=150; n=np.arange(Nf); D0=p+1+2*n; x=np.zeros(Nf); y=np.zeros(Nf); M=2*Nf-1; m=np.arange(M+1); re=rm(p,e,M)[0]
for it in range(30):
    R,R1=columns(p,D0+y,M); F=1-(-1.)**m+g*re+R@(2*(1+x)); d=np.linalg.solve(np.hstack([2*R,2*R1*(1+x)]),-F); x+=d[:Nf]; y+=d[Nf:]
    if abs(d).max()<1e-13: break
print('Newton steps',it+1,'largest rung left %.1e'%abs(F).max()); print('first fields',np.round(D0[:6]+y[:6],6),'strengths / a(D)',np.round(2*(1+x[:6]),6)); print('(n+1)^2 y_n for n = 5, 10, 20, 40, 80:',[round(float((k+1)**2*y[k]),4) for k in (5,10,20,40,80)],'  (n+1)^2 x_n:',[round(float((k+1)**2*x[k]),4) for k in (5,10,20,40,80)])
pp,ee=mpf('1.2'),mpf('1.5')
def a(D): return exp(2*loggamma(D)+loggamma(D+pp-1)-2*loggamma(pp)-loggamma(2*D-1)-loggamma(D-pp+1))
def G(D,z): rho=z/(1+mp.sqrt(1-z))**2; return (4*rho)**D*hyp2f1(mpf(1)/2,D,D+mpf(1)/2,rho**2)
def FF(z): z=mpf(z); return z**-pp*(1+g*a(ee)*G(ee,z)+sum(2*(1+mpf(x[k]))*a(mpf(D0[k]+y[k]))*G(mpf(D0[k]+y[k]),z) for k in range(Nf)))
for z in (.2,.3,.4): A,B=FF(z),FF(1-mpf(z)); print('z=%.1f: z^-p F = %s, at 1-z %s, difference %.1e'%(z,mp.nstr(A,12),mp.nstr(B,12),float(A-B)))
# M for errors with bad signs: row sums of the explicit inverse
