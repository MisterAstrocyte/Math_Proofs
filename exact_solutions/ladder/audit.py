"""audit.py: tests with ordinary numbers of every inequality used in prove.py (a counterexample would end the proof)."""
import os; HERE=os.path.dirname(os.path.abspath(__file__))
import numpy as np, mpmath as mp, sys, json
sys.path.insert(0,HERE); import num, prove as pr
from prove import arb, fmpq
rng=np.random.default_rng(1)
# (a) recursion against the integral
mp.mp.dps=20; w=0
Q=lambda nu,x: mp.sqrt(mp.pi)*mp.gamma(nu+1)/(mp.gamma(nu+mp.mpf(3)/2)*(2*x)**(nu+1))*mp.hyp2f1((nu+1)/2,(nu+2)/2,nu+mp.mpf(3)/2,1/x**2)
for nu in (.5,1.154,3.03):
    I=num.Itab(nu,7)[:,0]
    for m in (0,1,2,5,7): v=mp.quad(lambda z: mp.legendre(m,2*z-1)*Q(mp.mpf(nu),2/z-1)/z,[0,.05,.2,.5,.8,.95,.999,1]); w=max(w,abs(v-I[m]))
print('(a) I_m: recursion - integral, largest difference %.1e'%w)
# (b) |I_m - 1/(2D)| <= 1/(4 lam D),  |I'| <= t1/D, |I''| <= t2/D
nus=np.r_[.05,.1,.2,.366,.5,.7,1,1.15,1.5,2,3,5,10,30,79.]; K=400; m=np.arange(K+1.)[:,None]; lam=nus*(nus+1); D=m*(m+1)+lam+1; I=num.Itab(nus,K,extra=3000); h=1e-3; Ip=num.Itab(nus+h,K,extra=3000); Im=num.Itab(nus-h,K,extra=3000); t0=(1+1/(2*lam))/2; t1=(2*nus+1)*t0/lam; t2=(4*(2*nus+1)*t1+4*t0)/(2*lam)
print('(b) largest |I-1/(2D)| 4 lam D = %.4f (must be <= 1);  |I\'| D/t1 = %.4f;  |I\'\'| D/t2 = %.4f'%(np.abs((I-1/(2*D))*4*lam*D).max(),np.abs((Ip-Im)/(2*h)*D/t1).max(),np.abs((Ip-2*I+Im)/h**2*D/t2).max()))
# source term
x=rng.uniform(0,1,(2000,2)); mm=np.floor(np.exp(rng.uniform(0,8,2000)))-1; la=np.exp(rng.uniform(-3,8,2000)); q=mm+.5; c=la+.75; Dm=lambda k:(q+k)**2+c; s=1-(mm*(mm+1)+1+2*la)/(2*Dm(0))-.5*((mm+1)**3/Dm(1)+mm**3/Dm(-1))/(2*mm+1); f=((2*la+1)*q*q+la/2+.75)/(Dm(-1)*Dm(0)*Dm(1))
print('    source: formula - direct %.1e, smallest s %.1e, largest s D = %.4f (must be <= 0.5)'%(np.abs(s-f).max(),s.min(),(s*Dm(0)).max()))
# (c) barrier constants
n1=79; q0=n1+.5
for nu in (.2,.5,1.1542605,3.0275923,5.011231):
    I_,_=pr.Iball(arb(nu),n1,2000); C=float(pr.tail_V(arb(nu),I_,n1)); b_=min(2.5,2+nu); J=num.Itab(nu,2000,extra=6000)[:,0]; k=np.arange(2001.); V=np.abs(J-1/(2*(k*(k+1)+nu*(nu+1)+1))); print('(c) nu %.3f: bound for 2 X_n |V_n|, n >= 81: %.3e, largest value for 81 <= n <= 2000: %.3e'%(nu,C,(2*V*k*(k+1))[81:].max()))
# (d) tail sums with random members of the set X
d=json.load(open(HERE+'/proof_e1.5_g0.5.json')); c=d['c']; rg=d['rho_g']; rp=d['rho_P']; cp=c+rg; n2=81; X2=n2*(n2+1); Pmax=2+rp/np.sqrt(X2); gmax=cp/X2; k=np.arange(n2,40001,2.); X=k*(k+1)
E3=Pmax*cp**2*(1/(1-gmax/2))*(n2+4.01)/(n2+1)/(2*(n2-1)); f1=(1+2*np.log(n2)-np.log(2*(n2-1)))/(2*n2)/(1-gmax/2); f2=(np.log(1+n2/2)+.5773)/(4*n2); f3=1.001/(4*(n2-1)); far=2*Pmax*cp*(f1+f2+f3); a=b=0
for t in range(60):
    g=(c+rg*rng.choice([-1,1],len(k)))/X; P=2+rp/np.sqrt(X)*rng.choice([-1,1],len(k)); nu=k+g; l=nu*(nu+1); C4=4/np.pi**2*np.sin(np.pi*g/2)**2; S=np.sin(np.pi*g)/np.pi
    for n in list(range(81,140,2))+[201,301,501,1001,3001]:
        o=k!=n; Xn=n*(n+1); th=rng.uniform(-1,1,len(k))/(2*l); I2=(1+th)/(l+Xn+1); A=1/(l-Xn)
        a=max(a,Xn*np.abs((P*(2*nu+1)*C4*(A-I2))[o]).sum()); b=max(b,np.sqrt(Xn)*np.abs((P*(2*nu+1)*S*(A+I2))[o]).sum())
print('(d) coupling of the tail with itself: Phi %.3e <= bound %.3e;  Psi %.4f <= bound %.4f'%(a,E3,b,far))
