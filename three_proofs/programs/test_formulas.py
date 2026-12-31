"""test_formulas.py: high precision checks of two formulas in the proof of the walker theorem:  the operator T on blocks, and the constant J = sigma/a(D)"""
import mpmath as mp
G=lambda D,z: z**D*mp.hyp2f1(D,D,2*D,z)
def T(F,p,z):
    """z^p (Casimir operator written in 1-z) z^-p applied to F, by numerical differentiation"""
    g=lambda t: t**p*(1-t)**(-p)*F(1-t); t=1-z; return z**p*(1-z)**(-p)*(t**2*(1-t)*mp.diff(g,t,2)-t**2*mp.diff(g,t,1))
def a(D,p): return mp.gamma(D)**2*mp.gamma(D+p-1)/(mp.gamma(p)**2*mp.gamma(2*D-1)*mp.gamma(D-p+1))
if __name__=='__main__':
    mp.mp.dps=30; w=0
    for p,D in (('1.3','2.7'),('2','3.1'),('1.1','1.1'),('1.6','4.6')):
        p,D=mp.mpf(p),mp.mpf(D); z=mp.mpf('0.23'); l=T(lambda y:G(D,y),p,z); r=(D-p)**2*G(D-1,z)+(p*p/2-p-D*(D-1)/2)*G(D,z)+D*D*(D-1+p)**2/(4*(4*D*D-1))*G(D+1,z); w=max(w,abs(l/r-1)); print('operator T: p',p,'D',D,mp.nstr(l,18),mp.nstr(r,18))
    print('largest relative difference',mp.nstr(w,2)); mp.mp.dps=20; w=0
    for p,D in (('1.3','2.7'),('1','2.4'),('1.6','2.45')):
        p,D=mp.mpf(p),mp.mpf(D)
        for z in (mp.mpf('0.4'),mp.mpf('3.7')):
            s=mp.sin(mp.pi*(D-p))/mp.pi; I=lambda k: mp.quad(lambda x: x**(D-p)*mp.hyp2f1(D,D,2*D,-x)/(x+z)**k,[0,1,10,1000,mp.inf]); A,A1,A2=-s*I(1),s*I(2),-2*s*I(3)
            J=z*z*(1-z)*A2+(2*p*z*(1-z)-z*z)*A1+(p*(p-1)*(1-z)-p*z)*A-D*(D-1)*A; r=(2*D-1)*s/a(D,p); w=max(w,abs(J/r-1)); print('constant J: p',p,'D',D,'z',mp.nstr(z,3),mp.nstr(J,14),mp.nstr(r,14))
    print('largest relative difference',mp.nstr(w,2))
