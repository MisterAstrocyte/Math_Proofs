"""Constants of the low-temperature theorem. numpy only."""
import numpy as np, math, os
from moments import CN, c_values, HERE
C={}
for l in open(os.path.join(HERE,'data/contours.txt')):
    p=l.split()
    if p[0]=='area': C[int(p[1])]=int(p[3])
kap={b:b*n/3 for b,n in C.items()}                 # contours through one given plaquette
# p1: 3 p1 + p1^3/(1-p1^2) = 1
lo,hi=0.3,0.333
for _ in range(100):
    m=(lo+hi)/2
    if 3*m+m**3/(1-m*m)>1: hi=m
    else: lo=m
p1=lo; q=p1*p1; G=1/(p1*(1-q)); A=p1/(1-q)
def total(v,B=24):                                   # sum over contours through a plaquette of v^area
    s=sum(k*v**b for b,k in kap.items() if b<=B); r=G*v
    return s+A*r**(B+2)/(1-r*r)
def umax():
    best=(0,0)
    for a in np.arange(0.005,0.2,0.0005):
        lo,hi=0.05,0.28
        for _ in range(60):
            m=(lo+hi)/2
            if 4*total(m*math.exp(a))<=a: lo=m
            else: hi=m
        best=max(best,(lo,a))
    return best
if __name__=='__main__':
    print('p1',p1,'G',G,'A',A); print('kappa',kap,'bound',{b:round(A*G**b) for b in kap})
    print('u1,a',umax(),'K',-math.log(umax()[0])/2)
    u1,a=0.227,0.04; print('4 S(u1 e^a) =',4*total(u1*math.exp(a)),'<= a =',a, 'K1=',-math.log(u1)/2)
    for K in (0.75,0.8,0.9,1.0,1.2):
        u=math.exp(-2*K); e=(3/38)*(a/4)*(u/u1)**38
        print('K',K,'u',round(u,4),'eps_13',e,'2x^3',2*u**6,'c1..3',c_values(K)[1:4])
        for L in (4,6,8,10,16,32):
            N=L**3; eta=3*a*N/(8*L)*(u/u1)**(4*L); r=G*u*math.exp(a); E=3*N/(4*L)*A*r**(4*L)/(1-r)
            print('   L',L,'total error of N Phi: %.3g'%(2*eta+math.pi*math.expm1(E)),'E %.3g'%E)
