"""corner.py: two small computer facts for Theorem "strip below the street".
 1. exact fractions: a_1^(2), a_1^(3) of the order 4 family at the magnet (s = 1/8, e = e_3 = 1) and their first derivatives in sigma = s-1/8 and d = street-e, with e_3 = street+sigma.
 2. ball arithmetic: X_j = C_1j/C_j1 > 0 at (s,e,e_3) = (0.14, 1, 1.2), and the symmetry X_i C_ij = X_j C_ji there.
usage: python corner.py        (about one second)"""
import os as _os, sys as _sys; _sys.path.insert(0,_os.path.dirname(_os.path.abspath(__file__)))   # the modules lie next to this file
from fractions import Fraction as Fr
from flint import arb, arb_mat
from street4 import Point, bound_tail, taylor, RHO
class Dual:
    """number + first derivatives in (sigma, d), all fractions"""
    def __init__(o,v,g=(0,0)): o.v=Fr(v); o.g=tuple(Fr(x) for x in g)
    @staticmethod
    def of(x): return x if isinstance(x,Dual) else Dual(x)
    def __add__(a,b): b=Dual.of(b); return Dual(a.v+b.v,[x+y for x,y in zip(a.g,b.g)])
    __radd__=__add__
    def __neg__(a): return Dual(-a.v,[-x for x in a.g])
    def __sub__(a,b): return a+(-Dual.of(b))
    def __rsub__(a,b): return Dual.of(b)-a
    def __mul__(a,b): b=Dual.of(b); return Dual(a.v*b.v,[a.v*y+b.v*x for x,y in zip(a.g,b.g)])
    __rmul__=__mul__
    def inv(a): return Dual(1/a.v,[-x/a.v**2 for x in a.g])
    def __truediv__(a,b): return a*Dual.of(b).inv()
def esym(v):
    p=[Dual(1)]
    for x in v: p=[(p[i] if i<len(p) else Dual(0))+(x*p[i-1] if i>0 else Dual(0)) for i in range(len(p)+1)]
    return p
def first(s,h2,h3,i):
    """a_1^(i+1) of the order 4 family"""
    h=[Dual(0),h2,h3,2+Fr(8,3)*s-h2-h3]; al=[(x-s)/2 for x in h]; be=[s/6+Fr(j,3) for j in range(4)]; A=esym(al); B=esym(be)
    q3=A[1]-B[1]; q2=Fr(3,4)-A[2]-B[2]; q1=Fr(3,4)-Fr(3,4)*B[1]+Fr(1,2)*(q2+2*B[2])+A[3]-B[3]; x=-1*be[0]; q0=-1*(-2*x*x*x*x+q3*x*x*x+q2*x*x+q1*x)
    a=al[i]; Q1=-2*a*a*a*a+q3*a*a*a+q2*a*a+q1*a+q0; P=Dual(1)
    for b in al: P=P*(a+1-b)
    ka=h[i]/2; return s-Fr(3,2)*h[i]-Fr(27,4)*Q1/P+ka*ka/(4*(2*ka+Fr(1,2)))
def balls(s,e,e3,N=80):
    o=Point(s,e/2,e3/2,N=N,conf=False); assert bound_tail(o,[x/2 for x in o.h],False); k=arb(0)
    for F in o.f:
        for m in (N-1,N): k=k.max(abs(F[m])*RHO**m)
    o.K=arb(k.abs_upper()); E=arb_mat([[x for x in r] for r in taylor(o)]); D=arb_mat([[(-1)**m*E[i,m] for m in range(4)] for i in range(4)]); return E.transpose().solve(D.transpose()).transpose()
if __name__=='__main__':
    s=Dual(Fr(1,8),(1,0)); d=Dual(0,(0,1)); st=(8*s+2)/3; h2=(st-d)/2; h3=(st+(s-Fr(1,8)))/2
    for i,w in ((1,(Fr(7,80),Fr(3,896))),(2,(Fr(377,4480),Fr(0)))):
        r=first(s,h2,h3,i); print('a_1^(%d) at the magnet:'%(i+1),r.v,' derivatives in sigma and d:',r.g[0],r.g[1]); assert r.v==0 and r.g==w
    print('a_1^(1) =',first(s,h2,h3,0).v,'  a_1^(4) =',first(s,h2,h3,3).v)
    C=balls(arb('0.14'),arb(1),arb('1.2')); X=[C[0,j]/C[j,0] for j in range(4)]; assert all(x>0 for x in X)
    print('X_j at (0.14; 1, 1.2):',[x.str(8) for x in X]); print('symmetry X_i C_ij - X_j C_ji:',[(X[i]*C[i,j]-X[j]*C[j,i]).str(3) for i in range(1,4) for j in range(i+1,4)])
