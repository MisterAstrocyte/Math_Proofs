"""check_derivative.py: tests of Lemma "The derivative of a block" with exact fractions (the proof does not rest on them).
 1. difference of the Casimir numbers along a walk = 2U(D+l+U-1)+2W(om+W-1) >= 2m(om+max(0,m/2-1)),  om = D-l-2nu, m = U+W
 2. the recursion for a_nj against the closed form of the blocks in the plane
 3. a_nj >= 0 and |d a_nj/dD| <= bound * a_nj  for d = 2, 3, 4 and n <= 24
usage: python check_derivative.py      (about 2 seconds)"""
from fractions import Fraction as F
import random
class Du:
    """number and its derivative in the dimension D"""
    __slots__=('v','d')
    def __init__(o,v,d=0): o.v=F(v); o.d=F(d)
    @staticmethod
    def of(x): return x if isinstance(x,Du) else Du(x)
    def __add__(a,b): b=Du.of(b); return Du(a.v+b.v,a.d+b.d)
    __radd__=__add__
    def __sub__(a,b): b=Du.of(b); return Du(a.v-b.v,a.d-b.d)
    def __mul__(a,b): b=Du.of(b); return Du(a.v*b.v,a.v*b.d+a.d*b.v)
    __rmul__=__mul__
    def __truediv__(a,b): b=Du.of(b); return Du(a.v/b.v,(a.d*b.v-a.v*b.d)/b.v**2)
def C(D,j,d): return D*(D-d)+j*(j+d-2)
def b(j,nu): return F(1) if (j==0 and nu==0) else F(j+2*nu)/(2*(j+nu))
def c(j,nu): return F(0) if j==0 else F(j)/(2*(j+nu))
def coef(D,l,d,N):
    nu=F(d-2,2); a=[{l:Du(1)}]
    for n in range(1,N+1):
        out={}
        for j,x in a[-1].items():
            E=D+(n-1)
            out[j+1]=out.get(j+1,Du(0))+(E+j)*(E+j)*b(j,nu)*x
            if j>0: out[j-1]=out.get(j-1,Du(0))+(E-j-2*nu)*(E-j-2*nu)*c(j,nu)*x
        a.append({j:x/(C(D+n,j,d)-C(D,l,d)) for j,x in out.items()})
    return a
random.seed(5); bad=0
for _ in range(2000):
    d=random.choice([2,3,4,5]); nu=F(d-2,2); l=random.randint(0,30); om=F(random.randint(1,300),50); D=l+2*nu+om
    U=random.randint(0,30); W=random.randint(0,30); m=U+W; j=l+U-W; x=2*U*(D+l+U-1)+2*W*(om+W-1)
    if C(D+m,j,d)-C(D,l,d)!=x or x<2*m*(om+max(F(0),F(m,2)-1)): bad+=1
print('1. difference of the Casimir numbers and its lower bound: wrong in',bad,'of 2000 cases')
def poch(a,n):
    r=F(1)
    for i in range(n): r*=a+i
    return r
k=lambda h,n: poch(h,n)**2/(poch(2*h,n)*poch(F(1),n))
def plane(D,l,N):
    a=coef(Du(D,1),l,2,N); rec={}; ex={}
    for n in range(N+1):
        for j,x in a[n].items():
            p=(n-j+l)//2
            for e in ((p+j,p),(p,p+j)): rec[e]=rec.get(e,F(0))+x.v/2
    for i in range(N+1):
        for q in range(N+1-i):
            for e in ((l+i,q),(q,l+i)): ex[e]=ex.get(e,F(0))+k(F(D+l)/2,i)*k(F(D-l)/2,q)/2
    return sum(rec.get(e,0)!=ex.get(e,0) for e in set(rec)|set(ex)),len(ex)
print('2. plane: coefficients that differ, coefficients compared:',plane(F(17,5),2,9),plane(F(33,7),4,8),plane(F(3,2),0,10))
def bound(om,Dl,n): return sum(2/(om+2*i)+2/(Dl+2*i) for i in range(n))+sum(1/(om+max(0,m/2-1)) for m in range(1,n+1))
for d in (2,3,4):
    worst=0; neg=0; N=0
    for l in (0,2,6,12):
        for om in (F(1,25),F(3,10),F(1),F(5),F(20)):
            D=l+d-2+om; a=coef(Du(D,1),l,d,24)
            for n in range(1,25):
                for j,x in a[n].items():
                    N+=1; neg+=(x.v<0) or (x.v==0 and x.d!=0)
                    if x.v>0: worst=max(worst,abs(float(x.d/x.v))/bound(float(om),float(D+l),n))
    print('3. d =',d,': coefficients',N,' negative',neg,' largest |a\'|/(bound*a) %.4f'%worst)
