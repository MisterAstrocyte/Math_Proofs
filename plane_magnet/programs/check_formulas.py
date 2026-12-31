"""check_formulas.py: tests of the formulas used in the proof (mpmath, 30 digits; exact fractions for the ranks)."""
import os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import mpmath as mp, random
from flint import fmpq,fmpq_poly,fmpq_mat
from gram import Module,X,zero,parts
mp.mp.dps=30; random.seed(5)
w=lambda z: mp.sqrt(1-z); f1=lambda z: mp.sqrt((1+w(z))/2); f2=lambda z: mp.sqrt(2*(1-w(z)))
F1=lambda z: (1-z)**(-mp.mpf(1)/8)*f1(z); F2=lambda z: (1-z)**(-mp.mpf(1)/8)*f2(z); F4=lambda z: 1+z*z/(1-z)
# 1. null vector equation  a d1^2 W = sum_j [h/(zj-z1)^2 + 1/(z1-zj) dj] W ,  a = 3/(2(2h+1)),  W=(z12 z34)^(-2h) F(z)
def bpz(F,h,h2=None):
    h2=h if h2 is None else h2; a=mp.mpf(3)/(2*(2*h+1)); p=[mp.mpf('4.1'),mp.mpf('3.3'),mp.mpf('1.9'),mp.mpf('0.4')]     # z=z12 z34/(z13 z24) in (0,1)
    def W(z1,z2,z3,z4): return (z1-z2)**(-2*h)*(z3-z4)**(-2*h2)*F((z1-z2)*(z3-z4)/((z1-z3)*(z2-z4)))
    H=[h,h,h2,h2]; l=a*mp.diff(lambda t: W(t,*p[1:]),p[0],2); r=mp.mpf(0)
    for j in (1,2,3): r+=H[j]/(p[j]-p[0])**2*W(*p)+mp.diff(lambda t: W(*[t if i==j else p[i] for i in range(4)]),p[j])/(p[0]-p[j])
    return abs(l-r)/abs(l)
def at(G,x): return fmpq_mat([[p(x) for p in r] for r in G])
def signs(A):      # numbers of positive, negative, zero squares (exact congruence)
    n=A.nrows(); A=[[A[i,j] for j in range(n)] for i in range(n)]; p=q=0; idx=list(range(n))
    while idx:
        k=next((i for i in idx if A[i][i]!=0),None)
        if k is None:
            t=next(((i,j) for i in idx for j in idx if i<j and A[i][j]!=0),None)
            if t is None: break
            i,j=t
            for c in range(n): A[i][c]+=A[j][c]
            for c in range(n): A[c][i]+=A[c][j]
            k=i
        d=A[k][k]; p+=d>0; q+=d<0; idx.remove(k)
        for i in idx:
            f=A[i][k]/d
            for c in range(n): A[i][c]-=f*A[k][c]
        for i in idx: A[k][i]=fmpq(0)
    return p,q,len(idx)
if __name__=='__main__':
    print('1. null vector equation: F1 %s  F2 %s  (h=1/16);  F4 %s (h=1/2);  <sigma sigma eps eps>: F3 %s (h=1/16)'%tuple(mp.nstr(v,3) for v in (bpz(F1,mp.mpf(1)/16),bpz(F2,mp.mpf(1)/16),bpz(F4,mp.mpf(1)/2),bpz(lambda z:(1-z/2)/mp.sqrt(1-z),mp.mpf(1)/16,mp.mpf(1)/2))))
    # 2. crossing matrix
    m=0
    for i in range(20):
        z=mp.mpf(random.random()); m=max(m,abs(f1(1-z)-(f1(z)+f2(z)/2)/mp.sqrt(2)),abs(f2(1-z)-mp.sqrt(2)*(f1(z)-f2(z)/2)),abs(f2(z)*f1(z)-mp.sqrt(z)))
    print('2. f(1-z)=M f(z), f1 f2 = sqrt z: largest error',mp.nstr(m,3))
    # 3. full plane formula (1.6) of Chelkak, Hongler, Izyurov for n=4 against |x12 x34|^(-1/4) G
    import itertools
    m=0
    for i in range(20):
        a=[mp.mpc(random.uniform(-1,1),random.uniform(-1,1)) for _ in range(4)]; S=mp.mpf(0)
        for mu in itertools.product((1,-1),repeat=4):
            if sum(mu)==0: S+=mp.fprod(abs(a[k]-a[l])**(mp.mpf(mu[k]*mu[l])/2) for k in range(4) for l in range(k+1,4))
        lhs=mp.sqrt(S/4); z=(a[0]-a[1])*(a[2]-a[3])/((a[0]-a[2])*(a[1]-a[3])); W=mp.sqrt(1-z); G=(abs(1+W)+abs(1-W))/(2*abs(1-z)**(mp.mpf(1)/4)); rhs=abs((a[0]-a[1])*(a[2]-a[3]))**(-mp.mpf(1)/4)*G; m=max(m,abs(lhs-rhs)/rhs)
    print('3. formula (1.6) for four spins = our function: largest relative error at 20 random places',mp.nstr(m,3))
    # 4. G against hypergeometric form with x=3/4
    x=mp.mpf(3)/4; y=lambda z:z*z/(1-z); m=0
    for z in (mp.mpf('.2'),mp.mpf('.55'),mp.mpf('.8')):
        m=max(m,abs(F1(z)-mp.hyp2f1(x/2,1-3*x/2,mp.mpf(3)/2-x,-y(z)/4)),abs(F2(z)-y(z)**(x-mp.mpf(1)/2)*mp.hyp2f1((1-x)/2,(3*x-1)/2,x+mp.mpf(1)/2,-y(z)/4)))
    print('4. F1, F2 = 2F1 forms of Theorem 13 at x=3/4: error',mp.nstr(m,3),' coefficient of z^2 in F1:',mp.nstr(mp.taylor(F1,0,2)[2],15),'=1/64=',1/64)
    # 5. ranks at c=1/2, signature at h=5/3
    M=Module(X,zero,True)
    for N,want in ((6,3),(12,11)): B,G=M.gram(N); print('5. vacuum level',N,'states',len(B),'rank at c=1/2:',at(G,fmpq(1,2)).rank(),'(free fermion has',want,')','rank at c=7/10:',at(G,fmpq(7,10)).rank())
    P=Module(fmpq_poly([fmpq(1,2)]),X,False)
    for N,h,want in ((2,fmpq(1,16),1),(4,fmpq(1,16),2),(2,fmpq(1,2),1),(3,fmpq(1,2),1)): B,G=P.gram(N); print('   c=1/2, h=%s, level %d: states %d rank %d'%(h,N,len(B),at(G,h).rank()))
    for N in (3,4): B,G=P.gram(N); print('6. c=1/2, h=5/3, level',N,'(positive, negative, zero) squares:',signs(at(G,fmpq(5,3))))
    for c in (fmpq(501,1000),fmpq(11,20),fmpq(3,5),fmpq(69,100)): B,G=M.gram(12); print('   vacuum level 12 at c =',c,'signs',signs(at(G,c)))
