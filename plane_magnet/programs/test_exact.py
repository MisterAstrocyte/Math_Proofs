"""test_exact.py: tests of the certificates with another way of computing (mpmath, blocks from 2F1 directly, no recursion, no ball.py).
(1) exact solutions: the functional applied to all fields of the magnet (s=1/8,e=1,c=1/2) and of the tricritical magnet (s=1/5,e=6/5,c=7/10) must add up to 0; unit + T must be < 0 there.
(random fields: test_random.py)"""
import json,os,random
from fractions import Fraction as Fr
import mpmath as mp
mp.mp.dps=40
k=lambda h,z: z**h*mp.hyp2f1(h,h,2*h,z) if h else mp.mpf(1)
def tay(h,s,L):          # Taylor coefficients in x of (1-x)^s k_h((1+x)/2)
    return mp.taylor(lambda x: (1-x)**s*k(h,(1+x)/2),0,L)
D=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'certificates.json'))); ix=lambda L: [(m,S-m) for S in range(1,L+1,2) for m in range((S+1)//2)]
def val(a,L,A,B): return mp.fsum(mp.mpf(v.numerator)/v.denominator*(A[m]*B[n]+A[n]*B[m]) for (m,n),v in zip(ix(L),a))
def strengths(x,N):      # F1=sum a_n k_{2n}, F2=sum b_n k_{2x-1+2n}; x=m/(m+1) ; from the 2F1 in y=z^2/(1-z), by comparing powers of z
    x=mp.mpf(x.numerator)/x.denominator; M=2*N+2
    def series(f): return mp.taylor(f,0,M)
    y=lambda z: z*z/(1-z)
    out=[]
    for f,h0 in ((lambda z: mp.hyp2f1(x/2,1-3*x/2,mp.mpf(3)/2-x,-y(z)/4),mp.mpf(0)),(lambda z: (1-z)**(mp.mpf(1)/2-x)*mp.hyp2f1((1-x)/2,(3*x-1)/2,x+mp.mpf(1)/2,-y(z)/4),2*x-1)):
        c=list(series(f)); P=[]
        for n in range(0,N+1):
            p=c[2*n]; P.append(p); h=h0+2*n
            b=[mp.mpf(1)]
            for j in range(M-2*n): b.append(b[-1]*(h+j)**2/((2*h+j)*(j+1)) if h else mp.mpf(0))
            for j in range(M-2*n+1): c[2*n+j]-=p*b[j]
        out.append((P,max(abs(v) for v in c[:2*N])))
    C=-mp.gamma(2-2*x)**2*mp.gamma(3*x-1)*mp.gamma(x)/(mp.gamma(2*x)**2*mp.gamma(1-x)*mp.gamma(2-3*x))
    return x,out,C
random.seed(3); worst=mp.inf; n=0
for m,s,e,c in ((3,Fr(1,8),Fr(1),Fr(1,2)),(4,Fr(1,5),Fr(6,5),Fr(7,10))):
    N=22; x,((a,ra),(b,rb)),C=strengths(Fr(m,m+1),N); ss=mp.mpf(s.numerator)/s.denominator; print('m',m,'s',s,'strength of T',mp.nstr(a[1],12),'2h^2/c',mp.nstr(ss**2/2/(mp.mpf(c.numerator)/c.denominator),12),'strength of epsilon',mp.nstr(C,12),'b_1',mp.nstr(b[1],5),'remainder',mp.nstr(max(ra,rb),3))
    hs=[mp.mpf(2*n) for n in range(N+1)]; hh=[2*x-1+2*n for n in range(N+1)]; T1=[tay(h,ss,11) for h in hs]; T2=[tay(h,ss,11) for h in hh]
    for name,L_ in D.items():
        for q in L_:
            if not (Fr(q['s'][0])<=s<=Fr(q['s'][1]) and Fr(q['e'][0])<=e<=Fr(q['e'][1])): continue
            A=[Fr(v) for v in q['a']]; L=q['L']; unit=val(A,L,T1[0],T1[0])/2; T=a[1]*val(A,L,T1[1],T1[0]); rest=mp.mpf(0); mn=mp.inf
            for P,TT,w in ((a,T1,1),(b,T2,C)):
                for i in range(N+1):
                    for j in range(i+1):
                        if P is a and (i,j) in ((0,0),(1,0)): continue
                        v=w*P[i]*P[j]*val(A,L,TT[i],TT[j])/(2 if i==j else 1); rest+=v; mn=min(mn,v)
            print('  %-5s L=%d s in %s e in %s: unit %s  T %s  all others %s  sum %s  smallest single term %s'%(name,L,q['s'],q['e'],mp.nstr(unit,8),mp.nstr(T,8),mp.nstr(rest,8),mp.nstr(unit+T+rest,3),mp.nstr(mn,3)))
