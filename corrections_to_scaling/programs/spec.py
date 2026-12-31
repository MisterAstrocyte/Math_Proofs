# Certified spectrum of the doubling map of Dyson's hierarchical magnet (d = 3) at its fixed point.
# Whole numbers and fractions only: every number is an integer times 2^-P with a proved error, or an exact fraction.
import json, math, sys, numpy as np
from fractions import Fraction as Fr
P=440; ONE=1<<P
SIG=Fr(5,2)                                             # norm |x| = sum sigma^l |x_l|
def iroot3(n):
    x=1<<((n.bit_length()+2)//3+1)
    while True:
        y=(2*x+n//(x*x))//3
        if y>=x: return x
        x=y
R2=iroot3(2<<(3*P)); R4=iroot3(4<<(3*P)); RH=math.isqrt(iroot3(2<<(6*P)))   # floor of 2^(1/3), 2^(2/3), 2^(1/6) in units 2^-P
def kap(q):                                             # floor(kappa^q 2^P), kappa=2^(-5/3); kappa^q < (floor+1) 2^-P
    a,b=divmod(q,3); t=(ONE,R2,R4)[b]; e=2*q-a; return t>>e
def dy(s): return int(Fr(s)*ONE)                        # decimal string -> integer (this DEFINES the number used)
fmt=lambda x:'%.3e'%float(x)
class Data: pass
def load(M):
    d=json.load(open('data_%d.json'%M)); D=Data(); D.M=M
    D.h=np.array([dy(x) for x in d['h']],dtype=object); assert all(x>0 for x in D.h)
    D.lam=[[dy(x) for x in d['lam%d'%o]] for o in (0,1)]
    D.P=[np.array([[dy(d['vec%d'%o][n][l]) for n in range(M)] for l in range(M)],dtype=object) for o in (0,1)]
    D.S=[np.array([[dy(d['cov%d'%o][n][l]) for l in range(M)] for n in range(M)],dtype=object) for o in (0,1)]
    return D
fac=[1]
for i in range(1,700): fac.append(fac[-1]*i)
def Afr(k,p): q=k+p; return Fr(fac[2*q]*fac[k]*fac[p],fac[2*k]*fac[2*p]*fac[q])
def matL(h,M,odd):
    """lower ends and widths (integers, units 2^-P) of the entries of L = 2Q(h,.), rows 0..2M-1, columns 0..M-1"""
    R=2*M; B=[[math.comb(q,m) for m in range(R)] for q in range(2*M-1)]; B=np.array(B,dtype=object)
    lo=np.zeros((R,M),dtype=object); wd=np.zeros((R,M),dtype=object)
    for p in range(M):
        a=[];w=[]
        for k in range(M):
            c=2*int(h[k])*Afr(k,p+odd); K=kap(k+p)
            if odd: l=Fr(c*K*RH,2*ONE); u=Fr(c*(K+1)*(RH+1),2*ONE)     # kappa^(1/2)=2^(1/6)/2
            else: l=c*K; u=c*(K+1)
            l=l.numerator//l.denominator//ONE; u=u.numerator//u.denominator//ONE+1
            a.append(l); w.append(u-l)
        b=B[p:p+M]; lo[:,p]=np.array(a,dtype=object)@b; wd[:,p]=np.array(w,dtype=object)@b
    return lo,wd
SN=[5**l*2**(400-l) for l in range(400)]                # sigma^l * 2^400
def nrm(v,sc=1): return Fr(int(sum(SN[l]*abs(int(x)) for l,x in enumerate(v))),ONE**sc<<400)
def cnrm(W,sc=1):
    n=W.shape[0]; s=np.array(SN[:n],dtype=object)@np.abs(W); return [Fr(int(x),ONE**sc<<400) for x in s]
def tail(h,M,odd,p):                                    # norm of L e_p divided by |e_p|, for p>=M (upper bound), decreasing in p
    s=Fr(0); c=1+1/SIG
    for k in range(M): s+=2*Fr(int(h[k]),ONE)*SIG**k*Afr(k,p+odd)*c**(k+p)*Fr(kap(k+p)+1,ONE)
    if odd: s*=Fr(RH+1,2*ONE)
    return s
def fixedpoint(D,log=print):
    M=D.M; h=D.h; lo,wd=matL(h,M,0); D.L=[(lo,wd),None]
    # residual F = Q(h,h)-h = L h/2 - h
    F=lo@h; e=wd@h; H=np.concatenate([h,np.zeros(M,dtype=object)])*2*ONE; F=F-H    # 2F in units 2^-2P
    # J = -1 on the tail, P diag(1/(lam-1)) S on the block (rounded; J is then exact by definition)
    X=np.array([[int(D.P[0][l,n]*ONE//(D.lam[0][n]-ONE)) for n in range(M)] for l in range(M)],dtype=object)
    J=(X@D.S[0])>>P
    Jn=max(max(c/SIG**l for l,c in enumerate(cnrm(J))),Fr(1)); D.J=J
    y=np.concatenate([J@F[:M],-F[M:]*ONE]); ye=np.concatenate([np.abs(J)@e[:M],e[M:]*ONE])
    Y=nrm(np.abs(y)+ye,3)/2
    A=lo[:M].copy()
    for i in range(M): A[i,i]-=ONE
    G=J@A
    for i in range(M): G[i,i]-=ONE*ONE
    E=np.abs(J)@wd[:M]
    top=cnrm(np.abs(G)+E,2); low=[Fr(int(sum(SN[M+i]*int(lo[M+i,p]+wd[M+i,p]) for i in range(M))),ONE<<400) for p in range(M)]
    Z1=max((top[p]+low[p])/SIG**p for p in range(M)); t0=tail(h,M,0,M); Z1=max(Z1,Jn*t0)
    r=2*Y; ok=(Y+Z1*r+Jn*r*r<=r) and (Z1+2*Jn*r<1)
    log('  size',M,' |J| <=',fmt(Jn),' Y <=',fmt(Y),' Z1 <=',fmt(Z1),' radius r =',fmt(r),' contraction:',ok); assert ok
    # monotone tail: ratio p->p+1 of each term is (2k+2p+1)/(2p+1)*(7/5)kappa <1 for k<M<=p
    assert Fr(2*(M-1)+2*M+1,2*M+1)*Fr(7,5)*Fr(kap(1)+1,ONE)<1
    D.r=r; D.hn=nrm(h); return r
def spectrum(D,odd,nshow=12,log=print):
    M=D.M; r=D.r
    if D.L[odd] is None: D.L[odd]=matL(D.h,M,odd)
    lo,wd=D.L[odd]; Pm=D.P[odd]; S=D.S[odd]; lam=D.lam[odd]
    G=S@Pm
    for i in range(M): G[i,i]-=ONE*ONE
    pn=cnrm(Pm); eps=max(cnrm_plain(G,2)); Sn=max(max(Fr(int(sum(abs(int(x)) for x in S[:,l])),ONE)/SIG**l for l in range(M)),Fr(1))
    Pn=max(max(pn),Fr(1))
    Y=lo@Pm; Ye=wd@np.abs(Pm)
    for n in range(M):
        Y[:M,n]-=Pm[:,n]*lam[n]
    top=S@Y[:M]; tope=np.abs(S)@Ye[:M]
    # norm in the new basis: plain sum over the block + sigma-norm over the tail
    a=cnrm_plain(np.abs(top)+tope,3)
    low=[Fr(int(sum(SN[M+i]*int(abs(Y[M+i,n])+Ye[M+i,n]) for i in range(M))),(ONE*ONE)<<400) for n in range(M)]
    pert=2*r*(1 if not odd else 2*Fr(RH+1,2*ONE))         # |2Q(y,x)| <= 2|y||x| (even), <= 2*2*sqrt(kappa)|y||x| (odd)
    rho=[(a[n]+low[n]+Sn*pert*pn[n])/(1-eps) for n in range(M)]
    rt=Sn*(tail(D.h,M,odd,M)+pert)/(1-eps)
    D.rho=getattr(D,'rho',[None,None]); D.rt=getattr(D,'rt',[None,None]); D.rho[odd]=rho; D.rt[odd]=rt; D.Pn=getattr(D,'Pn',[None,None]); D.Pn[odd]=Pn; D.eps=eps
    log('  |S| <=',fmt(Sn),' |P| <=',fmt(Pn),' |1-SP| <=',fmt(eps),' tail disc: radius',fmt(rt))
    # how many leading discs are disjoint from all the others?
    L=[Fr(l,ONE) for l in lam]; n0=0
    while n0<M-1:
        inner=max([rt]+[abs(L[i])+rho[i] for i in range(n0+1,M)])
        if L[n0]-rho[n0]>inner: n0+=1
        else: break
    D.n0=getattr(D,'n0',[0,0]); D.n0[odd]=n0
    log('  separated discs:',n0,'; everything else lies in |z| <=',fmt(max([rt]+[abs(L[i])+rho[i] for i in range(n0,M)])))
    for n in range(min(n0,nshow)): log('   ',n,dec(L[n],40),'+-',fmt(rho[n]))
    return L,rho
def cnrm_plain(W,sc): return [Fr(int(sum(abs(int(x)) for x in W[:,j])),ONE**sc) for j in range(W.shape[1])]
def dec(x,n):
    s='-' if x<0 else ''; x=abs(x); i=int(x); f=int((x-i)*10**n); return s+str(i)+'.'+str(f).zfill(n)
if __name__=='__main__':
    D=load(int(sys.argv[1])); fixedpoint(D)
    for o in (0,1): print(('even','odd')[o]); spectrum(D,o)
