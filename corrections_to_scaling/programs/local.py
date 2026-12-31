# Constants of the map near the fixed point in the norm sigma=43/25 (used for the correction amplitudes).
import math, json
import numpy as np
from fractions import Fraction as Fr
import spec
from spec import ONE,P,kap,RH,Afr,dy,fmt,dec
SG=Fr(43,25); NB=200
WN=[43**l*25**(NB*2-l) for l in range(NB*2)]; WD=25**(NB*2)      # sigma^l*25^(2NB)
def norm(v,sc=1): return Fr(int(sum(WN[l]*abs(int(x)) for l,x in enumerate(v))),ONE**sc*WD)
def dual(v,sc=1): return max(Fr(abs(int(x)))/SG**l for l,x in enumerate(v))/ONE**sc
def L_rect(h,cols,rows):
    """entries of L=2Q(h,.) : lower ends and widths, units 2^-P; h has M entries"""
    M=len(h); lo=np.zeros((rows,cols),dtype=object); wd=np.zeros((rows,cols),dtype=object)
    B=np.array([[math.comb(q,m) for m in range(rows)] for q in range(M+cols)],dtype=object)
    for p in range(cols):
        a=[];w=[]
        for k in range(M):
            c=2*int(h[k])*Afr(k,p); K=kap(k+p); l=c*K; u=c*(K+1)
            l=l.numerator//l.denominator//ONE; u=u.numerator//u.denominator//ONE+1; a.append(l); w.append(u-l)
        b=B[p:p+M]; lo[:,p]=np.array(a,dtype=object)@b; wd[:,p]=np.array(w,dtype=object)@b
    return lo,wd
def tailS(h,p):                                                    # |L e_p|/|e_p| for p>=len(h), upper bound
    M=len(h); s=Fr(0); c=1+1/SG
    for k in range(M): s+=2*Fr(int(h[k]),ONE)*SG**k*Afr(k,p)*c**(k+p)*Fr(kap(k+p)+1,ONE)
    return s
def constants(D,n1=6,n0=4,M2=200,log=print):
    M=D.M; h=D.h; r=D.r; lo,wd=L_rect(h,M2,M+M2); lam=[Fr(x,ONE) for x in D.lam[0][:n1]]
    # covectors, normalised to dual norm about 1, continued to length M2
    S=[];Pv=[]
    for i in range(n1):
        s=np.array(D.S[0][i],dtype=object); f=dual(s)
        row=[Fr(int(x)) for x in s]
        ext=[(sum(int(s[m])*int(lo[m,p]) for m in range(M)))*1//D.lam[0][i] for p in range(M,M2)]
        # one more sweep for the entries >= M (they also feed on themselves); the residual below decides
        full=np.array([int(x) for x in s]+ext,dtype=object)
        for it in range(6): full[M:]=[(int(full@lo[:M2,p]))//D.lam[0][i] for p in range(M,M2)]
        S.append(np.array([int(Fr(int(x))/f) for x in full],dtype=object)); Pv.append(np.array([int(Fr(int(x))*f) for x in D.P[0][:,i]]+[0]*(M2-M),dtype=object))
    # residuals of the covectors: eta_i = S_i L - lam_i S_i (dual norm)
    tl=tailS(h,M2); assert Fr(2*(M-1)+2*M2+1,2*M2+1)*(1+1/SG)*Fr(kap(1)+1,ONE)<1
    eta=[]
    for i in range(n1):
        z=S[i]@lo[:M2]-S[i]*D.lam[0][i]; e=np.abs(S[i])@wd[:M2]
        eta.append(max(dual(np.abs(z)+e,2),dual(S[i])*tl)+2*r*dual(S[i]))
    # vectors: residual (L-lam)P_i
    res=[]
    for i in range(n1):
        z=lo@Pv[i]; e=wd@np.abs(Pv[i]); z[:M2]-=Pv[i]*D.lam[0][i]; res.append(norm(np.abs(z)+e,2)+2*r*norm(Pv[i]))
    pn=[norm(x) for x in Pv]; sn=[dual(x) for x in S]
    bi=max(abs(Fr(int(S[i]@Pv[k]),ONE*ONE)-(i==k)) for i in range(n1) for k in range(n1))
    log('  norms of right vectors',[float(round(x,4)) for x in pn]); log('  duality defect',fmt(bi),' covector residuals',[fmt(x) for x in eta],' vector residuals',[fmt(x) for x in res])
    # |L(1-Pi)| and |1-Pi| for the first nn modes
    def proj(nn):
        I=np.zeros((M2,M2),dtype=object)
        for l in range(M2): I[l,l]=ONE*ONE
        for i in range(nn): I=I-np.outer(Pv[i],S[i])
        a=max(norm(I[:,p],2)/SG**p for p in range(M2)); a=max(a,1+sum(pn[i]*0 for i in range(nn)))
        Z=lo@I; Ze=wd@np.abs(I)
        b=max(norm(np.abs(Z[:,p])+Ze[:,p],3)/SG**p for p in range(M2)); b=max(b,tl)+2*r*a
        cs=max((sum(abs(Fr(int(S[i][p]),ONE)) for i in range(1,nn))+norm(I[:,p],2))/SG**p for p in range(M2)); return a,b,max(cs,Fr(1))
    a6,mu6,_=proj(n1); a4,mu4,cS=proj(n0)
    log('  |1-Pi_%d| ='%n1,float(a6),' |L(1-Pi_%d)| ='%n1,float(mu6),'; |1-Pi_%d| ='%n0,float(a4),' |L(1-Pi_%d)| ='%n0,float(mu4),' c_S =',float(cS))
    # exact covectors l_i, i<n0: l_i = S_i + sum a_j S_j + zeta.   (see RESULT.md, Lemma 4)
    ep=max(eta); res=[x+100*bi for x in res]; eta_l=[]
    for i in range(n0):
        gap=min([abs(lam[i]-lam[k]) for k in range(n1) if k!=i])-Fr(1,10**20); g2=lam[i]-mu6-Fr(1,10**10); assert g2>0
        # unknown A=sum|a|, Z=|zeta|:  Z<=ep(1+A)/g2,  A<= n1*(ep(1+A)*max pn + a6*Z*max res)/gap ; solve with 1+A<=2
        Z=2*ep/g2; A=n1*(2*max(sn)+a6*Z)*max(res)/gap; assert A<1 and Z<1
        eta_l.append(A*max(sn)+a6*Z)
    log('  distance of the exact covectors from S_i <=',[fmt(x) for x in eta_l])
    # exact vectors e_i, i<n0, in the norm sigma=5/2 (which is larger): e_i = P_i + error
    err=[]
    for i in range(n0):
        L=[Fr(x,ONE) for x in D.lam[0]]; rho=D.rho[0]; gap=min([abs(L[i]-L[k]) for k in range(M) if k!=i]+[abs(L[i])])-rho[i]-max(list(rho)+[D.rt[0]]); assert gap>0
        # |y| (min |lam-lam_k|) <= rho_i + rho_max |y|
        f=dual(np.array(D.S[0][i],dtype=object))
        err.append(D.Pn[0]*rho[i]/gap*f)
    err=[err[i]+Fr(11,10)*pn[i]*(eta_l[i]*pn[i]+(sn[i]+eta_l[i])*err[i]) for i in range(n0)]   # rescaled so that l_i(e_i)=1
    assert sum(pn[i]*eta_l[i]+err[i]*(sn[i]+eta_l[i]) for i in range(n0))*10<Fr(1,10**9)*Fr(1,10)
    log('  distance of the exact vectors from P_i <=',[fmt(x) for x in err])
    # e_0 = H/l_0(H) is known much better: use h itself
    H=np.concatenate([h,np.zeros(M2-M,dtype=object)]); s0=Fr(int(S[0]@H),ONE*ONE); hn=norm(H)
    Pv[0]=np.array([int(Fr(int(x))/s0) for x in H],dtype=object); err[0]=(r/abs(s0)+hn*(eta_l[0]*(hn+r)+sn[0]*r)/s0**2)*2+Fr(1,10**60); log('  e_0: error',fmt(err[0]))
    cP=max([Fr(1)]+[pn[i]+err[i] for i in range(1,n0)])
    h0=abs(s0)+eta_l[0]*(hn+r)+sn[0]*r                              # h0 = |l_0(H)|; in the units y = x/l_0(x)-H/l_0(H) the quadratic part is h0*Q(y,y)
    c0=h0*(sn[0]+eta_l[0])*cP**2
    small=Fr(1,10**9)
    C=h0*cS*cP**2*(1+Fr(1,1000))+small; mu=max(mu4,lam[3])+small
    log('  h_0 =',float(h0),' c_P =',float(cP),' c_0 =',float(c0),' C =',float(C),' mu =',float(mu))
    class K: pass
    K=K(); K.S=S[:n0]; K.P=Pv[:n0]; K.el=eta_l; K.ev=err; K.C=C; K.mu=mu; K.c0=c0; K.M2=M2; K.lam=lam; K.cP=cP; K.cS=cS; K.h0=h0; K.sn=sn; K.pn=pn
    return K
if __name__=='__main__':
    D=spec.load(72); spec.fixedpoint(D); spec.spectrum(D,0,4); constants(D)
