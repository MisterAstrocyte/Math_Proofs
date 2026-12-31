# Enclosures of the orbit of a magnet with the spins a (weights w) at inverse temperature beta, and the correction amplitude.
import math, sys, time
import numpy as np
from fractions import Fraction as Fr
import spec, local
from spec import fmt,dec
from orbit import Orb
SG=local.SG
class Cert:
    def __init__(s,D,K,M=120,P=900):
        s.O=Orb(M,P); s.D=D; s.K=K; s.M=M; s.P=P; s.ONE=1<<P
        sh=P-spec.P; s.S=[np.array([int(x)<<sh for x in v],dtype=object) for v in K.S]; s.Pv=[np.array([int(x)<<sh for x in v],dtype=object) for v in K.P]
        s.Dk=[SG**0*Fr(s.O.kap(k+M)+1,s.ONE)*spec.Afr(k,M)*(1+SG)**(k+M)/SG**M for k in range(M)]; s.Dk=[Fr(int(x*2**200)+1,2**200) for x in s.Dk]
        assert Fr(2*(M-1)+2*M+1,2*M+1)*(1+1/SG)*Fr(s.O.kap(1)+1,s.ONE)<1
        s.w=[SG**l for l in range(2*M)]; s.wi=[Fr(int(2**80/x)+1,2**80) if False else 1/x for x in s.w]
        s.wup=[int(x*2**64)+1 for x in s.w]                      # sigma^l rounded up, units 2^-64
        s.wdn=[int(s.ONE/x)+1 for x in s.w]                        # sigma^-l rounded up
        s.B=np.array([[math.comb(q,m) for q in range(2*M-1)] for m in range(2*M-1)],dtype=object)
    def start(s,a,w,b):
        lo=s.O.start(a,w,b); hi=lo+1
        # tail: sum_{l>=M} sigma^l (b a^2/2)^l/l! <= z^M/M! * 1/(1-z/M), z=sigma b max(a)^2/2
        z=SG*b*max(Fr(x)**2 for x in a)/2; t=Fr(1)
        for l in range(1,s.M+1): t=t*z/l
        t=t/(1-z/s.M); return lo,hi,int(t*s.ONE)+1                  # tail in units 2^-P
    def step(s,x):
        lo,hi,tau=x; M=s.M; P=s.P
        yl=s.O.raw(lo,False)[:M]; yh=s.O.raw(hi,True)              # all 2M-1 entries of Q(hi,hi), rounded up
        T=Fr(tau,s.ONE); d=2*T*sum(Fr(int(hi[k]),s.ONE)*s.Dk[k] for k in range(M))+T*T; d=int(d*s.ONE)+1
        t2=(sum(int(yh[m])*s.wup[m] for m in range(M,2*M-1))>>64)+1+d
        yh=np.array([int(yh[m])+(d*s.wdn[m]>>P)+1 for m in range(M)],dtype=object)
        c=(s.ONE*s.ONE)//int((yl[0]+yh[0])//2)                       # one common exact factor: the sequence matters only up to a factor
        lo2=np.array([int(v)*c>>P for v in yl],dtype=object); hi2=np.array([(int(v)*c>>P)+1 for v in yh],dtype=object)
        return lo2,hi2,(t2*c>>P)+1
    def hull(s,x,y):
        """enclosure of every h with h(x)<=h<=h(y) entry by entry, after normalising to h_0=1"""
        def nl(x): return np.array([int(v)*s.ONE//int(x[1][0]) for v in x[0]],dtype=object)
        def nh(x): return np.array([int(v)*s.ONE//int(x[0][0])+1 for v in x[1]],dtype=object)
        return nl(x),nh(y),y[2]*s.ONE//int(y[0][0])+1
    def coords(s,x):
        """u_1,u_2,u_3 as intervals and the norm of the rest w, for all sequences in the enclosure x"""
        lo,hi,tau=x; M=s.M; K=s.K; T=Fr(tau,s.ONE); mid=lo; wd=hi-lo; u=[]; nx=Fr(sum(int(hi[l])*s.wup[l] for l in range(M)),s.ONE<<64)+T
        for i in range(4):
            c=Fr(int(s.S[i][:M]@mid),s.ONE**2); e=Fr(int(np.abs(s.S[i][:M])@wd),s.ONE**2)+K.sn[i]*T+K.el[i]*nx; u.append((c-e,c+e))
        assert u[0][0]>0 or u[0][1]<0
        if u[0][1]<0: u=[(-b,-a) for a,b in u]; sg=-1
        else: sg=1
        a0,b0=u[0]; v=[]
        for a,b in u[1:]: v.append((a/(a0 if a<0 else b0),b/(b0 if b<0 else a0)))
        # w = (1-Pi)x / l_0(x) ; first four modes removed with the approximate vectors, errors added.  e_0 = H, P_0 = H*const up to the error
        z=np.array([int(t)<<s.P for t in mid],dtype=object); er=np.array([int(t)<<s.P for t in wd],dtype=object); add=T*(1+sum(K.sn[i]*(K.pn[i]+K.ev[i]) for i in range(4)))
        for i in range(4):
            m=int(s.S[i][:M]@mid)>>s.P; w=(int(np.abs(s.S[i][:M])@wd)>>s.P)+2
            z=z-s.Pv[i][:M]*m; er=er+np.abs(s.Pv[i][:M])*w; add+=Fr(abs(m)+w,s.ONE)*K.ev[i]+K.el[i]*nx*(K.pn[i]+K.ev[i])
        n=Fr(int(sum((abs(int(z[l]))+int(er[l]))*s.wup[l] for l in range(M))),s.ONE**2<<64)+add
        return v,n/a0
def show(v): return '[%s, %s]'%(fmt(v[0]),fmt(v[1]))
