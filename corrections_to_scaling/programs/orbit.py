# Orbits of single magnets under the doubling map, plain whole-number arithmetic (search) and enclosures (proof).
import math, json, sys, numpy as np
from fractions import Fraction as Fr
from spec import iroot3, fac
class Orb:
    def __init__(s,M=72,P=700):
        s.M=M; s.P=P; s.ONE=1<<P; O=s.ONE
        r2=iroot3(2<<(3*P)); r4=iroot3(4<<(3*P))
        def kap(q): a,b=divmod(q,3); t=(O,r2,r4)[b]; e=2*q-a; return t>>e
        s.kap=kap; N=2*M
        g=[Fr(fac[2*q],4**q*fac[q]) for q in range(N)]              # g_q = prod (j+1/2), A(k,p)=g_{k+p}/(g_k g_p)
        s.dn=[(O*x.denominator*128**k)//x.numerator for k,x in enumerate(g[:M])]          # floor 128^k/g_k (the factors 128^k cancel; they keep rounding errors small)
        s.klo=[(kap(q)*g[q].numerator)//(g[q].denominator*128**q) for q in range(N)]
        s.khi=[-((-(kap(q)+1)*g[q].numerator)//(g[q].denominator*128**q)) for q in range(N)]
        s.bi=np.array([[math.comb(q,m) for q in range(N-1)] for m in range(N)],dtype=object)
    def raw(s,x,up=False):
        """Q(x,x) for a vector of M numbers >=0; all 2M-1 output entries; rounded down (up=False) or up"""
        M,P=s.M,s.P; e=1 if up else 0
        y=np.array([(a*(b+e)>>P)+e for a,b in zip(x,s.dn)],dtype=object)
        v=np.convolve(y,y) if False else None
        c=[]
        for q in range(2*M-1):
            lo=max(0,q-M+1); hi=min(q,M-1); c.append(int(np.dot(y[lo:hi+1],y[lo:hi+1][::-1])))
        K=s.khi if up else s.klo
        v=np.array([(((a>>P)+e)*K[q]>>P)+e for q,a in enumerate(c)],dtype=object)
        return s.bi[:2*M-1]@v
    def start(s,states,w,b,up=False):
        """h_l = (b/2)^l <a^(2l)>/l! ; b, w fractions"""
        W=sum(w); out=[]
        for l in range(s.M):
            x=sum(Fr(c)*Fr(a)**(2*l) for a,c in zip(states,w))/W*(b/2)**l/fac[l]*s.ONE
            out.append(x.numerator//x.denominator+(1 if up else 0))
        return np.array(out,dtype=object)
    def step(s,x):
        y=s.raw(x)[:s.M]; return np.array([a*s.ONE//int(y[0]) for a in y],dtype=object)
def covec(D,P):
    d=json.load(open('data_72.json')); O=1<<P
    S=np.array([[int(Fr(t)*O) for t in d['cov0'][i]] for i in range(8)],dtype=object); return S
