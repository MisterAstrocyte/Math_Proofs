# Two-sided limits for the universal numbers: moment ratios of the limit law and directions of the corrections.
import json
from fractions import Fraction as Fr
import spec, local
from spec import ONE,dec,fmt
class I:                                            # exact interval arithmetic with fractions
    def __init__(s,a,b=None): s.a=Fr(a); s.b=Fr(a if b is None else b); assert s.a<=s.b
    def __add__(s,o): o=o if isinstance(o,I) else I(o); return I(s.a+o.a,s.b+o.b)
    __radd__=__add__
    def __neg__(s): return I(-s.b,-s.a)
    def __sub__(s,o): return s+(-(o if isinstance(o,I) else I(o)))
    def __rsub__(s,o): return (-s)+o
    def __mul__(s,o): o=o if isinstance(o,I) else I(o); p=[s.a*o.a,s.a*o.b,s.b*o.a,s.b*o.b]; return I(min(p),max(p))
    __rmul__=__mul__
    def __truediv__(s,o): o=o if isinstance(o,I) else I(o); assert o.a*o.b>0; return s*I(1/o.b,1/o.a)
    def r(s,n=60): t=10**n; return I(Fr((s.a*t).__floor__(),t),Fr((s.b*t).__ceil__(),t))
    def show(s,n=22): return '%s +- %s'%(dec((s.a+s.b)/2,n),fmt((s.b-s.a)/2+Fr(1,10**n)))
def main(D,K,log=print):
    H=[I(Fr(int(D.h[l]),ONE)-D.r/Fr(5,2)**l,Fr(int(D.h[l]),ONE)+D.r/Fr(5,2)**l).r() for l in range(4)]
    q=2*H[2]*H[0]/(H[1]*H[1]); r=6*H[3]*H[0]*H[0]/(H[1]*H[1]*H[1]); a=(3-q)/6; c=(r-15*q+30)/120
    out={'q':q,'r':r,'a':a,'c':c}
    def dirs(i):
        v=[I(Fr(int(K.P[i][l]),ONE)-K.ev[i]/local.SG**l,Fr(int(K.P[i][l]),ONE)+K.ev[i]/local.SG**l).r() for l in range(4)]
        dq=q*(v[2]/H[2]+v[0]/H[0]-2*v[1]/H[1]); dr=r*(v[3]/H[3]+2*v[0]/H[0]-3*v[1]/H[1]); da=dq/(-6); dc=(dr-15*dq)/120; return dq.r(),dr.r(),da.r(),dc.r()
    for i,n in ((1,'temperature'),(2,'first correction'),(3,'second correction')):
        dq,dr,da,dc=dirs(i); out[n]=(dr/dq,dc/da); out['dq%d'%i]=dq
        log('  direction of the',n,': dr/dq =',(dr/dq).show(16),'  dc/da =',(dc/da).show(16))
    log('  <S^4>/<S^2>^2 = q* =',q.show(),'\n  <S^6>/<S^2>^3 = r* =',r.show(),'\n  a* =',a.show(),'\n  c* =',c.show())
    return out
if __name__=='__main__':
    D=spec.load(72); spec.fixedpoint(D); spec.spectrum(D,0,4); K=local.constants(D,log=lambda *a:0); o=main(D,K)
    try: A=json.load(open('amps.json'))
    except OSError: A={}
    for k,v in A.items():
        B=I(Fr(v[4]),Fr(v[5])+Fr(1,10**20))*o['dq2']*K.h0; print('  ',k,'beta_c =',v[0][:36],' A =',v[4],v[5],' B: q_n = q* + B lambda_2^n, B =',B.show(12))
