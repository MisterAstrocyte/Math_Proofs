# Seven magnets: critical point and amplitude of the first correction, two-sided (Theorem 1 (b), Table 1).  About 10 minutes.
import os; os.chdir(os.path.dirname(os.path.abspath(__file__)))
import sys, time, json
from orbcert import *
from search import crit, orbit, us
import search
def smallnum(K):
    """the box |u_1|<=s, |u_2|+|u_3|+|w|<=12 s ; conditions of Lemmas 5 and 6"""
    lam=K.lam; C=K.C; s=Fr(75,10**6)/C; s=Fr(int(s*10**9),10**9); e=Fr(1,10**6); S=13*s
    assert C*S*S<=(1-lam[2]-e)*12*s                       # v stays below 12 s
    assert lam[1]-10*C*S*S/s-e>=Fr(13,10)                 # |u_1|>=s/10 grows by the factor 1.3
    assert C*S/(lam[1]-e-1)<=Fr(24,10**4)                 # |u_1(k)|<=0.0024 S_k on an orbit that stays
    assert lam[2]+e+Fr(1005,1000)*C*12*s<=Fr(8604,10**4)  # v falls by the factor 0.8604
    assert K.mu+Fr(81,10)*C*12*s<=lam[2]-e                # sign lemma
    assert K.c0*S*S<Fr(1,10**6) and K.c0*S*2<Fr(1,100)
    return s
def bracket(C,a,w,b,n2,s):
    """beta_1<beta_2 around b such that u_1 is about -s/2, s/2 at level n2"""
    O=search.O; e=Fr(1,1<<110); f=lambda x,n:us(orbit(a,w,x,n)[-1])[1]
    sl=(f(b+e,60)-f(b-e,60))/(2*e)*Fr(1427172478177593680452605,10**24)**(n2-60)
    d=abs(s/5/sl); return b-d,b+d
def run(C,a,w,b1,b2,n1,n2,s,log=print,name='',n3=170,ns=None):
    ns=ns or n1
    K=C.K; x=C.start(a,w,b1); y=C.start(a,w,b2); info={}
    for n in range(1,n2+1):
        x=C.step(x); y=C.step(y)
        if n>=n1:
            v,wn=C.coords(C.hull(x,y)); m=[max(abs(p),abs(q)) for p,q in v]
            assert m[0]<=s and m[1]+m[2]+wn<=12*s,(n,[float(t) for t in m],float(wn))
        if n==ns:
            t=min(abs(v[1][0]),abs(v[1][1])); z=m[2]+wn; ok=v[1][0]*v[1][1]>0 and z<=t; info['sign']=(1 if v[1][0]>0 else -1) if ok else 0; info['n1']=[show(v[1]),fmt(z)]
        if n==n3:
            tt=m[1]; eta=Fr(81,10)*K.C*tt/(K.lam[2]*(1-Fr(8604,10000)))*(1+Fr(1,1000)); info['lev']=(v[1],eta,n)
    v1,_=C.coords(C.hull(x,x)); v2,_=C.coords(C.hull(y,y))
    assert v1[0][1]<=-s/10 and v2[0][0]>=s/10,(float(v1[0][0]),float(v2[0][0]))
    if 'lev' in info:
        (p,q),eta,n=info['lev']; f=K.lam[2]**n; lo,hi=sorted([p/f,q/f]); g=1+2*eta+Fr(1,10**20)
        info['A']=(lo*g if lo<0 else lo/g, hi/g if hi<0 else hi*g)
    return info
if __name__=='__main__':
    t0=time.time(); D=spec.load(72); spec.fixedpoint(D); spec.spectrum(D,0,4); K=local.constants(D); C=Cert(D,K); s=smallnum(K); print('box size s =',float(s))
    mags=[('1,-1',[1],[1],Fr('1.17903017'),Fr('1.17903018')),('1,0,-1',[1,0],[2,1],Fr('1.49922609'),Fr('1.4992261')),('1,0,0,-1',[1,0],[1,1],Fr('1.754377956'),Fr('1.754377957')),
     ('3,1,-1,-3',[1,3],[1,1],Fr('0.190172089'),Fr('0.1901720891')),('2,1,0,-1,-2',[2,1,0],[2,2,1],Fr('0.465097008'),Fr('0.465097009')),('2,1,-1,-2',[2,1],[1,1],Fr('0.411283524'),Fr('0.411283525')),
     ('1,0 (x8),-1',[1,0],[1,4],Fr('2.7033796419'),Fr('2.703379642'))]
    out={}
    for nm,a,w,b0,b1 in mags:
        b=crit(a,w,b0,b1,200); O=search.O; b=Fr(int(b*2**480),2**480)
        # refine at high level with the search orbit
        lo,hi=bracket(C,a,w,b,300,s)
        f=lambda x,n:us(orbit(a,w,x,n)[-1])[1]
        for n in (230,265,300):
            e=Fr(1,1<<int(n*0.52+20)); g=f(b,n); sl=(f(b+e,n)-g)/e; b=Fr(int((b-g/sl)*2**480),2**480)
        lo,hi=bracket(C,a,w,b,300,s)
        i=run(C,a,w,lo,hi,72,300,s); out[nm]=(dec(lo,45),dec(hi,45),fmt(hi-lo),i['sign'],dec(i['A'][0],20),dec(i['A'][1],20))
        print(nm,out[nm],i['n1'],round(time.time()-t0,1),flush=True)
    json.dump(out,open('amps.json','w'),indent=1)
