import os; os.chdir(os.path.dirname(os.path.abspath(__file__)))
import json,sys,time
from orbit import *
from spec import *
import spec
O=Orb(72,500); d=json.load(open('data_72.json')); ONE=O.ONE
S=np.array([[int(Fr(t)*ONE) for t in d['cov0'][i]] for i in range(8)],dtype=object)
def us(h): 
    v=[int(S[i]@h) for i in range(8)]; return [Fr(x,v[0]) for x in v]
def orbit(states,w,b,n):
    h=O.start(states,w,b); out=[h]
    for i in range(n): h=O.step(h); out.append(h)
    return out
def crit(states,w,b0,b1,nmax=200):
    f=lambda b,n: us(orbit(states,w,b,n)[-1])[1]
    b0,b1=Fr(b0),Fr(b1); n=16
    while True:
        f0,f1=f(b0,n),f(b1,n)
        for it in range(6):
            if f1==f0: break
            b2=b1-f1*(b1-b0)/(f1-f0); b2=Fr(int(b2*ONE),ONE); b0,f0=b1,f1; b1=b2; f1=f(b1,n)
            if abs(b1-b0)<Fr(1,10**6)*Fr(7,10)**n: break
        if n>=nmax: return b1
        n=min(n+(8 if n<40 else 24),nmax); b0=b1+Fr(1,10)*Fr(7,10)**n*Fr(1,1000)
if __name__=='__main__':
    t=time.time(); l2=Fr(D2:=dy(d['lam0'][2]),spec.ONE)
    mags=[('1,-1',[1],[1],Fr('1.17903017'),Fr('1.17903018')),('1,0,-1',[1,0],[2,1],Fr('1.49922609'),Fr('1.4992261')),('1,0,0,-1',[1,0],[1,1],Fr('1.754377956'),Fr('1.754377957')),
     ('3,1',[1,3],[1,1],Fr('0.190172089'),Fr('0.1901720891')),('2,1,0',[2,1,0],[2,2,1],Fr('0.465097008'),Fr('0.465097009')),('2,1',[2,1],[1,1],Fr('0.411283524'),Fr('0.411283525'))]
    for nm,s,w,b0,b1 in mags:
        b=crit(s,w,b0,b1); H=orbit(s,w,b,200)
        A=[float(us(H[n])[2]/l2**n) for n in (20,40,80,120,160)]
        print(nm,dec(b,40),A,round(time.time()-t,1),flush=True)
