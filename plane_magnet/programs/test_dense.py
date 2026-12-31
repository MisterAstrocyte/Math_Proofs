"""test_dense.py (ordinary numbers): every certificate on a dense grid of allowed fields (all even spins up to 120 and some up to 4000, sizes up to 1e4) at 5 values of s: smallest relative value; and the two conditions on unit and T."""
import json,os,sys,time
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, lpc
from fractions import Fraction as Fr
D=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'certificates.json'))); t0=time.time(); F=lambda t: float(Fr(t)); tot=0; W=1e9
def grid(G2):
    t=[0.]; x=.004
    while x<100: t.append(x); x+=.012+.03*x
    t=np.array(t+[150.,300,1000,3000,10000]); H,B=[],[]
    for l in list(range(0,122,2))+[150,200,300,500,1000,2000,4000]:
        lo=2. if l==0 else G2 if l==2 else float(l); d=lo+t; H.append((d+l)/2); B.append((d-l)/2)
    return np.concatenate(H),np.concatenate(B)
for name,L_ in D.items():
    w=1e9; u=1e9
    for c in L_:
        h,hb=grid(F(c['G2'])); e=np.linspace(F(c['e'][0]),F(c['e'][1]),200)/2; h=np.concatenate([h,e]); hb=np.concatenate([hb,e]); a=np.array([F(v) for v in c['a']]); L=c['L']
        for s in np.linspace(F(c['s'][0]),F(c['s'][1]),5):
            R=lpc.rows(h,hb,s,L); v=R@a/np.linalg.norm(R,axis=1); w=min(w,v.min()); tot+=len(v)
            ss=max(s,1e-6); one=lpc.rows(np.array([0.]),np.array([0.]),ss,L)[0]/2/ss@a; T=lpc.rows(np.array([2.]),np.array([0.]),s,L)[0]@a*lpc.K2; u=min(u,one,one+s/(2*F(c['c0']))*T)
    print('%-6s smallest relative value on a field %.2e   smallest of (unit, unit + T part at c0) %.2e   %.0f s'%(name,w,u,time.time()-t0),flush=True)
print('fields tested',tot)
