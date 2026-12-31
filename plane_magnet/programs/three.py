"""three.py (ordinary numbers): how far from the magnet (1/8,1) can one go in the (s,e) plane?  t = largest step in units (ds,de) = t (.01 cos, .05 sin)
A: the first equations of <ssss> have a solution (any c).   B: ... with c >= f(s/2) (level 2 of sigma).  C: ... and c >= f(e/2) (level 2 of epsilon).  f(h)=2h(5-8h)/(2h+1)"""
import sys,time,os,json; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, lpc
f=lambda h: 2*h*(5-8*h)/(2*h+1)
L,G2=int(sys.argv[1]),float(sys.argv[2]); q=lpc.LP(L,G2=G2); t0=time.time(); memo={}
def cm(t,a):
    k=(round(t,9),a)
    if k not in memo:
        s,e=.125+.01*t*np.cos(a),1+.05*t*np.sin(a); memo[k]=q.cmax(s,e)
    return memo[k],.125+.01*t*np.cos(a),1+.05*t*np.sin(a)
def ok(t,a,mode):
    c,s,e=cm(t,a); lo=1e-9 if mode=='A' else f(s/2)-2e-5 if mode=='B' else max(f(s/2),f(e/2))-2e-5
    return c>=lo
out={}
for d in range(0,360,30):
    a=np.deg2rad(d); r=[]
    for mode in 'ABC':
        lo,hi=0.,None; t=.01
        while t<4 and ok(t,a,mode): lo=t; t*=2
        if t>=4: r.append(9.99); continue
        hi=t
        for _ in range(7):
            m=(lo+hi)/2
            if ok(m,a,mode): lo=m
            else: hi=m
        r.append(lo)
    out[d]=r; print('L',L,'G2',G2,'direction',d,' A %.4f  B %.4f  C %.4f   %.0f s'%(*r,time.time()-t0),flush=True)
json.dump(out,open(os.path.dirname(os.path.abspath(__file__))+'/three_%d_%s.json'%(L,sys.argv[2]),'w'))
