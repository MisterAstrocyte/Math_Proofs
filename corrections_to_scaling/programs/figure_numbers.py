# The twelve values behind the line of Figure 1(b): strength B of the first correction for the spins 1,0,-1 (weights 1/2,g,1/2)
# against the share g/(1+g) of empty atoms.  Ordinary high-precision arithmetic without a proof, about one minute.
import os; os.chdir(os.path.dirname(os.path.abspath(__file__)))
import json
from orbit import *
from spec import dy
import spec
d=json.load(open('data_72.json')); O=Orb(60,400); ONE=O.ONE
H=[Fr(dy(x),spec.ONE) for x in d['h'][:4]]; qs=2*H[2]*H[0]/H[1]**2; l2=Fr(dy(d['lam0'][2]),spec.ONE)
for P in (0,100,200,300,400,500,600,650,700,750,800,825):
    P=Fr(P,1000); g=P/(1-P); lo,hi=Fr(1),Fr(4)
    for i in range(100):                                  # critical temperature by bisection
        m=Fr(int((lo+hi)/2*2**110),2**110); h=O.start([1,0],[1,g],m)
        for j in range(170):
            h=O.step(h); x=h[1]/ONE
            if x>0.62: hi=m;break
            if x<0.2: lo=m;break
        if hi-lo<Fr(1,10**24): break
    h=O.start([1,0],[1,g],(lo+hi)/2); B={}
    for n in range(1,37):
        h=O.step(h)
        if n in (24,36): B[n]=(Fr(2*int(h[2])*int(h[0]),int(h[1])**2)-qs)/l2**n
    t=l2**12; print('%.3f  beta_c = %.12f  B = %.6f'%(float(P),float((lo+hi)/2),float((B[36]-B[24]*t)/(1-t))),flush=True)
