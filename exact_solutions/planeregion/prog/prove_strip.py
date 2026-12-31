"""prove_strip.py: covers 0.125 <= s <= 0.150 by 250 intervals; on each one strip.prove shows a_n^(4) > 0 for all n >= 1 at the point P_s (street, e = e_3, e_4 = 8/3).
usage: python prove_strip.py            all intervals (about 2 minutes), writes ../data/strip_intervals.json
       python prove_strip.py 0 5        only the intervals number 0 ... 4 (test, nothing is written)"""
import os as _os, sys as _sys; _sys.path.insert(0,_os.path.dirname(_os.path.abspath(__file__)))   # the modules lie next to this file
import sys, json, time, pathlib
from fractions import Fraction as Fr
from flint import arb, fmpq
import strip
t=time.time(); todo=[(Fr(125,1000)+Fr(k,10000),Fr(125,1000)+Fr(k+1,10000)) for k in range(*(map(int,sys.argv[1:3]) if len(sys.argv)>2 else (0,250)))]; done=[]; bad=[]
while todo:
    a,b=todo.pop(0); m=(a+b)/2; r=(b-a)/2; ok=False
    for nb,x0 in ((3,'0.002'),(2,'0.002')):
        try: ok,msg=strip.prove(arb(fmpq(m.numerator,m.denominator)),float(r)*1.0000001,nb,x0)
        except Exception as ex: ok,msg=False,type(ex).__name__
        if ok: done.append((str(a),str(b),nb,x0,msg)); break
    if not ok:
        if r<Fr(1,10**6): bad.append((str(a),str(b),msg)); continue
        todo=[(a,m),(m,b)]+todo
print('intervals proved',len(done),'not proved',len(bad),bad[:3],'%.0fs'%(time.time()-t)); print('covered from',done[0][0],'to',done[-1][1],'without gaps:',all(done[i][1]==done[i+1][0] for i in range(len(done)-1)))
if len(sys.argv)<3: json.dump(dict(proved=done,bad=bad),open(pathlib.Path(__file__).resolve().parent.parent/'data'/'strip_intervals.json','w'))
