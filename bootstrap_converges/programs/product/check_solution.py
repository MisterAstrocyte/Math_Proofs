"""check_solution.py product_ends.json     are the solutions of the product tests also solutions of the crossing equation itself?
The stored fields are put into the crossing equation at places in the square.  The blocks come from another program than the tests: in space sums over layers (space.py), in the plane 2F1."""
import os, sys, json, math, numpy as np
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from space import block
from scipy.special import hyp2f1
k=lambda h,z:z**h*hyp2f1(h,h,2*h,z)
def flat(D,l,z,b): h,g=(D-l)/2,(D+l)/2; return k(h,z)*k(g,b)+k(g,z)*k(h,b)
pts=[(.5,.5),(.55,.55),(.6,.6),(.6,.5),(.7,.5),(.7,.7),(.8,.5),(.8,.8),(.9,.6),(.9,.9)]; Z=np.array([p[0] for p in pts]); B=np.array([p[1] for p in pts])
print('left minus right side of the crossing equation, divided by the left side, at',pts[1:])
for r in json.load(open(sys.argv[1]))['ends']:
    s=r['lo']; f=block if r['dimension']==3 else flat; u=((1-Z)*(1-B))**s; v=(Z*B)**s; G=1+sum(p*f(D,l,Z,B) for l,D,p in r['solution']); H=1+sum(p*f(D,l,1-Z,1-B) for l,D,p in r['solution'])
    print('dimension %d gap %g, %3d tests:'%(r['dimension'],r['gap'],r['N']),' '.join('%8.1e'%x for x in ((u*G-v*H)/(u*G))[1:]))
