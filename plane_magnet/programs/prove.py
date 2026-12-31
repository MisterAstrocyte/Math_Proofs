"""prove.py: the computer part of the proof.  Reads certificates.json, proves every certificate again in ball arithmetic (ball.py) and proves that the boxes cover the regions without gaps (fractions).
Statement for a certificate with box [s0,s1] x [e0,e1] and number c0:  for s in (s0,s1] no solution of the crossing equation of <ssss> has
  one scalar with size in [e0,e1], other scalars >= 2, spin 2: T and then >= G2 (3, or 5/2 in the list gap25), spin 4,6,...: anything that unitarity allows,  and central charge >= c0."""
import json,sys,os,time
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from flint import fmpq
import ball as bl
q=lambda t: fmpq(Fr(t).numerator,Fr(t).denominator)
D=json.load(open(os.path.dirname(os.path.abspath(__file__))+'/certificates.json')); T={}; ok_all=True; t0=time.time()
def covered(B,R):
    """does the union of the closed boxes B contain the closed box R?  (grid of all corners)"""
    xs=sorted({x for b in B for x in b[:2]}|set(R[:2])); ys=sorted({y for b in B for y in b[2:]}|set(R[2:])); xs=[x for x in xs if R[0]<=x<=R[1]]; ys=[y for y in ys if R[2]<=y<=R[3]]
    return all(any(b[0]<=x0 and x1<=b[1] and b[2]<=y0 and y1<=b[3] for b in B) for x0,x1 in zip(xs,xs[1:]) for y0,y1 in zip(ys,ys[1:]))
for name,L_ in D.items():
    for c in L_:
        key=(c['L'],c['H'])
        if key not in T: T[key]=bl.Checker(bl.Table(*key))
        C=T[key]; ok=C.check([q(v) for v in c['a']],q(c['s'][0]),q(c['s'][1]),q(c['e'][0]),q(c['e'][1]),q(c['c0']),q(c['G0']),q(c['G2'])); ok_all&=ok
        print('%-6s L=%2d numbers %2d  s in [%s,%s]  e in [%s,%s]  c < %s : %s  (%d boxes, %.0f s)'%(name,c['L'],len(c['a']),*c['s'],*c['e'],c['c0'],'PROVED' if ok else 'FAILED '+str(C.fail),C.cnt,time.time()-t0),flush=True)
bx=lambda name,cm: [tuple(Fr(x) for x in c['s']+c['e']) for c in D[name] if Fr(c['c0'])<=cm]
c1=covered(bx('small',Fr(7,10)),(Fr(3,25),Fr(13,100),Fr(9,10),Fr(2))); c2=covered(bx('box1',Fr(7,10)),(Fr(0),Fr(3,20),Fr(9,10),Fr(2)))
c3=covered(bx('box2',Fr(6,7)),(Fr(3,20),Fr(195,1000),Fr(1),Fr(2))) and covered(bx('box2',Fr(6,7)),(Fr(195,1000),Fr(1,5),Fr(11,10),Fr(2))) and covered(bx('box2',Fr(25,28)),(Fr(3,20),Fr(1,5),Fr(1),Fr(2)))
c4=covered(bx('ext',Fr(7,10)),(Fr(0),Fr(1,10),Fr(1,2),Fr(9,10))) and covered(bx('ext',Fr(7,10)),(Fr(1,10),Fr(13,100),Fr(3,4),Fr(9,10))); c5=covered(bx('gap25',Fr(7,10)),(Fr(3,25),Fr(13,100),Fr(9,10),Fr(2))) and all(Fr(c['G2'])==Fr(5,2) for c in D['gap25']) and all(Fr(c['G2'])==3 for n in ('small','box1','ext','box2') for c in D[n]) and all(Fr(c['G0'])==2 for n in D for c in D[n])
print('all certificates proved:',ok_all); print('extension [0,1/10]x[1/2,9/10] and [1/10,13/100]x[3/4,9/10] covered, c<7/10:',c4); print('gap 5/2: [3/25,13/100]x[9/10,2] covered, c<7/10; all gaps as stated:',c5); print('small box [3/25,13/100]x[9/10,2] covered, c<7/10:',c1); print('box 1 [0,3/20]x[9/10,2] covered, c<7/10:',c2); print('box 2 [3/20,1/5]x[1,2] covered, c<6/7 (on [39/200,1/5]x[1,11/10]: c<25/28):',c3); print('time %.0f s'%(time.time()-t0))
