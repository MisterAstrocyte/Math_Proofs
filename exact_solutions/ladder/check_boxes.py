"""check_boxes.py: checks with exact fractions that the 663 boxes and the 13 strips cover 5/4 <= e <= 7/4, 0 < g <= 3/4 without a gap.
With a number k as argument it also proves k randomly chosen boxes again.   python3 check_boxes.py 20"""
import os; HERE=os.path.dirname(os.path.abspath(__file__))
import json, sys, random; sys.path.insert(0,HERE)
from fractions import Fraction as Fr
B=[]
for f in 'abc':
    j=json.load(open(HERE+f'/cover_{f}.json')); assert not j['bad'] and not j['open']; B+=[[Fr(x) for x in b[:4]]+[b[4:]] for b in j['boxes']]
E=sorted({x for b in B for x in b[:2]}); G=sorted({x for b in B for x in b[2:4]}); gaps=0
for i in range(len(G)-1):          # every horizontal stripe between two neighbouring values of g
    x=E[0]
    for a,c in sorted((b[0],b[1]) for b in B if b[2]<=G[i] and b[3]>=G[i+1]):
        if a<=x: x=max(x,c)
    gaps+=x<E[-1]
S=json.load(open(HERE+'/strip.json')); x=Fr(5,4)
for r in S: assert Fr(r['e0'])<=x and Fr(r['g1'])==G[0]; x=max(x,Fr(r['e1']))
print(len(B),'boxes: e from',E[0],'to',E[-1],', g from',G[0],'to',G[-1],', gaps:',gaps,'  ',len(S),'strips 0 < g <=',S[0]['g1'],', e up to',x)
print('largest contraction constant %.3f'%max(b[4][7] for b in B),' largest gam_1 %.4f'%max(b[4][0]+b[4][1] for b in B),' smallest P_1 %.4f'%min(b[4][2]-b[4][3] for b in B),' ALL COVERED' if gaps==0 and E[0]==Fr(5,4) and E[-1]==Fr(7,4) and G[-1]==Fr(3,4) and x>=Fr(7,4) else ' NOT COVERED')
if len(sys.argv)>1:
    import region as R; from flint import fmpq
    q=lambda x: fmpq(x.numerator,x.denominator); ok=0; L=random.Random(1).sample(B,int(sys.argv[1]))
    for b in L: ok+=R.box(*[q(x) for x in b[:4]]) is not None
    print('proved again:',ok,'of',len(L))
