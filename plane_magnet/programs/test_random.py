"""test_random.py: random allowed fields, functional values from the power series of the block in z at z=1/2 (no recursion, no S_h, no ball.py)."""
import json,os,random,time
from fractions import Fraction as Fr
import mpmath as mp
mp.mp.dps=30
D=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'certificates.json'))); ix=lambda L: [(m,S-m) for S in range(1,L+1,2) for m in range((S+1)//2)]
def tay(h,s,L):
    """(1-x)^s sum_n (h)_n^2/((2h)_n n!) ((1+x)/2)^(h+n), coefficients of x^0..x^L"""
    o=[mp.mpf(0)]*(L+1)
    if h==0: o[0]=mp.mpf(1)
    else:
        c=mp.mpf(2)**(-h); n=0
        while n<110+3*h:
            b=c
            for m in range(L+1): o[m]+=b; b=b*(h+n-m)/(m+1)
            c=c*(h+n)**2/((2*h+n)*(n+1))/2; n+=1
    b=[mp.mpf(1)]
    for j in range(1,L+1): b.append(b[-1]*(j-1-s)/j)
    return [mp.fsum(b[j]*o[m-j] for j in range(m+1)) for m in range(L+1)]
def val(a,L,A,B): return mp.fsum(mp.mpf(v.numerator)/v.denominator*(A[m]*B[n]+A[n]*B[m]) for (m,n),v in zip(ix(L),a))
random.seed(3); worst=mp.inf; n=0; t0=time.time(); R=60
# random fields
for name,L_ in D.items():
    for q in L_:
        A=[Fr(v) for v in q['a']]; L=q['L']; s0,s1,e0,e1=[float(Fr(v)) for v in q['s']+q['e']]
        for r in range(R):
            s=mp.mpf(random.uniform(s0,s1)); l=random.choice([0,0,0,2,2,4,4,6,8,10,14,20,30]); t=random.choice([0,random.random()**2*4,random.uniform(0,12)])
            if l==0: Dl=random.uniform(e0,e1) if r%2 else 2+t
            else: Dl=(3 if l==2 else l)+t
            h,hb=mp.mpf(Dl+l)/2,mp.mpf(Dl-l)/2; TA,TB=tay(h,s,L),tay(hb,s,L); nn=mp.sqrt(mp.fsum((TA[m]*TB[n_]+TA[n_]*TB[m])**2 for m,n_ in ix(L))); v=val(A,L,TA,TB)/nn; n+=1
            if v<worst: worst=v; at=(name,q['s'],q['e'],float(s),l,Dl)
print('random fields tested',n,' smallest relative value',mp.nstr(worst,5),at,' %.0f s'%(time.time()-t0))
