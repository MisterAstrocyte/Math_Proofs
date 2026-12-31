"""python3 verify_weight.py weight.json     proves the weight certificates (Theorem 8 of the paper) again with ball arithmetic and checks in exact fractions which sizes of sigma they cover.  Needs python-flint; the table cells_15_50.pkl is built first if it is missing (about 5 minutes)."""
import sys, os, json, time; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from weightcheck import *
PR={15:220,19:260}; ES={15:50,19:60}; q=lambda s: fmpq(*(int(x) for x in (s.split('/')+['1'])[:2])); fl=lambda x: float(x.p)/float(x.q)
def main(f):
    t0=time.time(); C={}; I=[]; bad=0
    for i,z in enumerate(json.load(open(f))['cert']):
        L=z['L']
        if L not in C:
            if not os.path.exists(W+f'cells_{L}_{ES[L]}.pkl'): build(L,ES[L],{15:13,19:14}[L],220)
            C[L]=WeightChecker(L,ES[L],PR[L]); C[L].cmax=60000
        c=C[L]; ctx.prec=1200; al=[arb(int(m))*arb(2)**int(e) for m,e in z['al']]; assert all(x.rad()==0 for x in al); ctx.prec=PR[L]; c.G2=q(z['g2']); d0,h=q(z['d0']),q(z['h']); assert h>=0; good=c.check(al,d0,h); bad+=not good; v=c.idval
        print('sigma from %s to %s: %s   value on the field 1 between %.2f and %.2f'%(d0-h,d0+h,'positive on every field' if good else 'NOT PROVED '+str(c.fail),float(v.lower()),float(v.upper())),flush=True)
        if good: I.append((d0-h,d0+h,z['g2']))
    I.sort(key=lambda a: a[0]); lo,hi=I[0][:2]
    for a,b,_ in I[1:]:
        assert a<=hi,'gap in the cover'; hi=max(hi,b)
    print('%d certificates proved, %d not; spin 2 from %s on; covered without a gap: size of sigma from %s to %s   %.0f s'%(len(I),bad,sorted({x[2] for x in I}),lo,hi,time.time()-t0)); return bad==0
if __name__=='__main__': sys.exit(0 if main(sys.argv[1]) else 1)
