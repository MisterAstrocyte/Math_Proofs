"""python3 verify_one.py [one_assumption.json or two_facts.json]     proves every certificate again with ball arithmetic and checks in exact fractions which sizes of sigma they cover.
(T): every field with spin 2, except the stress tensor (size 3), has size >= 11/2.   (F), only in two_facts.json: every field with spin 4 has size >= 5.02.   Needs python-flint; the tables of blocks are built first if they are missing (about 5 and 10 minutes)."""
import sys, os, json, time; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from onecheck import *
HERE=os.path.dirname(os.path.abspath(__file__)); PR={15:220,19:260}; ES={15:50,19:60}
q=lambda s:(lambda a:fmpq(int(a[0]),int(a[1])))(s.split('/')); fl=lambda x: float(x.p)/float(x.q)
def alpha(z): ctx.prec=1200; al=[arb(int(m))*arb(2)**int(e) for m,e in z['al']]; assert all(x.rad()==0 for x in al); return al
def checker(C,L):
    if L not in C:
        if not os.path.exists(W+f'cells_{L}_{ES[L]}.pkl'): build(L,ES[L],{15:13,19:14}[L],220)
        C[L]=OneChecker(L,ES[L],PR[L]); C[L].cmax=60000
    return C[L]
def main(f):
    d=json.load(open(f)); t0=time.time(); C={}; bad=0; n={15:0,19:0}; I=[]
    for i,z in enumerate(d['cert']):
        L=z['L']; c=checker(C,L); al=alpha(z); ctx.prec=PR[L]; d0,h=q(z['d0']),q(z['h']); assert h>=0; c.G4=fmpq(251,50) if z['only']=='T and F' else fmpq(5); good=c.check(al,d0,h); n[L]+=good; bad+=not good
        if good: I.append((d0-h,d0+h))
        else: print('NOT PROVED',i,z['d0'],z['h'],c.fail,flush=True)
    print('%d certificates proved (%d with 36 equations, %d with 55), %d not   %.0f s'%(n[15]+n[19],n[15],n[19],bad,time.time()-t0))
    I.sort(key=lambda a:-a[1]); lo=hi=I[0][1]
    for a,b in I:
        if b<lo: break
        lo=min(lo,a)
    print('covered without a gap: D_sigma from %s = %.7f to %s = %.4f'%(lo,fl(lo),hi,fl(hi))); print('So: a solution that obeys '+('(T) and (F)' if any(z['only']!='T' for z in d['cert']) else '(T)')+' cannot have D_sigma in this range.'); return bad==0
if __name__=='__main__': sys.exit(0 if main(sys.argv[1] if len(sys.argv)>1 else os.path.join(HERE,'..','one_assumption.json')) else 1)
