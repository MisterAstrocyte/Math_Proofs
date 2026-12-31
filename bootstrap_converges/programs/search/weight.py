"""weight.py out.json 15 G2 a-b a-b ...   weight certificates: a functional that is > 0 on EVERY allowed field (no condition on the field 1), for all sizes of sigma in a range.
Meaning: 0 = a(1) + sum P a(D,l) then limits the total weight of all fields of every solution by one number, also for the solutions of the first N equations.
Search with ordinary numbers (OneFinder), proof with balls (OneChecker without the test of the field 1).  A range that does not go in one piece is cut in two."""
import sys, os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); sys.path.insert(1,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from onefind import *
from weightcheck import WeightChecker
if __name__=='__main__':
    f=sys.argv[1]; L=int(sys.argv[2]); g2=dec2(sys.argv[3]); todo=[tuple(dec2(v) for v in a.split('-')) for a in sys.argv[4:]][::-1]; t0=time.time(); ctx.prec=PR[L][0]; ES={15:50,19:60}[L]; F=OneFinder(L,ES).ready(); C=WeightChecker(L,ES,PR[L][1]); F.g2=fl(g2); C.G2=g2; F.id0=F.blk(0,3.+1e-12); print(F.N,'equations, ready %.0f s'%(time.time()-t0),flush=True); out=[]; bad=[]
    while todo:
        a,b=todo.pop(); d0,h=(a+b)/2,(b-a)/2; al,t,q=prove1(F,C,L,d0,h)
        if al is not None: out.append(dict(L=L,d0=st(d0),h=st(h),g2=st(g2),only='weight',al=[[int(z) for z in u.man_exp()] for u in al],t=float(t))); print('ds %.5f..%.5f PROVED  t %.1e  rounds %d  value on the field 1: %s  %.0f s'%(fl(a),fl(b),t,q,C.idval.str(5),time.time()-t0),flush=True)
        elif fl(b-a)<1e-3: bad.append([st(a),st(b)]); print('ds %.5f..%.5f open  t %.1e fail %s  %.0f s'%(fl(a),fl(b),t,str(C.fail)[:50],time.time()-t0),flush=True)
        else: m=(a+b)/2; todo+=[(a,m),(m,b)]; print('   cut %.5f..%.5f  t %.1e fail %s  %.0f s'%(fl(a),fl(b),t,str(C.fail)[:50],time.time()-t0),flush=True)
        json.dump(dict(cert=out,bad=bad),open(f,'w'))
    print('weight certificates',len(out),'open',len(bad),'%.0f s'%(time.time()-t0))
