"""python3 verify_new.py file.json [file.json ...]     proves every certificate of the new kind again with ball arithmetic (newcheck.py) and checks in exact fractions which sizes of sigma they cover.
(T): every field with spin 2, except the stress tensor (size 3), has size >= 11/2.   (F): every field with spin 4 has size >= G4 (the number stands in each certificate; 5 means: no assumption).
Needs python-flint.  Tables that are missing are built first (fast.py: about 10 minutes for 55 equations and 25 minutes for 78, on two cores)."""
import sys, os, json, time; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from newcheck import *
from fast import fbuild
fl=lambda x: float(x.p)/float(x.q); KT={19:(120,17,260),23:(140,17,260),27:(160,18,280)}
def checker(C,L):
    if L not in C:
        ES,K,pr=KT[L]
        if not os.path.exists(W+f'fast_{L}_{ES}.pkl'): fbuild(L,ES,K,pr)
        C[L]=NewChecker(L,ES,pr)
    return C[L]
def load(z):
    ctx.prec=2000; a0,a1=arbs(z['a0']),arbs(z['a1']) if z['a1'] else None; assert all(x.rad()==0 for x in a0+(a1 or [])); return a0,a1
def strip(B):
    """certificates with a range for the size De of the one field without spin below 3: what they leave open, column by column (exact fractions).
    A range from e0+k0(ds-d0) to e1+k1(ds-d0) is excluded.  All borders are straight lines, so it is enough to compare them at both ends of a column."""
    col=sorted({(b[0],b[1]) for b in B}); assert all(a[0]+a[1]==b[0]-b[1] for a,b in zip(col,col[1:])),'columns do not join'; print('one field with spin 0 below 3, spin 2 behind T from %s on, spin 4 from %s on: its size De for'%B[0][3])
    for d0,h in col:
        R=[(b[2][0]-b[2][1]*h,b[2][0]+b[2][1]*h,b[2][2]-b[2][3]*h,b[2][2]+b[2][3]*h) for b in B if (b[0],b[1])==(d0,h)]
        x=(fmpq(1,2),fmpq(1,2)); y=(fmpq(3),fmpq(3)); go=True
        while go:                                        # push the excluded part upwards from 1/2 and downwards from 3
            go=False
            for l0,r0,l1,r1 in R:
                if l0<=x[0] and r0<=x[1] and l1>=x[0] and r1>=x[1] and (l1,r1)!=x: x=(l1,r1); go=True
                if l1>=y[0] and r1>=y[1] and l0<=y[0] and r0<=y[1] and (l0,r0)!=y: y=(l0,r0); go=True
        print('  size of sigma %.6f..%.6f:  De between %.6f and %.6f at the left end, %.6f and %.6f at the right end'%(fl(d0-h),fl(d0+h),fl(x[0]),fl(y[0]),fl(x[1]),fl(y[1])))
def main(files):
    C={}; t0=time.time(); bad=0; n={}; I=[]; B=[]
    for f in files:
        for i,z in enumerate(json.load(open(f))['cert']):
            L=z['L']; c=checker(C,L); a0,a1=load(z); ctx.prec=KT[L][2]; d0,h=dec2f(z['d0']),dec2f(z['h']); assert h>=0 and z['ES']==c.ES; c.G2,c.G4,c.G0=(dec2f(z[k]) for k in ('g2','g4','g0')); c.eb=tuple(dec2f(v) for v in z['eb']) if z.get('eb') else None; good=c.check(a0,a1,d0,h); n[L]=n.get(L,0)+good; bad+=not good
            if good: (B if c.eb else I).append((d0-h,d0+h,(z['g2'],z['g4'],z['g0'])) if not c.eb else (d0,h,c.eb,(z['g2'],z['g4'])))
            else: print('NOT PROVED',f,i,z['d0'],z['h'],c.fails[:3],flush=True)
    print('%d certificates proved (%s), %d not   %.0f s'%(sum(n.values()),', '.join('%d with %d equations'%(v,{19:55,23:78,27:105}[k]) for k,v in sorted(n.items())),bad,time.time()-t0))
    for g in sorted({x[2] for x in I}):
        J=sorted((a,b) for a,b,k in I if k==g); lo,hi=J[0]; parts=[]
        for a,b in J[1:]:
            if a<=hi: hi=max(hi,b)
            else: parts.append((lo,hi)); lo,hi=a,b
        parts.append((lo,hi)); print('fields with spin 2 behind T from %s on, spin 4 from %s on, spin 0 from %s on: no solution for '%g+' and '.join('%s = %.8f <= size of sigma <= %s = %.8f'%(a,fl(a),b,fl(b)) for a,b in parts))
    if B: strip(B)
    return bad==0
if __name__=='__main__': sys.exit(0 if main(sys.argv[1:]) else 1)
