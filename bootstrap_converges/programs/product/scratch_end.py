"""scratch_end.py out.json M g lo hi table width     one end in space; every size of sigma is solved from scratch (slower than ends.py, but the simplex program does not stall for many tests)
lo, hi: first guess, moved if wrong; the bracket is halved until it is narrower than width.  Saved after every step."""
import os, sys, json, time
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from street4 import *
MAG=.5181488023
out,M,g,lo,hi,f,width=sys.argv[1],int(sys.argv[2]),float(sys.argv[3]),float(sys.argv[4]),float(sys.argv[5]),sys.argv[6],float(sys.argv[7])
S=Street(Fun(f).cut(M),3,g,g0=.5); log=[]; low=top=None; t0=time.time()
def go(s):
    r=S.solve(s,early=False,rounds=40,most=12000,late=6); log.append((s,bool(r['ok']) if r['ok'] is not None else None,r.get('art'),r.get('rd'),r.get('time')))
    print('   %.10f  %.3e'%(s,s-MAG),'possible' if r['ok'] else 'excluded, art %.3e'%r['art'],'rounds',r.get('rd'),'steps',r.get('its'),'%.0f s'%(time.time()-t0),flush=True); return r
def save():
    if low and top: json.dump(dict(dim=3,M=M,N=S.F.N,g=g,lo=lo,hi=hi,fields=low['fields'],fields_top=top['fields'],al=[float(x) for x in top['al']],log=log,points=[[float(d),int(l)] for d,l in low['basis']]),open(out,'w'))
while hi-lo>width or low is None or top is None:
    s=(lo+hi)/2 if hi-lo>width else (lo if low is None else hi); r=go(s)
    if r['ok']:
        low=r
        if s==hi: hi=s+width
        lo=s
    else:
        top=r
        if s==lo: lo=s-width
        hi=s
    save()
print('M %d gap %.3f end %.10f .. %.10f  above the magnet by %.4e .. %.4e  %.0f s'%(M,g,lo,hi,lo-MAG,hi-MAG,time.time()-t0),flush=True)
