"""rough_plane.py out.json g:L:S:lo:hi:width ...     control in the plane (two dimensions), where the exact answer is known: right end of the street for a rough gap g behind the stress tensor (spin 2, size 2 in the plane).
Same program as for space (blocks from the same recursion, with dimension 2), same simplex method.  The flat magnet has sigma = 1/8, epsilon = 1, second spin 0 field 4, second spin 2 field 6, first spin 4 field 4 (global blocks).
Fields with spin 0 have size >= 0.5.  hi = 0: start from the ends already found for the same or a smaller gap."""
import sys, json, time, os; HERE=os.path.dirname(os.path.abspath(__file__))+'/'; sys.path.insert(0,HERE)
from boot import *
import pickle, boot
out=sys.argv[1]; t0=time.time(); res=json.load(open(out)) if os.path.exists(out) else []
class Gap(Prob):
    def __init__(s,B,g2):
        s.B=B; s.D=list(map(float,B.D)); s.l=list(map(int,B.l)); s.g=B.g.copy(); s.bas=None; s.first=True; D=np.array(s.D); l=np.array(s.l); keep=np.array([not (l[i]==2 and abs(D[i]-2)>1e-9 and D[i]<g2-1e-12) for i in range(len(D))]); g=s.g[keep]; s.D=[float(x) for x in D[keep]]; s.l=[int(x) for x in l[keep]]
        add=[g2+x for x in (0.,.0005,.002,.005,.01,.02)]; s.g=np.concatenate([g,blocks(B.nu,add,[2]*6,B.L,B.nmax)]); s.D+=add; s.l+=[2]*6; s.iT=[i for i in range(len(s.D)) if s.l[i]==2 and abs(s.D[i]-2)<1e-9][0]
def tab(L,S):
    f=f"{W}/flat_{L}_{S}_.pkl"
    if os.path.exists(f): return pickle.load(open(f,'rb'))
    t=time.time(); b=Boot(L,S,g0=.5,nu=0.); pickle.dump(b,open(f,'wb')); print('table',L,S,'%.0f s'%(time.time()-t),flush=True); return b
for a in sys.argv[2:]:
    g2,L,S,lo,hi,w=a.split(':'); g2,L,S,lo,hi,w=float(g2),int(L),int(S),float(lo),float(hi),float(w); B=tab(L,S); N=B.F(B.idg,.125)[1]; ops=None
    if hi==0: hi=min(r['hi'] for r in res if r['g']<=g2)       # a smaller gap or fewer equations: the end can only be further right
    def ask(m):
        r=Gap(B,g2).solve(m,rounds=80,sep=1e-8,tl=5400); ok=bool(r['ok']); print('g %.2f N %d  %.8f'%(g2,N,m),'possible' if ok else 'impossible',r.get('art'),r.get('rd'),'%.0f s'%(time.time()-t0),flush=True); return ok,[(s,d,p) for s,d,p in merge(r['ops'])] if ok else None
    while hi-lo>w or ops is None:
        m=(lo+hi)/2 if hi-lo>w else lo; ok,f=ask(m)
        if ok: lo=m; ops=f
        elif m==lo: print('lower end is not possible',m); break
        else: hi=m
    res.append(dict(g=g2,N=N,L=L,lo=lo,hi=hi,fields=ops)); json.dump(res,open(out,'w')); print('END g %.2f N=%d: %.8f .. %.8f'%(g2,N,lo,hi),[(s,round(d,5),float('%.4g'%p)) for s,d,p in (ops or [])][:14],'%.0f s'%(time.time()-t0),flush=True)
