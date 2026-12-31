"""rough.py g out.json L:S:width L:S:width ...     ordinary numbers (about 30 digits, simplex method): right end of the street for a rough gap g behind the stress tensor, for more and more equations.
All fields with spin 0 have size >= 1, nothing is said about spin 4.  An end that is impossible with fewer equations stays impossible with more, so every bracket starts from the last one."""
import sys, json, time, os; HERE=os.path.dirname(os.path.abspath(__file__))+'/'; sys.path.insert(0,HERE)
from boot import *
import pickle, boot
g2=float(sys.argv[1]); out=sys.argv[2]; t0=time.time(); hi=.53; lo0=.51816; res=[]
class Gap(Prob):
    def __init__(s,B,g2):
        Prob.__init__(s,B); D=np.array(s.D); l=np.array(s.l); keep=np.array([not (l[i]==2 and abs(D[i]-3)>1e-9 and D[i]<g2-1e-12) for i in range(len(D))]); g=s.g[keep]; s.D=[float(x) for x in D[keep]]; s.l=[int(x) for x in l[keep]]
        add=[g2+x for x in (0.,.0005,.002,.005,.01,.02)]; s.g=np.concatenate([g,blocks(B.nu,add,[2]*6,B.L,B.nmax)]); s.D+=add; s.l+=[2]*6; s.iT=[i for i in range(len(s.D)) if s.l[i]==2 and abs(s.D[i]-3)<1e-9][0]
def tab(L,S):
    f=f"{W}/table_{L}_{S}_.pkl"
    if os.path.exists(f): return pickle.load(open(f,'rb'))
    t=time.time(); b=Boot(L,S); pickle.dump(b,open(f,'wb')); print('table',L,S,'%.0f s'%(time.time()-t),flush=True); return b
for a in sys.argv[3:]:
    if a.startswith('hi='): hi=float(a[3:]); continue
    if a.startswith('lo='): lo0=float(a[3:]); continue
    L,S,w=a.split(':'); L,S,w=int(L),int(S),float(w); B=tab(L,S); N=B.F(B.idg,.518)[1]; lo=lo0; ops=None; seen=False; steps=[]
    while hi-lo>w or not seen:
        m=(lo+hi)/2 if hi-lo>w else lo-w; r=Gap(B,g2).solve(m,rounds=80,sep=1e-7,tl=5400); ok=bool(r['ok']); steps.append((m,ok,r.get('art'),r.get('rd'),round(time.time()-t0))); print('g %.2f N %d  %.7f'%(g2,N,m),'possible' if ok else 'impossible',r.get('art'),r.get('rd'),'%.0f s'%(time.time()-t0),flush=True)
        if ok: lo=m; seen=True; ops=[(s,d,p) for s,d,p in merge(r['ops'])]
        else:
            hi=m
            if lo>=hi: lo=hi-4*w
    res.append(dict(g=g2,N=N,L=L,lo=lo,hi=hi,steps=steps,fields=ops)); json.dump(res,open(out,'w')); print('END g %.2f N=%d: %.7f .. %.7f'%(g2,N,lo,hi),[(s,round(d,4),float('%.3g'%p)) for s,d,p in ops][:16],'%.0f s'%(time.time()-t0),flush=True)
