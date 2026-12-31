"""right_side.py out.json   ordinary numbers: is there anything allowed to the right of the ends?  And do scalars between 1/2 and 1 change the ends?
Space, gap g = 5 or 4 behind the stress tensor, all fields that unitarity allows (spin 0 from size 1/2 on).  For 21, 36 and 55 equations: the end (bracket), then a grid of sizes to the right of it."""
import sys, json, time, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from boot import *
import pickle, boot
t0=time.time(); res=[]
class Gap(Prob):
    def __init__(s,B,g2):
        Prob.__init__(s,B); D=np.array(s.D); l=np.array(s.l); keep=np.array([not (l[i]==2 and abs(D[i]-3)>1e-9 and D[i]<g2-1e-12) for i in range(len(D))]); g=s.g[keep]; s.D=[float(x) for x in D[keep]]; s.l=[int(x) for x in l[keep]]
        add=[g2+x for x in (0.,.0005,.002,.005,.01,.02)]; s.g=np.concatenate([g,blocks(B.nu,add,[2]*6,B.L,B.nmax)]); s.D+=add; s.l+=[2]*6; s.iT=[i for i in range(len(s.D)) if s.l[i]==2 and abs(s.D[i]-3)<1e-9][0]
def tab(L,Sp):
    f=f"{W}/all_{L}_{Sp}_.pkl"
    if os.path.exists(f): return pickle.load(open(f,'rb'))
    b=Boot(L,Sp,g0=.501); pickle.dump(b,open(f,'wb')); print('table',L,Sp,'%.0f s'%(time.time()-t0),flush=True); return b
known={(5.,21):.5216027,(4.,21):.5276095,(5.,36):.5188639,(4.,36):.5197815,(5.,55):.5184518,(4.,55):.5188450}
for L,Sp in ((11,40),(15,50),(19,60)):
    B=tab(L,Sp); N=B.F(B.idg,.518)[1]
    for g in (5.,4.):
        def ask(m):
            r=Gap(B,g).solve(m,rounds=80,sep=1e-7,tl=1800); return bool(r['ok']),r.get('art'),r.get('ops')
        k=known[g,N]; lo=k-2e-6; hi=k+2e-6; w=2e-6
        while not ask(lo)[0]: hi=lo; lo-=1e-5
        while True:
            ok,art,ops=ask(hi)
            if not ok: break
            lo=hi; hi+=1e-5
        while hi-lo>w:
            m=(lo+hi)/2; ok,art,ops=ask(m)
            if ok: lo=m; keepops=ops
            else: hi=m
        print('gap %.0f  %d equations  all scalars: end %.7f .. %.7f   with scalars from 1 on: %.7f   %.0f s'%(g,N,lo,hi,k,time.time()-t0),flush=True)
        top=.76 if g==5 else .72; grid=[]; s=hi+2e-4
        while s<top: grid.append(s); s=hi+(s-hi)*1.6+2e-4
        grid.append(top); right=[]
        for s in grid: ok,art,ops=ask(s); right.append((s,ok,art)); print('    %.5f'%s,'possible' if ok else 'impossible',art,'%.0f s'%(time.time()-t0),flush=True)
        res.append(dict(g=g,N=N,lo=lo,hi=hi,scalars_from_1=k,right=right)); json.dump(res,open(sys.argv[1],'w'))
