"""rough3.py out.json g:L:S:lo:hi:width ...     as rough.py, but sharper: starts from a bracket (lo possible, hi impossible) that an earlier run has found.  A bracket marked with ! is tested first."""
import sys, os, json, time
A=sys.argv[2:]; out=sys.argv[1]; sys.argv=['rough3.py','5.0',out]
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'rough.py')).read())
res=json.load(open(out)) if os.path.exists(out) else []
for a in A:
    test=a.endswith('!'); g2,L,S,lo,hi,w=a.rstrip('!').split(':'); g2,L,S,lo,hi,w=float(g2),int(L),int(S),float(lo),float(hi),float(w); B=tab(L,S); N=B.F(B.idg,.518)[1]; ops=None; steps=[]
    def ask(m):
        r=Gap(B,g2).solve(m,rounds=80,sep=1e-8,tl=7200); ok=bool(r['ok']); steps.append((m,ok,r.get('art'),r.get('rd'),round(time.time()-t0))); print('g %.2f N %d  %.8f'%(g2,N,m),'possible' if ok else 'impossible',r.get('art'),r.get('rd'),'%.0f s'%(time.time()-t0),flush=True); return ok,[(s,d,p) for s,d,p in merge(r['ops'])] if ok else None
    if test:
        while not ask(lo)[0]: hi=lo; lo-=2*w*8
        while ask(hi)[0]: lo=hi; hi+=2*w*8
    while hi-lo>w or ops is None:
        m=(lo+hi)/2 if hi-lo>w else lo; ok,f=ask(m)
        if ok: lo=m; ops=f
        elif m==lo: print('lower end is not possible',m); break
        else: hi=m
    res.append(dict(g=g2,N=N,L=L,lo=lo,hi=hi,steps=steps,fields=ops)); json.dump(res,open(out,'w')); print('END g %.2f N=%d: %.8f .. %.8f'%(g2,N,lo,hi),[(s,round(d,5),float('%.4g'%p)) for s,d,p in (ops or [])][:12],'%.0f s'%(time.time()-t0),flush=True)
