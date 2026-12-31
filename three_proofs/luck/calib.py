"""calib.py L w   calibration of the random tail in the plane against exactly known theories (sigma=phi_12, epsilon=phi_13, real m >= 3; T couples like s:e, other spin 2 fields >= 3).
At the true s: law of e on a grid that zooms in; level = share of the cloud that is more probable than the true e (inside the 68 % region if level < .68).  Calibrated would mean: levels spread evenly over 0 ... 1."""
from tail import *
t0=time.time(); L=int(sys.argv[1]); w=float(sys.argv[2]); X=[x for x in json.load(open('./exact_m.json')) if x['m'] not in (30.,)]; F=Room(L,d=2,ref=(.16,1.1),G0=2.,G2=3.,dens=.3); M=Tail(F,w=w); out=[]
for x in sorted(X,key=lambda x:x['m']):
    s,e=x['s'],x['e']; a,b=max(e-.4,.55),e+.3
    for z in range(3):
        g=np.linspace(a,b,17); lz=np.array([M.evidence(s,q) for q in g]); i=int(np.argmax(lz)); k=np.flatnonzero(lz>lz.max()-10)
        if z<2: h=g[1]-g[0]; a,b=max(g[k[0]]-h,.5),g[k[-1]]+h
    f=np.linspace(g[0],g[-1],2001); y=np.interp(f,g,lz) if len(g)<4 else __import__('scipy.interpolate',fromlist=['x']).CubicSpline(g,lz)(f); p=np.exp(y-y.max()); p/=p.sum(); m=(p*f).sum(); sd=np.sqrt((p*(f-m)**2).sum()); le=M.evidence(s,e); lev=float(p[y>le].sum()); out.append(dict(m=x['m'],s=s,e=e,mean=float(m),sd=float(sd),level=lev,dlnZ=float(y.max()-le),L=L,w=w)); print('L %d w %.1f m %6.3f s %.4f: e = %.4f +- %.4f, true %.4f, off by %+.1f sd, ln Z %.1f below the peak, level %.3f  %.0f s'%(L,w,x['m'],s,m,sd,e,(e-m)/sd,y.max()-le,lev,time.time()-t0),flush=True)
n=sum(o['level']<.68 for o in out); n2=sum(o['level']<.95 for o in out); print('inside the 68 %% region: %d of %d, inside 95 %%: %d'%(n,len(out),n2)); fn='./calib.json'; o=json.load(open(fn)) if os.path.exists(fn) else []; json.dump(o+out,open(fn,'w'))
