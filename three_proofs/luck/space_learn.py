"""space_learn.py out.json seconds seed [T]    the walker whose step length learns, in space, with real tests from blind starts in the box .5005<=s<=.6, 1<=e<=1.7 (75 equations).
Rule as in compass.py: a random step (two Gaussian numbers times l); l grows by 1.5 after a fall of the distance and shrinks by 1.5^(-1/4) after a rise; a rise of ln d by x is accepted with probability exp(-x/T).
Allowed fields: T couples like s:e, other spin 2 fields >= 5.5, spin 4 >= 5.0226, sigma and epsilon the only scalars below 3.  A win = distance < 3e-9.  At most 500 tests per start."""
import sys,time,json,os; sys.path.insert(0,'.'); t0=time.time()
from room import *
out,LIM,seed=sys.argv[1],float(sys.argv[2]),int(sys.argv[3]); T=float(sys.argv[4]) if len(sys.argv)>4 else .3; GOAL=3e-9; BOX=np.array([.5005,.6,1.,1.7]); W=np.array([BOX[1]-BOX[0],BOX[3]-BOX[2]]); rng=np.random.default_rng(seed); B=500
KW=dict(G2=5.5,gaps={('even',4):5.0226}); F=Room(9,**KW); F.prepare(.39,1.21,12); print('ready %.0f s'%(time.time()-t0),'equations',F.N,flush=True)
P=lambda x:(float(BOX[0]+W[0]*x[0]),float(BOX[2]+W[1]*x[1])); refl=lambda x:np.where(np.abs(x)%2>1,2-np.abs(x)%2,np.abs(x)%2)
def E(x):
    global F
    if len(F.ev)>1700 or len(F.od)>3200: F=Room(9,**KW); F.prepare(.39,1.21,12)
    s,e=P(x); d=F.ask(s,e,goal=GOAL)
    if GOAL<=d<1e-6:
        r=F.ask(s,e,rounds=3,goal=GOAL)
        if r<GOAL: d=r
    return np.log(max(d,GOAL*.5))
runs=json.load(open(out)) if os.path.exists(out) else []
while time.time()-t0<LIM:
    x=rng.random(2); n=1; l=.1; e=E(x); path=[(1,)+P(x)+(float(np.exp(e)),1)]
    while e>np.log(GOAL) and n<B and time.time()-t0<LIM+90:
        y=refl(x+l*rng.standard_normal(2)); f=E(y); n+=1; ok=f<=e or (T>0 and np.log(rng.random())<-(f-e)/T); l=min(l*1.5,.5) if f<e else max(l*1.5**-.25,1e-9); path.append((n,)+P(y)+(float(np.exp(f)),int(ok)))
        if ok: x,e=y,f
    hit=bool(e<=np.log(GOAL)); runs.append(dict(T=T,seed=seed,hit=hit,stopped_by_clock=bool(not hit and n<B),tests=n,end=P(x),path=path)); json.dump(runs,open(out,'w')); print('T',T,'start %.4f %.4f'%path[0][1:3],'hit' if hit else 'no hit','tests',n,'end s %.6f e %.6f d %.1e'%(P(x)+(float(np.exp(e)),)),'%.0f s'%(time.time()-t0),flush=True)
