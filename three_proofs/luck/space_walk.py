"""space_walk.py mode out.json seconds seed [L]    walkers in space with real tests from a blind start in the box .5005<=s<=.6, 1<=e<=1.7.   T couples like s:e, other spin 2 fields >= 5.5, spin 4 >= 5.0226, sigma and epsilon the only scalars below 3.
mode: luck (every step has a random direction and a length whose scale is random: 10^-5 ... 1 of the box, all scales equally likely; accepted if ln d falls, or with probability exp(-rise/T)),  descent (steepest descent, no noise), memory (BFGS, no noise).
Hit = distance < 3e-9 with fields added between the grid points."""
import sys,time,json; sys.path.insert(0,'.'); t0=time.time()
from room import *
mode,out,LIM,seed=sys.argv[1],sys.argv[2],float(sys.argv[3]),int(sys.argv[4]); L=int(sys.argv[5]) if len(sys.argv)>5 else 9; T=float(sys.argv[6]) if len(sys.argv)>6 else 0.; GOAL=3e-9; BOX=np.array([.5005,.6,1.,1.7]); W=np.array([BOX[1]-BOX[0],BOX[3]-BOX[2]]); rng=np.random.default_rng(seed)
KW=dict(G2=5.5,gaps={('even',4):5.0226}); F=Room(L,**KW); F.prepare(.39,1.21,12); print('ready %.0f s'%(time.time()-t0),'equations',F.N,flush=True)
P=lambda x:(BOX[0]+W[0]*x[0],BOX[2]+W[1]*x[1]); refl=lambda x:np.where(np.abs(x)%2>1,2-np.abs(x)%2,np.abs(x)%2)
def E(x,g=False):
    global F
    if len(F.ev)>1700 or len(F.od)>3200: F=Room(L,**KW); F.prepare(.39,1.21,12)
    s,e=P(x)
    if g: d,q=F.slope(s,e,goal=GOAL)
    else: d=F.ask(s,e,goal=GOAL)
    if GOAL<=d<1e-6:
        r=F.ask(s,e,rounds=3,goal=GOAL)
        if r<GOAL: d=r
    return (np.log(max(d,GOAL*.5)),q*W/1.) if g else np.log(max(d,GOAL*.5))
runs=json.load(open(out)) if os.path.exists(out) else []; B=400
while time.time()-t0<LIM:
    x=rng.random(2); path=[]; n=1
    if mode=='luck':
        e=E(x); path=[(1,)+tuple(P(x))+(float(np.exp(e)),1)]
        while e>np.log(GOAL) and n<B and time.time()-t0<LIM+60:
            l=1e-5**rng.random(); a=2*np.pi*rng.random(); y=refl(x+l*np.array([np.cos(a),np.sin(a)])); f=E(y); n+=1; ok=f<=e or (T>0 and np.log(rng.random())<-(f-e)/T); path.append((n,)+tuple(P(y))+(float(np.exp(f)),int(ok)))
            if ok: x,e=y,f
    else:
        e,g=E(x,True); path=[(1,)+tuple(P(x))+(float(np.exp(e)),1)]; l=.05; H=None; a=1.
        while e>np.log(GOAL) and n<B and time.time()-t0<LIM+60:
            if mode=='descent': p=-g/np.linalg.norm(g)*l
            else:
                if H is None: H=np.eye(2)*.05/np.linalg.norm(g)
                p=-H@g
                if p@g>=0: H=np.eye(2)*.02/np.linalg.norm(g); p=-H@g
                p=p*min(1,.3/np.linalg.norm(p))*a
            y=refl(x+p); f,q=E(y,True); n+=1; ok=f<e; path.append((n,)+tuple(P(y))+(float(np.exp(f)),int(ok)))
            if mode=='memory':
                s_=y-x; z=q-g; c=s_@z
                if ok and c>1e-12*np.linalg.norm(s_)*np.linalg.norm(z): r=1/c; A=np.eye(2)-r*np.outer(s_,z); H=A@H@A.T+r*np.outer(s_,s_)
                a=1. if ok else a*.3
                if a<1e-6: H=None; a=1.
            else: l=min(l*1.7,.5) if ok else l/3
            if ok: x,e,g=y,f,q
    hit=bool(e<=np.log(GOAL)); runs.append(dict(mode=mode,L=L,T=T,seed=seed,hit=hit,tests=n,end=P(x),path=path)); json.dump(runs,open(out,'w')); print(mode,'run',len(runs),'start %.4f %.4f'%path[0][1:3],'hit' if hit else 'no hit','tests',n,'end s %.6f e %.6f d %.1e'%(P(x)+(np.exp(e),)),'%.0f s'%(time.time()-t0),flush=True)
