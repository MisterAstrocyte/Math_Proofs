"""stripes.py L out.json seconds   the island in space is a thin bent strip: for each s the interval of e that passes (T like s:e, other spin 2 >= 5.5, spin 4 >= 5.0226, sigma and epsilon the only scalars below 3).  Start: places where walkers had hit."""
import sys,time,json; sys.path.insert(0,'.'); t0=time.time()
from room import *
L,out,LIM=int(sys.argv[1]),sys.argv[2],float(sys.argv[3]); GOAL=3e-9; F=Room(L,G2=5.5,gaps={('even',4):5.0226}); F.prepare(.75,1.0,10); memo={}
H=np.array(sorted([(.5181489,1.412625)]+[tuple(r['end']) for f in ('space_memory_9.json','space_luck_9.json') for r in json.load(open('./'+f)) if r['hit']]))
def d_(s,e):
    k=(round(s,9),round(e,9))
    if k not in memo:
        d=F.ask(s,e,goal=GOAL)
        if GOAL<=d<3e-7: d=min(d,F.ask(s,e,rounds=2,goal=GOAL))
        memo[k]=d
    return memo[k]
R=[]
for s in (.5181489,.5190,.5200,.5176,.5207,.5172,.5212,.5195,.5185):
    if time.time()-t0>LIM: break
    e=float(np.interp(s,H[:,0],H[:,1])); 
    if s>H[-1,0]: e=H[-1,1]+6*(s-H[-1,0])
    if s<H[0,0]: e=H[0,1]+14*(s-H[0,0])
    h=.001; d=d_(s,e); n=0
    while d>=GOAL and n<14:
        c=[(d_(s,x),x) for x in (e-h,e+h)]; q=min(c); n+=1
        if q[0]<d: d,e=q
        else: h/=2
    if d>=GOAL: R.append(dict(s=s,lo=None,hi=None,best=float(d),at=e)); print('s %.6f nothing passes, smallest distance %.1e at e %.5f  %.0f s'%(s,d,e,time.time()-t0),flush=True); json.dump(dict(L=L,stripes=R),open(out,'w')); continue
    r=[]
    for sg in (-1,1):
        a,b=0.,.002
        while d_(s,e+sg*b)<GOAL: a,b=b,2*b
        while b-a>.08*b and b>2e-6:
            m=(a+b)/2
            if d_(s,e+sg*m)<GOAL: a=m
            else: b=m
        r.append(e+sg*(a+b)/2)
    R.append(dict(s=s,lo=r[0],hi=r[1])); print('s %.6f: e from %.5f to %.5f  %.0f s'%(s,r[0],r[1],time.time()-t0),flush=True); json.dump(dict(L=L,stripes=R),open(out,'w'))
P=sorted((q['s'],(q['hi']-q['lo']) if q['lo'] else 0.) for q in R); x,y=np.array(P).T; A=float(np.trapezoid(y,x)); box=(.6-.5005)*.7; json.dump(dict(L=L,stripes=R,area=A,share=A/box),open(out,'w')); print('area about %.2e, share of the box %.2e, one dart in %.0f'%(A,A/box,box/A),'%.0f s'%(time.time()-t0))
