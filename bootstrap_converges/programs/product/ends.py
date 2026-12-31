"""ends.py out.json dimension M g lo hi table rel [file of a smaller size]   one end of the street in the plane (2) or in space (3) with product functionals.
table: made with tab2.py.  rel: width of the bracket at the end, as a part of its distance from the magnet.
lo, hi: first guess of a bracket (moved if wrong; DOWN in the environment: factor for each step down).  Points of the grid that a solve needed are kept for the next one, and the result is saved after every step.
Every solve starts from the basis of the one before; "art" is the sum of artificial strengths that is left, positive if the size is excluded."""
import os, sys, time, json, numpy as np
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from street4 import *
DIM=int(sys.argv.pop(2)); MAG=.125 if DIM==2 else .5181488023
out,M,g,lo,hi,f,rel=sys.argv[1],int(sys.argv[2]),float(sys.argv[3]),float(sys.argv[4]),float(sys.argv[5]),sys.argv[6],float(sys.argv[7])
S=Street(Fun(f).cut(M),DIM,g,g0=.5); more={}; t0=time.time(); log=[]; START=None
if len(sys.argv)>8 and os.path.exists(sys.argv[8]): more={(round(d,8),int(l)):1 for d,l in json.load(open(sys.argv[8])).get('points',[])}
KEEP=int(os.environ.get('KEEP','2500')); DOWN=float(os.environ.get('DOWN','.9'))
def go(s,early=True):
    global more,START
    n0=len(S.D); r=S.solve(s,moreD=tuple(more.keys()),early=early,rounds=8 if early else 40,start=START if early else None)
    if r['ok'] is False:
        D,L,red=r['red']; D=np.array(D); L=np.array(L)
        for i in range(n0,len(D)):
            k=(round(float(D[i]),8),int(L[i])); more.pop(k,None); more[k]=1
    for l,d,p in r.get('fields',[]): k=(round(float(d),8),int(l)); more.pop(k,None); more[k]=1
    if r['ok'] is not None:
        START=r['basis']
        for d,l in START: k=(round(float(d),8),int(l)); more.pop(k,None); more[k]=1
    if len(more)>KEEP: more=dict(list(more.items())[-KEEP:])
    log.append((s,bool(r['ok']) if r['ok'] is not None else None,r.get('art'),r.get('rd'),r.get('time'))); print('   %.10f'%s,'possible' if r['ok'] else ('solver stopped' if r['ok'] is None else ('excluded for good' if r['done'] else 'excluded')+', art %.3e'%r['art']),'rounds',r.get('rd'),'steps',r.get('its'),'points',len(more),'%.0f s'%(time.time()-t0),flush=True); return r
def save():
    json.dump(dict(dim=DIM,M=M,N=S.F.N,g=g,lo=lo,hi=hi,fields=low['fields'],fields_top=top['fields'],al=[float(x) for x in top['al']],log=log,points=[[float(d),int(l)] for d,l in more]),open(out,'w'))
# hi is only believed if the functional of the last step was nowhere negative between the points ("for good"); such a check starts from scratch, all other steps start from the last basis
low=top=None; r=go(hi,early=False)
while r['ok']: w=max(hi-lo,1e-9); lo,low=hi,r; hi+=w; r=go(hi,early=False)
top=r
if low is None:
    r=go(lo)
    while not r['ok']: hi=lo if r['done'] else hi; top=r if r['done'] else top; lo-=max(1e-9,(1-DOWN)*abs(lo-MAG)); r=go(lo)
    low=r
save()
while hi-lo>rel*abs(hi-MAG) and len(log)<40:
    b=(lo+hi)/2; r=go(b)
    if not r['ok'] and not r['done']: r=go(b,early=False)
    if r['ok']: lo,low=b,r
    elif r['ok'] is None: break
    else: hi,top=b,r
    save()
print('M %d functionals %d gap %.5f end %.10f .. %.10f  above the magnet by %.4e .. %.4e  %d solves %.0f s'%(M,S.F.N,g,lo,hi,lo-MAG,hi-MAG,len(log),time.time()-t0),flush=True)
