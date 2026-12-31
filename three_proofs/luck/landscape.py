"""landscape.py plane|space L step out.npz    distance d(s,e) and gradient on a grid that is fine near the island and coarse far away: U = asinh(u/a), V = asinh(v/b) around a centre; used to run many walkers cheaply.
plane: gap 4 behind T (75 equations: island_9.json gives centre and widths).  space: T couples like s:e, second spin 2 field >= 5.5, spin 4 >= 5.0226"""
import sys,time,json; sys.path.insert(0,'.'); t0=time.time()
from room import *
mode,L,h,out=sys.argv[1],int(sys.argv[2]),float(sys.argv[3]),sys.argv[4]; LIM=float(sys.argv[5]) if len(sys.argv)>5 else 690.
if mode=='plane':
    F=Room(L,d=2,ref=(.125,1.),G0=2.,G2=4.); F.prepare(.35,1.27,12); BOX=(.1,.23,.6,1.35); P0,cu,cv,au,av,k=(.125,1.),.00666,-.0002,.0068,.00108,3/8
else:
    F=Room(L,G2=5.5,gaps={('even',4):5.0226}); F.prepare(.4,1.2,12); BOX=(.501,.6,1.,1.7); g=json.load(open('./space_shape_%d.json'%L)); P0,cu,cv,au,av,k=tuple(g['P0']),g['cu'],g['cv'],g['au'],g['av'],g['k']
toP=lambda u,v:(P0[0]+k*(u-v),P0[1]+u+v)                    # s-s0 = k(u-v), e-e0 = u+v
def UV(s,e): x,y=(s-P0[0])/k,e-P0[1]; u,v=(x+y)/2,(y-x)/2; return np.arcsinh((u-cu)/au),np.arcsinh((v-cv)/av)
c=[UV(s,e) for s in np.linspace(BOX[0],BOX[1],40) for e in np.linspace(BOX[2],BOX[3],40)]; U=np.arange(np.floor(min(x[0] for x in c)/h),np.ceil(max(x[0] for x in c)/h)+1)*h; V=np.arange(np.floor(min(x[1] for x in c)/h),np.ceil(max(x[1] for x in c)/h)+1)*h
D=np.full((len(U),len(V)),np.nan); G=np.full((len(U),len(V),2),np.nan); todo=[]
ms,me=.012,.06
for i in range(len(U)):
    for j in range(len(V)):
        s,e=toP(cu+au*np.sinh(U[i]),cv+av*np.sinh(V[j])); 
        if BOX[0]-ms<=s<=BOX[1]+ms and BOX[2]-me<=e<=BOX[3]+me and s>(.02 if mode=='plane' else .5005) and (.35<=e-s<=1.27 if mode=='plane' else .4<=e-s<=1.2): todo.append((abs(U[i])+abs(V[j]),i,j,s,e))
todo.sort(); print(mode,'L',L,'grid',len(U),len(V),'points',len(todo),'%.0f s'%(time.time()-t0),flush=True); n=0
def save(): np.savez(out,U=U,V=V,D=D,G=G,BOX=np.array(BOX),par=np.array([P0[0],P0[1],cu,cv,au,av,k]),L=L)
for _,i,j,s,e in todo:
    if len(F.ev)>1500 or len(F.od)>2900: F=Room(L,**(dict(d=2,ref=(.125,1.),G0=2.,G2=4.) if mode=='plane' else dict(G2=5.5,gaps={('even',4):5.0226}))); F.prepare(*((.35,1.27,12) if mode=='plane' else (.4,1.2,12)))
    d=F.ask(s,e,goal=3e-9)
    if 3e-9<d<1e-6: d=F.ask(s,e,rounds=3,goal=3e-9)
    D[i,j]=d; n+=1
    if n%40==0: save(); print(n,'%.0f s'%(time.time()-t0),'last %.5f %.5f %.2e'%(s,e,d),len(F.ev),len(F.od),flush=True)
    if time.time()-t0>LIM: print('time limit'); break
save(); print('done',n,'%.0f s'%(time.time()-t0))
