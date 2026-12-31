"""pulls.py L w: at the true sizes (s,e) the random tail predicts the light strengths with error bars; compare with the exact ones (plane: seven theories; space: the magnet, published values).  pull = (prediction - truth)/error"""
from tail import *
t0=time.time(); L=int(sys.argv[1]); X=json.load(open('./exact_m.json')); out=[]
for w in [float(x) for x in sys.argv[2:]]:
    F=Room(L,d=2,ref=(.16,1.1),G0=2.,G2=3.,dens=.3); M=Tail(F,w=w); Z=[]
    for x in X:
        r=M.evidence(x['s'],x['e'],True); ex=np.array([x['ss'],x['se'],x['ee'],1/(2*x['c'])]); P,E=r['P'],r['err']; p=(P-ex)/E; Z.append(p[[0,1,2,3]]); out.append(dict(space=False,L=L,w=w,m=x['m'],P=P.tolist(),err=E.tolist(),exact=ex.tolist(),chi=float(r['chi']))); print('plane L %d w %.1f m %.3f chi2/dof %.2f'%(L,w,x['m'],r['chi']),' '.join('%s %.4f+-%.4f (%.4f) %+.1f'%z for z in zip(('ss','se','ee','T'),P,E,ex,p)),flush=True)
    Z=np.array(Z); print('  pulls: mean square ss %.2f se %.2f ee %.2f T %.2f;  inside 1 sd: %d of %d, inside 2 sd: %d'%(tuple((Z**2).mean(0))+((np.abs(Z)<1).sum(),Z.size,(np.abs(Z)<2).sum())),flush=True)
    F=Room(L,G2=5.5,gaps={('even',4):5.0226},dens=.3); M=Tail(F,w=w,cut=lambda sec,l:3. if l==0 else 5.5 if (sec=='even' and l==2) else F.gaps.get((sec,l),l+1.)); r=M.evidence(.5181489,1.412625,True); f,g=1.0518537,1.532435; ex=np.array([f*f,f*g,g*g,.32613776**2/.5181489**2]); p=(r['P']-ex)/r['err']; out.append(dict(space=True,L=L,w=w,P=r['P'].tolist(),err=r['err'].tolist(),exact=ex.tolist(),chi=float(r['chi']))); print('space L %d w %.1f chi2/dof %.2f'%(L,w,r['chi']),' '.join('%s %.5f+-%.5f (%.5f) %+.1f'%z for z in zip(('ss','se','ee','T'),r['P'],r['err'],ex,p)),'%.0f s'%(time.time()-t0),flush=True)
o=json.load(open('./pulls.json')) if os.path.exists('./pulls.json') else []; json.dump(o+out,open('./pulls.json','w'))
