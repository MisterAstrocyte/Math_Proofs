import sys; sys.path.insert(0,'.'); from entropy import *
R=[]
for L in (7,9,11):
    for atoms in ((1.,.25) if L==7 else (1.,)):
        F,E,O,Y,Q,one,M0,po=setup(L,.125,1.,atoms=atoms,step=.12,EM=20.,LM=16); y,M,p,n,it=center(Y,Q,one,M0,po); k=len(Y); D=np.array([q[1] for q in E]+[1.]); l=np.array([q[0] for q in E]+[0])
        q={'ss eps':((l==0)&(D==1.),0,.25),'ee eps':((l==0)&(D==1.),2,0.),'ss T':((l==2)&(D<2.01),0,1/64),'ee T':((l==2)&(D<2.01),2,1.),'ss spin 0, 3 to 5':((l==0)&(D>3)&(D<5),0,1/4096),'ss spin 4, below 4.5':((l==4)&(D<4.5),0,None)}
        print('L',L,'N',F.N,'fields',k,len(Q),'reference of the atoms x',atoms,'rest %.1e steps %d  %.0f s'%(n,it,time.time()-t0),flush=True)
        for name,(m,c,ex) in q.items():
            ce=np.zeros((k,3)); ce[m,c]=1.; v=float((M*ce).sum()); r=rng_(Y,Q,one,(ce,np.zeros(len(Q)))) if atoms==1. else None
            if r: lo,hi=r[0][0],r[1][0]; t=lambda x:(x-lo)/(hi-lo); print('   %-22s allowed %.6f to %.6f (%s,%s)  most random %.6f = %.2f of the way   magnet %s'%(name,lo,hi,r[0][1],r[1][1],v,t(v),'-' if ex is None else '%.6f = %.2f of the way'%(ex,t(ex))),flush=True); R.append(dict(L=L,what=name,lo=lo,hi=hi,random=v,magnet=ex))
            else: print('   %-22s most random %.6f'%(name,v),flush=True)
        json.dump(R,open('./entropy_run.json','w'))
