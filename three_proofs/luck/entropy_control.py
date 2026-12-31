"""entropy_control.py   is the most random solution close to the true one, or is that an accident of the magnet or of the reference?  50 equations, plane, no gap.
(1) magnet with other references: free strengths times exp(t*size);  (2) other exactly known theories m = 3.3 ... 12.   way = position inside the allowed range (0 = smallest, 1 = largest value)."""
import sys; sys.path.insert(0,'.'); from entropy import *
X=json.load(open('./exact_m.json')); R=[]; L=7
def case(name,s,e,exact,t=0.,atoms=1.):
    F,E,O,Y,Q,one,M0,po=setup(L,s,e,atoms=atoms,step=.12,EM=20.,LM=16); D=np.array([q[1] for q in E]+[e]); l=np.array([q[0] for q in E]+[0]); Do=np.array([q[1] for q in O]); M0=M0*np.exp(t*D)[:,None]; po=po*np.exp(t*Do); y,M,p,n,it=center(Y,Q,one,M0,po); o=[]
    for nm,m in (('ss eps',(l==0)&(np.abs(D-e)<1e-9)),('ss T',(l==2)&(D<2.01))):
        ce=np.zeros((len(Y),3)); ce[m,0]=1.; v=float((M*ce).sum()); r=rng_(Y,Q,one,(ce,np.zeros(len(Q)))); lo,hi=r[0][0],r[1][0]; o.append(dict(case=name,s=s,e=e,what=nm,lo=lo,hi=hi,random=v,exact=exact[nm],way_random=(v-lo)/(hi-lo),way_exact=(exact[nm]-lo)/(hi-lo),rest=float(n)))
    print('%-22s rest %.0e '%(name,n),' | '.join('%s: allowed %.6f to %.6f, most random %.6f (way %.2f), exact %.6f (way %.2f)'%(q['what'],q['lo'],q['hi'],q['random'],q['way_random'],q['exact'],q['way_exact']) for q in o),' %.0f s'%(time.time()-t0),flush=True); R.extend(o); json.dump(R,open('./entropy_control.json','w'))
ex={'ss eps':.25,'ss T':1/64}
for t in (0.,-.5,.5,1.): case('magnet, t=%.1f'%t,.125,1.,ex,t)
for x in X:
    if 3.2<x['m']<13: case('m=%.1f'%x['m'],x['s'],x['e'],{'ss eps':x['ss'],'ss T':x['s']**2/(2*x['c'])})
