"""compass.py: control without noise and without gradient on the map of the plane: compass search (4 directions in fixed order, step doubled after a success, halved after 4 failures)"""
import sys,json; sys.argv=['walkers.py','./land_plane_9.npz','x']; src=open('./walkers.py').read().split("if __name__=='__main__':")[0]; exec(src)
d=json.load(open('./walkers_plane_9.json')); table(d['floor'])
def compass(l0=.1,R=1500,B=2000,noise=False):
    x=rng.random((R,2)); e=E(x); t=np.where(hit(e),1.,np.inf); l=np.full(R,l0); k=np.zeros(R,int); fail=np.zeros(R,int); DR=np.array([[1,0],[0,1],[-1,0],[0,-1.]])
    for n in range(2,B+1):
        y=refl(x+l[:,None]*DR[k%4]); f=E(y); t=np.where(np.isinf(t)&hit(f),n,t); ok=f<e; x=np.where(ok[:,None],y,x); e=np.where(ok,f,e); fail=np.where(ok,0,fail+1); l=np.where(ok,np.minimum(l*2,.5),l); k=np.where(ok,k,k+1); z=fail>=4; l=np.where(z,np.maximum(l/4,1e-9),l); fail=np.where(z,0,fail)
    return t
o=[]
for l0 in (.03,.1,.3): q=stat(compass(l0)); q['l0']=l0; o.append(q); print('compass l0',l0,q,flush=True)
# greedy random steps with the same doubling rule (1/5 success rule), T = 0 and small T
def adaptive(T,R=1500,B=2000,l0=.1):
    x=rng.random((R,2)); e=E(x); t=np.where(hit(e),1.,np.inf); l=np.full(R,l0)
    for n in range(2,B+1):
        y=refl(x+l[:,None]*rng.standard_normal((R,2))); f=E(y); t=np.where(np.isinf(t)&hit(f),n,t); ok=(f<=e) if T==0 else np.log(rng.random(R))<-(f-e)/T; l=np.where(f<e,np.minimum(l*1.5,.5),np.maximum(l*1.5**-.25,1e-9)); x=np.where(ok[:,None],y,x); e=np.where(ok,f,e)
    return t
for T in (0,.05,.15,.3,.5,1.,2.): q=stat(adaptive(T)); q['T']=T; q['rule']='1/5'; o.append(q); print('step length that learns, T',T,q,flush=True)
d['compass']=o; json.dump(d,open('./walkers_plane_9.json','w'))
