"""gallery.py   small JSON files for exhibits (data only, no page)"""
import sys,json,numpy as np
DIR='./'; sys.argv=['walkers.py',DIR+'land_plane_9.npz','x']; exec(open(DIR+'walkers.py').read().split("if __name__=='__main__':")[0]); W_=json.load(open(DIR+'walkers_plane_9.json')); table(W_['floor'])
P=lambda x:(round(float(BOX[0]+W[0]*x[0]),6),round(float(BOX[2]+W[1]*x[1]),6))
# 1. walkers: same law of steps, three temperatures (plane, on the map); two walkers in space with real tests
paths={}
for T in (0.,.1,4.):
    x=rng.random(2); e=float(E(x)); p=[P(x)+(round(e/np.log(10),2),)]; n=1
    while e>np.log(GOAL) and n<1500:
        l=1e-3**rng.random(); a=2*np.pi*rng.random(); y=refl(x+l*np.array([np.cos(a),np.sin(a)])); f=float(E(y)); n+=1
        if f<=e or (T>0 and np.log(rng.random())<-(f-e)/T): x,e=y,f; p.append(P(x)+(round(e/np.log(10),2),n))
    paths['T=%g'%T]=dict(tests=n,hit=bool(e<=np.log(GOAL)),path=p)
cut=lambda r:dict(tests=r['tests'],hit=r['hit'],path=[(round(a[1],6),round(a[2],6),round(float(np.log10(a[3])),2),a[4]) for a in r['path']])
sp=dict(box=[.5005,.6,1.,1.7],published=[.5181488,1.4126253],memory=[cut(r) for r in json.load(open(DIR+'space_memory_9.json'))],luck=[cut(r) for r in json.load(open(DIR+'space_luck_9.json'))])
json.dump(dict(note='columns: s, e, log10(distance), number of the test (plane) or accepted 0/1 (space); plane: walkers on the interpolated map, space: real tests',plane=dict(box=BOX.tolist(),target=[.125,1.],walkers=paths),space=sp),open(DIR+'gallery/1_two_hunters.json','w'))
# 2. how much noise is best
c=[dict(T=q['T'],tests=round(q['best']),err=round(q['err'])) for q in W_['levy'] if q['l0']==1e-3 and q['alpha']==0]; m=[dict(T=q['T'],tests=round(q['best']),err=round(q['err'])) for q in W_['metro'] if q['step']==.03]
json.dump(dict(note='tests per hit against the temperature (energy = ln distance), plane, 75 equations',every_scale=c,one_step_length=m,darts=4666,descent_with_memory=dict(tests=76,err=3)),open(DIR+'gallery/2_best_noise.json','w'))
# 3. error bars that are too small
json.dump(dict(note='at the true s a random tail predicts e with an error bar; seven exactly known theories in the plane',cases=[dict(m=q['m'],s=round(q['s'],5),true=round(q['e'],5),predicted=round(q['mean'],4),width=round(q['sd'],4),off=round((q['e']-q['mean'])/q['sd'],1)) for q in json.load(open(DIR+'calib.json'))]),open(DIR+'gallery/3_overconfident_cloud.json','w'))
print({k:(v['tests'],v['hit'],len(v['path'])) for k,v in paths.items()}); print(c); print(m)
