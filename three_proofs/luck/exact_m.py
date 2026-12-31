import sys,json,time; sys.path.insert(0,'../../bootstrap_islands/programs/plane'); t0=time.time()
from generic_c import *
out=[]
for x in ('3001/1000','7/2','4','5','7','12','30','33/10'):
    p,q=(x.split('/')+['1'])[:2]; R=model(arb(fmpq(int(p),int(q)))); out.append(dict(m=int(p)/int(q),s=2*fl(R['s']),e=2*fl(R['e']),c=fl(R['c']),ss=fl(R['Css']),se=fl(R['Cse']),ee=fl(R['Cee']),sig=fl(R['Csig']),check=float(R['check']))); print(out[-1],'%.0f s'%(time.time()-t0),flush=True)
    json.dump(out,open('./exact_m.json','w'))
