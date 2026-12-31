"""spacings.py corners.json ...   neighbours at equal spin: ratio of two consecutive gaps r = min/max (no unfolding needed).  Means for comparison: independent points .386, random matrices .531 (real symmetric), .600 (hermitian), equal spacing 1."""
import sys,json,numpy as np
rng=np.random.default_rng(1)
import re
from published_fields import TAIL, HEAD; T=TAIL+HEAD; D={}
for r in T: D.setdefault(int(r[0]),[]).append(r[1])
def ratios(x): x=np.sort(x); g=np.diff(x); return [min(a,b)/max(a,b) for a,b in zip(g[:-1],g[1:]) if max(a,b)>0]
R=[]; print('published sizes in space (even spins, only the fields that others could follow):')
for l in sorted(D):
    if len(D[l])>=3: q=ratios(D[l]); R+=q; print('  spin %2d sizes minus spin'%l,np.round(np.sort(D[l])-l,3),'ratios',np.round(q,2))
R=np.array(R); b=[rng.choice(R,len(R)).mean() for _ in range(4000)]; print('  mean ratio %.2f +- %.2f from %d ratios'%(R.mean(),np.std(b),len(R))); out=dict(published=dict(mean=float(R.mean()),err=float(np.std(b)),n=len(R)))
lo=[r for l in D for r in ([np.sort(D[l])] if l<=2 else [])]
for f in sys.argv[1:]:
    J=json.load(open(f)); al={}
    for sec in ('even','odd'):
        for lc,name in (((0,),'spin 0'),((1,2,3),'spin 1-3'),(range(4,13),'spin 4-12')):
            Q=[]; cnt=[]; 
            for s in J['sol']:
                if s['res']>1e-4 or 'Solved' not in s['status']: continue
                q=[]
                for l in lc:
                    x=np.array(sorted(a for (c,k,a,w) in s['fields'] if c==sec and k==l))
                    if len(x)>=3: q+=ratios(x[x<l+30])
                    if len(x): cnt.append((x<l+12).sum()/6.)
                Q.append(q)
            Q=[q for q in Q if q]; 
            if not Q: continue
            m=np.mean(np.concatenate(Q)); b=[np.mean(np.concatenate([Q[i] for i in rng.integers(0,len(Q),len(Q))])) for _ in range(1000)]; al[sec+' '+name]=dict(mean=float(m),err=float(np.std(b)),n=int(sum(map(len,Q))),per2=float(np.mean(cnt))); print(f.split('/')[-1],sec,name,'mean ratio %.3f +- %.3f from %d ratios in %d solutions; fields per length 2 (up to 12 above the bound): %.2f'%(m,np.std(b),sum(map(len,Q)),len(Q),np.mean(cnt)))
    nf=[len(s['fields']) for s in J['sol']]; print('   solutions %d, fields each %.1f'%(len(nf),np.mean(nf))); out[f.split('/')[-1]]=al
json.dump(out,open('./spacings.json','w'),indent=1)
