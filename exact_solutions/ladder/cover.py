"""cover.py: covers a rectangle of (e,g) with boxes on which region.box proves existence and uniqueness; halves a box when the proof fails.  usage: cover.py e0 e1 g0 g1 step_e step_g seconds file   (numbers as fractions)"""
import os; HERE=os.path.dirname(os.path.abspath(__file__))
import sys, time, json
sys.path.insert(0,HERE); import region as R
from flint import fmpq
def fr(x): a,b=(x.split('/')+['1'])[:2]; return fmpq(int(a),int(b))
e0,e1,g0,g1,se,sg=map(fr,sys.argv[1:7]); T=float(sys.argv[7]); out=sys.argv[8]; t0=time.time(); done=[]; bad=[]
st=[]; g=g0
while g<g1:
    e=e0
    while e<e1: st.append((e,min(e+se,e1),g,min(g+sg,g1))); e=e+se
    g=g+sg
st=st[::-1]; tested=0; area=0.; cmx=0
while st and time.time()-t0<T:
    b=st.pop(); r=R.box(*b); tested+=1
    if r is not None:
        done.append([str(x) for x in b]+[r['gam'][0],r['rad_gam'][0],r['P'][0],r['rad_P'][0],r['tail_gam'][0],r['tail_gam'][1],r['tail_P'],r['contraction']]); area+=float((b[1]-b[0])*(b[3]-b[2])); cmx=max(cmx,r['contraction'])
    elif float(b[1]-b[0])<.0004: bad.append([str(x) for x in b])
    else:
        a,b1,c,d=b; m=(a+b1)/2; n=(c+d)/2; st+=[(m,b1,n,d),(a,m,n,d),(m,b1,c,n),(a,m,c,n)]
    if tested%100==0: print(tested,len(done),len(st),'area %.4f'%area,'g up to',float(b[3]),'%.0fs'%(time.time()-t0),flush=True)
full=float((e1-e0)*(g1-g0)); json.dump(dict(rectangle=sys.argv[1:5],boxes=done,bad=bad,open=[[str(x) for x in b] for b in st]),open(out,'w'))
print('boxes proved',len(done),'tested',tested,'not proved',len(bad),'left',len(st),'area %.6f of %.6f'%(area,full),'largest contraction constant %.3f'%cmx,'COMPLETE' if not st and not bad else 'NOT COMPLETE','%.0fs'%(time.time()-t0))
