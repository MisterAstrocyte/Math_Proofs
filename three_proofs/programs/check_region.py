"""check_region.py: goes through the list region_boxes.json once more, proves every box again and finds out what the boxes cover together (whole numbers only)."""
import os; DATA=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','data','')
import json, sys, time, numpy as np
from flint import arb, fmpq
import region as G
def cover(d):
    U=d['N0']*2**d['depth']; g=np.zeros((U,U),bool)
    for k,i,j in d['proved']:
        w=2**(d['depth']-k); assert not g[i*w:(i+1)*w,j*w:(j+1)*w].any(); g[i*w:(i+1)*w,j*w:(j+1)*w]=True
    # in every column: number of proved cells from T = 0 upwards without a hole
    return U,np.argmin(np.c_[g,np.zeros(U,bool)],axis=1),g
if __name__=='__main__':
    d=json.load(open(DATA+'region_boxes.json')); t=time.time(); ok=0
    for k,i,j in d['proved']:
        w=d['N0']*2**k; ok+=G.check(arb(fmpq(i,w)).union(arb(fmpq(i+1,w))),arb(fmpq(j,w)).union(arb(fmpq(j+1,w))))[0]
    U,h,g=cover(d); print(ok,'of',len(d['proved']),'boxes proved again, %.0fs'%(time.time()-t)); print('finest cell 1/%d, columns that reach T = 0 without a hole: %d of %d, cells above a hole: %d'%(U,(h>0).sum(),U,g.sum()-h.sum()))
    u0=np.arange(U)/U; area=(h/U*(u0+.5/U)).sum()/U/2; print('area in the (s,e) plane %.5f'%area)
    # border as a table: at u = i/16 the largest T such that all boxes left and right of it are proved, rounded down; the straight line between the nodes must stay inside
    n=len(sys.argv)>1 and int(sys.argv[1]) or 20; nodes=np.linspace(0,1,n+1); val=np.array([min(h[max(0,int(round(x*U))-1)],h[min(U-1,int(round(x*U)))])/U for x in nodes]); L=np.arange(U)/U; R=L+1/U; H=h/U
    for _ in range(20000):
        y=np.maximum(np.interp(L,nodes,val),np.interp(R,nodes,val)); q=int(np.argmax(y-H)); gap=(y-H)[q]
        if gap<=0: break
        m=min(max(int(np.searchsorted(nodes,L[q]+.5/U)),1),n); s=(L[q]+.5/U-nodes[m-1])*n; val[m-1]-=(1-s)*gap*.7+1e-7; val[m]-=s*gap*.7+1e-7
    val=np.floor(val*1e4)/1e4; y=np.maximum(np.interp(L,nodes,val),np.interp(R,nodes,val)); assert (y<=H).all(); print('polygon under the border: largest distance in T %.4f'%(H-y).max()); print([(round(float(a),3),float(round(b,4))) for a,b in zip(nodes,val)])
    json.dump(dict(nodes=nodes.tolist(),T=val.tolist(),boxes=len(d['proved']),area=float(area)),open(DATA+'border.json','w'))
