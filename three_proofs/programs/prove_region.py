"""prove_region.py: proves the explicit solution of region.py for a whole region.
Coordinates u = 2s-1, T = (2s+1-e)/u.  The strip 0 <= u <= 1 is cut into columns of width 1/N0; in every column boxes [T0,T1] are stacked from T = 0 upwards.
A box that is not proved is cut into four, down to the smallest size.  All corners are fractions with a power of 2 below, so they are exact.
output: region_boxes.json (proved boxes as whole numbers), the lower border reached"""
import os; DATA=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','data','')
from flint import arb, fmpq
import json, sys, time
import region as G
N0=64; DEPTH=int(sys.argv[1]) if len(sys.argv)>1 else 6
def ball(a,b,n): return arb(fmpq(a,n)).union(arb(fmpq(b,n)))
def main():
    t=time.time(); todo=[(0,i,j) for i in range(N0) for j in range(N0)]; proved=[]; left=[]; n=0; worst=None
    while todo:
        d,i,j=todo.pop(); w=N0*2**d; ok,v=G.check(ball(i,i+1,w),ball(j,j+1,w)); n+=1
        if ok: proved.append((d,i,j)); worst=v if worst is None else min(worst,v); continue
        if d==DEPTH: left.append((d,i,j)); continue
        # the upper left corner of the box is the point nearest to the free fermion line: if even the four corners fail, nothing can be proved
        if d>=2 and not any(G.check(arb(fmpq(i+a,w)),arb(fmpq(j+b,w)))[0] for a in (0,1) for b in (0,1)): left.append((d,i,j)); continue
        for a in (0,1):
            for b in (0,1): todo.append((d+1,2*i+a,2*j+b))
    print('checks',n,'proved boxes',len(proved),'smallest scaled rung %.1e'%worst,'%.0fs'%(time.time()-t)); json.dump(dict(N0=N0,depth=DEPTH,proved=proved),open(DATA+'region_boxes.json','w')); return proved
if __name__=='__main__': main()
