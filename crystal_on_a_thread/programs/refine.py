"""Sharper limits near the critical point for temperatures that are already in limits.json: thread (23,27,28) and thin slab on the thread (7,8).  python3 refine.py K1 K2 ...   (90 seconds for each K, 2 GB of memory)"""
import sys, json, os, time; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from slab import *
F=os.path.join(HERE,"limits.json"); t=time.time()
for s in sys.argv[1:]:
    D=json.load(open(F)); d=D[s]; K=float(s); u=upper(23,27,28,K)[1]; l=lower(d["par"],d["edge"],3,3,(7,8),K)
    if u<d["upper"]: d["upper"]=u; d["thread"]=[23,27,28]
    if l>d["lower"]: d["lower"]=l; d["ring"]=[7,8]
    json.dump(D,open(F,"w"),indent=0); print(s,"%.8f %.8f %.2e  %.0f s"%(d["lower"],d["upper"],d["upper"]-d["lower"],time.time()-t),flush=True)
