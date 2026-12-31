"""tab2.py M Mp out.pkl s1 s2 ...   tables of all functionals on the line, second version: every functional is divided only by its own pole
(level n; in the minus type also level 0), so nothing is lost by cancellation.  Coefficients kept as two doubles."""
import sys, pickle, time, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fun1d import *
from multiprocessing import Pool
CUT2=(0.,1/121.,1/61.,1/30.,1/16.,1/9.,1/5.5,1/3.5,1/2.2,1/1.45,1.0000001)
def two(v):
    v=arb(v.mid()); a=float(v); return a,float((v-arb(a)).mid())
def levels(name,typ):
    n=name[1]; d={n:2 if name[0]=='a' else 1}                      # alpha_n: double pole, beta_n: simple pole
    if typ=='-B' and n>0: d[0]=1                                   # the slope at level 0 is free in the minus type
    return d
def table2(Q,typ,n=48,J=84):
    co=asym_coeffs(Q,typ,J); D=Q.D; off=1 if typ=='+F' else 0; names=Q.names[typ]; q=[2*D+2*k+off for k in range(Q.M)]; pw=4*D+2+2*off; pi=arb.pi(); K=len(names)
    ths=[pi*(2*j+1)/(2*n) for j in range(n)]; C=[]; loss=[]
    for a,b in zip(CUT2,CUT2[1:]):
        a,b=arb(a),arb(b); xs=[(a+b)/2+(b-a)/2*t.cos() for t in ths]; hs=[arb((1/x-1).mid()) for x in xs]; big=float(b)<1/120.
        if big: I=[asym_I(Q,typ,co,h) for h in hs]; V=[[I[j][i]*(hs[j]+1)**(pw-1)*hs[j]/2 for j in range(n)] for i in range(K)]
        else:
            A=Q.act(typ,hs); f=[(h+1)**(pw-1)*(h+1).gamma()**2/(2*h+1).gamma()/(2*(pi*(h-2*D-off)/2).sin()**2) for h in hs]; V=[[A[i,j]*f[j] for j in range(n)] for i in range(K)]
        for i,nm in enumerate(names):
            for k,e in levels(nm,typ).items(): V[i]=[v*((h-q[k])/(h+q[k]+1))**e for v,h in zip(V[i],hs)]
            V[i]=[arb(v.mid()) for v in V[i]]
        cs=[[ (arb(m)*t).cos() for t in ths] for m in range(n)]; c=[[sum((V[i][j]*cs[m][j] for j in range(n)),arb(0))*2/n/(2 if m==0 else 1) for m in range(n)] for i in range(K)]
        C.append([[two(x) for x in r] for r in c]); loss.append([(max(abs(float(v.mid())) for v in V[i]),min(abs(float(v.mid())) for v in V[i]),abs(float(c[i][-1].mid()))) for i in range(K)])
    import numpy as np
    return dict(names=names,c=[np.array(x)[:,:,0] for x in C],c_lo=[np.array(x)[:,:,1] for x in C],loss=loss,D=float(D.mid()),off=off,M=Q.M)
def one(a):
    s,M,Mp=a; ctx.prec=700; t=time.time(); Q=Dual(arb(s)/2,M,Mp=Mp,h=arb(1)/32,T=4.5,ng=100); r={}
    for typ in ('-B','+F'):
        r[typ]=table2(Q,typ); A=Q.act(typ,[None]); r[typ]['one']=[float(A[i,0].mid()) for i in range(A.nrows())]
    print('s =',s,'done in %.0f s'%(time.time()-t),flush=True); return s,r
if __name__=='__main__':
    M,Mp,out=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]; S=sys.argv[4:]
    with Pool(2) as W: res=W.map(one,[(s,M,Mp) for s in S],chunksize=1)
    pickle.dump(dict(M=M,cut=CUT2,tables=res),open(out,'wb')); print('saved',out)
