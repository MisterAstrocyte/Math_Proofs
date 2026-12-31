"""space.py background L1 L2 ... : M_N(E) in space (d = 3), one correlator <ssss>.  Blocks: room.py, room.c (31 digits), published numbers: published_fields.py.
background: gff  = generalized free field with s = .5181489;   magnet = published fields (Simmons-Duffin 2017) and a model for the heavier ones (free places 2s+2n+l with free strengths).
Errors: one new field (spin l, twist t) with the strength of the free field at that place (geometric interpolation), or a whole new line of fields with the twist t."""
import os, sys, time, json, numpy as np
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from room import Blocks, precond
from published_fields import SS0,SS1,EE0,REST,HEAD
from scipy.special import poch
from scipy.linalg import solve_triangular
from plane_lp import maxtau
S0=.5181489
def free(d1,n,l,h=1.5):
    P=poch; return 2*P(d1-h+1,n)**2*P(d1,l+n)**2/(P(1.,n)*P(1.,l)*P(l+h,n)*P(2*d1+n-2*h+1,n)*P(2*d1+2*n+l-1,l)*P(2*d1+n+l-h,n))
def unit(D,l,s=S0):
    n=max((D-2*s-l)/2,0.); a=int(np.floor(n+1e-12)); f=n-a; p=free(s,a,l); return p if f<1e-9 else p**(1-f)*free(s,a+1,l)**f
def norm(l):
    x=1.
    for i in range(l): x*=(1+i)/(.5+i)
    return x
class Space:
    def __init__(o,L,s=S0): o.B=Blocks(3,L); o.s=s; o.U=None; o.L=L
    def raw(o,D,l,U=None,quad=False): S=o.B.sums(D,l); return o.B.rows(S,o.B.link((o.s,0.),1,0,U),quad)
    def setup(o,F,Dmax):
        """F: list (l,D,P).  Rows of all fields and of their slopes, times P, in orthonormal coordinates"""
        l=np.array([f[0] for f in F]); D=np.array([f[1] for f in F]); P=np.array([f[2] for f in F]); o.U=precond(o.raw(np.r_[D,D+.37],np.r_[l,l],None,True)); A=o.vec(D,l)*P[:,None]; Y=o.slope(D,l)*P[:,None]; M=np.vstack([A,Y]); q,r=np.linalg.qr(M); o.R=r; o.F=F; o.cond=np.linalg.cond(M/np.linalg.norm(M,axis=0)); return q.T,A,Y
    def vec(o,D,l): D=np.asarray(D,float); return o.raw(D,l,o.U)*(np.array([norm(int(q)) for q in l])*2.**-D)[:,None]
    def slope(o,D,l):
        h=2.**-9; D=np.asarray(D,float); a,b=D+h,D-h; return (o.vec(a,l)-o.vec(b,l))/(a-b)[:,None]
    def ds(o,F):
        """derivative of the whole equation in s, fields and strengths fixed"""
        h=2.**-9; D=np.array([f[1] for f in F]); l=np.array([f[0] for f in F]); P=np.array([f[2] for f in F]); s=o.s; r=[]
        for q in (s+h,s-h): o.s=q; r.append(o.one()+P@o.vec(D,l))
        o.s=s; return (r[0]-r[1])/(2*h)
    def one(o): S=(np.eye(1,o.B.M),np.zeros((1,o.B.M))); return o.B.rows(S,o.B.link((o.s,0.),1,0,o.U))[0]
    def new(o,v): return solve_triangular(o.R,v,trans='T')          # to the coordinates of q
def fields(bg,Dmax,s=S0):
    if bg=='gff': return [(l,2*s+2*n+l,free(s,n,l)) for n in range(int(Dmax/2)+1) for l in range(0,int(Dmax)+1,2) if 2*s+2*n+l<=Dmax]
    F=[(int(l),D,f*f) for l,D,e,f,g in HEAD+SS0+SS1+EE0+REST]          # the tables give f, the strength is f^2
    for n,l0 in [(0,34),(1,22),(2,8)]+[(n,0) for n in range(3,int(Dmax/2)+1)]: F+=[(l,2*s+2*n+l,free(s,n,l)) for l in range(l0,int(Dmax)+1,2) if 2*s+2*n+l<=Dmax]
    return F
if __name__=='__main__':
    t0=time.time(); a=[q for q in sys.argv[1:] if '=' not in q]; kw=dict(q.split('=') for q in sys.argv[1:] if '=' in q); bg=a[0]; out=[]; ts=[float(v) for v in kw.get('t','1.2,2.2,3.').split(',')]
    for L in [int(v) for v in a[1:]]:
        Dm=float(kw.get('Dmax',2*L+22)); S=Space(L); F=fields(bg,Dm); Q,A,Y=S.setup(F,Dm); n=len(F); r=S.one()+A.sum(0); N=Q.shape[0]; t1=time.time()-t0
        E={}
        for t in ts:
            for l in (0,2,4): E['l=%d t=%.2f'%(l,t)]=S.new(S.vec([t+l],[l])[0]*unit(t+l,l))
            ls=np.arange(0,int(Dm-t)+1,2); E['line t=%.2f'%t]=S.new((S.vec(t+ls,ls)*np.array([unit(t+l,l) for l in ls])[:,None]).sum(0))
        if bg=='magnet': E['own rest']=S.new(r)
        sc=S.new(S.ds(F)); iT=[k for k,f in enumerate(F) if f[0]==2 and abs(f[1]-3.)<1e-9]
        for mode in kw.get('mode','A,B,C').split(','):
            if bg=='gff' and mode=='B': continue
            lo,hi=-np.ones(2*n),np.ones(2*n); X=Q
            if mode!='A' and iT: lo[n+iT[0]]=hi[n+iT[0]]=0          # T keeps its size
            if mode=='C': X=np.hstack([Q,sc[:,None]]); lo=np.r_[lo,-1.]; hi=np.r_[hi,1.]
            res={k:maxtau(X,e,lo,hi)[0] for k,e in E.items()}; out.append(dict(bg=bg,L=L,N=N,fields=n,mode=mode,rest=float(np.abs(r).max()),M={k:float(v) for k,v in res.items()}))
            print('%s L=%d N=%d fields %d %s  |identity| %.2f rest %.1e cond %.0e  '%(bg,L,N,n,mode,np.abs(S.one()).max(),np.abs(r).max(),S.cond)+('own rest %.3g   '%res['own rest'] if 'own rest' in res else '')+'  '.join('t=%.2f %s'%(t,'/'.join('%.3g'%res['%s t=%.2f'%(q,t)] for q in ('l=0','l=2','l=4','line'))) for t in ts)+'   %.0f s'%(time.time()-t0),flush=True)
    json.dump(out,open(kw.get('out','space_%s.json'%bg),'w'))
