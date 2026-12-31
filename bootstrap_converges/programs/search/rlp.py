import sys, os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); sys.path.insert(1,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
import os
for k_ in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'): os.environ[k_]='1'
"""Search for functionals (floating point, nothing rests on it): linear programs on the centres and ends of the cells and on samples of the tail."""
from rb import *
import numpy as np
from scipy.optimize import linprog
def chol(G):
    n=G.nrows(); L=[[arb(0)]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1):
            x=G[i,j]
            for k in range(j): x=x-L[i][k]*L[j][k]
            L[i][j]=x.mid().sqrt().mid() if i==j else (x/L[j][j]).mid()
    return arb_mat(L)
def tab(M): return [[M[i,j] for j in range(M.ncols())] for i in range(M.nrows())]
def unit(Y):
    o=[]
    for r in tab(Y):
        n=sum((x*x for x in r),arb(0)).sqrt(); o.append([(x/n).mid() for x in r])
    return arb_mat(o)
class Tab:
    def __init__(s,L,ES,tail=True):
        d=pickle.load(open(W+f'cells_{L}_{ES}.pkl','rb')); s.L=L; s.ES=ES; s.K=d['K']; s.G=Poly2(L//2); s.ix=index(L); s.l=[]; s.lo=[]; s.hi=[]; s.c=[]
        for l,lo,hi,c in d['cells']: s.l.append(l); s.lo.append(fmpq(*lo)); s.hi.append(fmpq(*hi)); s.c.append([[im(x) for x in r] for r in c])
        s.l=np.array(s.l); s.a=np.array([float(x) for x in s.lo]); s.b=np.array([float(x) for x in s.hi])
        # sample points: three per cell
        P=[]; s.pl=[]; s.pD=[]
        for i,c in enumerate(s.c):
            w=(s.hi[i]-s.lo[i])/2
            for f in ((-1,0,1) if w>0 else (0,)):
                x=arb(w)*f; P.append([sum((r[q].mid()*x**q for q in range(s.K)),arb(0)).mid() for r in c]); s.pl.append(int(s.l[i])); s.pD.append(float((s.lo[i]+s.hi[i])/2+w*f))
        s.pl=np.array(s.pl); s.pD=np.array(s.pD); s.P=arb_mat(P); s.id=arb_mat([gterm(L,s.G,arb(0),arb(0))])
        T=[]; s.tE=[]; s.tr=[]
        if tail:
            for e in [1,1.04,1.1,1.2,1.35,1.6,2,2.6,3.5,5,8,14,30,100,1000]:
                E=ES*e
                for r in sorted(set(list(np.round((1-np.cos(np.linspace(0,np.pi,21)))/2,6)))):
                    j=r*(E-0.5); T.append([x.mid() for x in gterm(L,s.G,arb(E),arb(j)*(arb(j)+1))]); s.tE.append(E); s.tr.append(r)
        s.T=arb_mat(T) if T else None; s.cache={}
    def at(s,ds):
        """orthonormal columns at ds (a float)"""
        if ds in s.cache: return s.cache[ds]
        M,odd,_=fmap(s.L,arb(ds)); Mt=arb_mat(M).transpose()
        R=[]
        for X in (s.P,s.T,s.id):
            if X is None: R.append(None); continue
            Y=X*Mt; R.append(Y)
        N=len(odd); 
        U=[unit(Y) if Y is not None else None for Y in R]; A=U[0]; Gm=A.transpose()*A; Li=chol(Gm).inv(); V=[]
        for Y in U:
            if Y is None: V.append(None); continue
            Z=unit(Y*Li.transpose()); V.append(np.array([[float(x) for x in r] for r in tab(Z)]))
        s.cache[ds]=(V,Li,N); return s.cache[ds]
    def pts(s,l,Ds,ds):
        """columns of a spin at given dimensions, from the Taylor cells, in the basis of ds"""
        rows=[]
        for D in Ds:
            i=[q for q in range(len(s.l)) if s.l[q]==l and s.a[q]-1e-12<=D<=s.b[q]+1e-12][0]; x=arb(D)-arb((s.lo[i]+s.hi[i])/2); rows.append([sum((r[q].mid()*x**q for q in range(s.K)),arb(0)).mid() for r in s.c[i]])
        M,_,_=fmap(s.L,arb(ds)); _,Li,_=s.at(ds); Z=unit(unit(arb_mat(rows)*arb_mat(M).transpose())*Li.transpose()); return np.array([[float(x) for x in r] for r in tab(Z)])
    def solve(s,dss,mask,extra=None):
        """max t: beta*col >= t for all allowed columns at all ds in dss, |beta|<=1 (basis of the first ds)"""
        V0,Li0,N=s.at(dss[0]); rows=[]
        for ds in dss:
            V,Li,_=s.at(ds)
            if ds!=dss[0]: raise NotImplementedError
            rows+= [V[0][mask],V[2]]+([V[1]] if V[1] is not None else [])
        if extra is not None: rows.append(extra)
        A=np.vstack(rows); n=len(A); c=np.zeros(N+1); c[-1]=-1
        r=linprog(c,A_ub=np.hstack([-A,np.ones((n,1))]),b_ub=np.zeros(n),bounds=[(-1,1)]*N+[(None,1)],method='highs')
        return (r.x[-1],r.x[:-1],Li0) if r.status==0 else (None,None,None)
    def mask(s,eps,gap0=3.0,gap2=5.5):
        """allowed fields: scalars with eps[0]<=D<=eps[1] or D>=gap0, T, spin 2 from gap2, higher spins from the bound"""
        e=1e-9; m=s.pl>=4; m|=(s.pl==2)&((np.abs(s.pD-3)<e)|(s.pD>=gap2-e)); m|=(s.pl==0)&(s.pD>=gap0-e)
        if eps is not None: m|=(s.pl==0)&(s.pD>=eps[0]-e)&(s.pD<=eps[1]+e)
        return m
