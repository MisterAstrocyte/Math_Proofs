"""prove_points.py: COMPUTED WITH PROOF at single points (s,e) of the gap between e_*(s) and the street (order 4 family, e_3 = street + (s-1/8)).   All numbers are fractions, all steps in ball arithmetic.
At each point:  X_j = C_1j/C_j1 > 0,  and for every family i: a_n^(i) > 0 for n <= nb, Phi_i > 0 for 0 < 1-z <= x0, and (positive part of the integral over z < 1-x0) < (whole integral) at b = h_i+2nb.
By Step 9 of Theorem 1 then a_n^(i) > 0 for ALL n.  All inequalities are strict, so each point has a neighbourhood with the same property."""
import os as _os, sys as _sys; _sys.path.insert(0,_os.path.dirname(_os.path.abspath(__file__)))   # the modules lie next to this file
import sys, json, time, pathlib
from fractions import Fraction as Fr
from flint import arb, fmpq, arb_mat
from street4 import *
q=lambda x: arb(fmpq(x.numerator,x.denominator))
P=lambda s,x: x**2*(4+x)*(1+x-2*s)-(x+1)*(x-4*s)*(3*x-4*s)*(4+4*s-x)
def estar(s):
    a,b=(4+4*s)/3,Fr(2)
    if P(s,a)>=0: return (8*s+2)/3
    for _ in range(24):
        m=((a+b)/2).limit_denominator(10**6); a,b=(m,b) if P(s,m)<0 else (a,m)
    return 2+4*s-b
NZ,NX=60,200
zg=[arb(fmpq(1,50))+(arb(1)/2-arb(fmpq(1,50)))*k/NZ for k in range(NZ+1)]; X1=arb('1e-7'); lx=(arb(1)/2/X1).log(); xg=[X1*(lx*k/NX).exp() for k in range(NX)]+[arb(1)/2]
def prove(s,e2,e3,N=50,info=False):
    S_=q(s); o=Point(S_,q(e2)/2,q(e3)/2,N=N,conf=False)
    if not bound_tail(o,[x/2 for x in o.h],False): return False,'tail'
    k=arb(0)
    for F in o.f:
        for m in (N-1,N): k=k.max(abs(F[m])*RHO**m)
    o.K=arb(k.abs_upper())
    def err(y): qq=arb((y/RHO).abs_upper()); return arb(0,float((o.K*qq**(o.N+1)/(1-qq)).abs_upper()))
    o.err=err; E=arb_mat([[x for x in r] for r in taylor(o)]); D=arb_mat([[(-1)**m*E[i,m] for m in range(4)] for i in range(4)]); C=E.transpose().solve(D.transpose()).transpose()
    X=[C[0,j]/C[j,0] for j in range(4)]
    if not all(x>0 for x in X): return False,'X '+str([x.str(3) for x in X])
    pi=arb.pi(); S=[(pi*(x-S_)).sin()**2 for x in o.h]; row=[[C[i,j]*S[j] for j in range(4)] for i in range(4)]; zrow=[[sum((row[i][j]*C[j,l] for j in range(4)),arb(0)) for l in range(4)] for i in range(4)]
    ser=lambda F,u: sum((F[m]*u**m for m in range(1,N+1)),F[0])+err(u)
    y1=X1*X1/(1-X1); u=arb(0).union(arb(y1.abs_upper())); B=[abs(ser(o.f[j],u))*(o.h[j]/2*y1.log()).exp() for j in range(4)]; low=ser(o.f[0],u)
    Fx=[[o.fun(j,xg[k].union(xg[k+1])) for j in range(4)] for k in range(NX)]; W=[(((1-xg[k].union(xg[k+1]))/xg[k].union(xg[k+1])).log()*S_).exp() for k in range(NX)]
    Fz=[[o.fun(j,zg[k].union(zg[k+1])) for j in range(4)] for k in range(NZ)]
    z1=zg[0]; yy=z1*z1/(1-z1); uu=arb(0).union(arb(yy.abs_upper())); Bz=[abs(ser(o.f[j],uu))*(o.h[j]/2*yy.log()).exp() for j in range(4)]
    out=[]
    for i in range(4):
        if not row[i][0]*low-sum((abs(row[i][j])*B[j] for j in range(1,4)),arb(0))>0: return False,'near 1, family %d'%(i+1)
        vx=[sum((row[i][j]*Fx[k][j] for j in range(4)),arb(0))*W[k] for k in range(NX)]; vz=[sum((zrow[i][j]*Fz[k][j] for j in range(4)),arb(0)) for k in range(NZ)]
        k0=0
        while k0<NX and vx[k0]>0: k0+=1
        ok=False
        for nb in range(1,15):
            a=an(o,i,nb)
            if not a>0: return False,'a_%d family %d'%(nb,i+1)
            b=o.h[i]+2*nb; c=a*pi**2*(2*b).gamma()*(2*b-1).gamma()/(2*b.gamma()**4); T=arb(0); full=False
            for k in range(k0,NX):
                if not vx[k]<0: T+=arb(vx[k].abs_upper())*kb(b,1-xg[k])/(1-xg[k+1])**2*(xg[k+1]-xg[k])
            for k in range(NZ):
                if not vz[k]<0: T+=arb(vz[k].abs_upper())*kb(b,zg[k+1])/zg[k]**2*(zg[k+1]-zg[k])
            M=sum((abs(zrow[i][j])*Bz[j] for j in range(4)),arb(0)); T+=arb(M.abs_upper())*kb(b,z1)/z1**2*z1 if b>2 else arb(M.abs_upper())*kb(b,z1)/z1**b*(z1**(b-1)/(b-1))*2
            if c-T>0: ok=True; break
        if not ok: return False,'integral family %d'%(i+1)
        out.append((nb,k0,float((T/c).mid())))
    return True,out
if __name__=='__main__':
    # usage: python prove_points.py            all 90 points (about 10 minutes), writes ../data/points_gap.json
    #        python prove_points.py 0 30       points number 0 ... 29, writes ../data/points_gap_0_30.json
    t=time.time(); res=[]; bad=[]; grid=[]
    for sg in (Fr(3,10000),Fr(1,1000),Fr(2,1000),Fr(4,1000),Fr(7,1000),Fr(10,1000),Fr(14,1000),Fr(18,1000),Fr(22,1000),Fr(243,10000)):
        s=Fr(1,8)+sg; st=(8*s+2)/3; lo=estar(s)
        for f in (Fr(0),Fr(1,10),Fr(1,4),Fr(2,5),Fr(11,20),Fr(7,10),Fr(17,20),Fr(19,20),Fr(99,100)): grid.append((s,(lo+(st-lo)*f).limit_denominator(10**6),st+sg))
    a,b=(int(sys.argv[1]),int(sys.argv[2])) if len(sys.argv)>2 else (0,len(grid))
    for s,e,e3 in grid[a:b]: r=prove(s,e,e3); (res if r[0] else bad).append((str(s),str(e),r[1]))
    print('points %d to %d: proved %d, not proved %d'%(a,min(b,len(grid)),len(res),len(bad)),bad,'%.0fs'%(time.time()-t))
    if res: print('largest share of the bad part, families 1..4:',['%.3f'%max(r[2][i][2] for r in res) for i in range(4)],'; nb used:',[sorted(set(r[2][i][0] for r in res)) for i in range(4)])
    json.dump(dict(proved=res,bad=bad),open(pathlib.Path(__file__).resolve().parent.parent/'data'/('points_gap.json' if len(sys.argv)<3 else 'points_gap_%d_%d.json'%(a,b)),'w'))
