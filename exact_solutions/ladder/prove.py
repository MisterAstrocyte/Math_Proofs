"""prove.py: ball arithmetic proof (python-flint) that an exact solution with p = 2s = 1 exists whose fields are 0, e and D_n = 1+n+gam_n (n = 1,3,5,...), one field per interval of length 2.
Unknown: gam_n, P_n for all odd n.  Equations for all odd n:   Phi_n = g B_n(e) + sum_k P_k B_n(D_k) = 0,   Psi_n = 2 + g r_n(e) + sum_k P_k r_n(D_k) = 0.
Set X: |gam_n-gamc_n| <= rg_n, |P_n-Pc_n| <= rP_n for n <= n1 = 2N-1;   gam_n = [c-,c+]/(n(n+1)),  |P_n-2| <= rhoP/sqrt(n(n+1)) for n > n1.
Finite rows: Krawczyk operator with the tail as a ball.  Tail rows: solved for gam_n, P_n, bounds uniform in n.  The map sends X into itself => fixed point (Schauder-Tychonoff)."""
import os; HERE=os.path.dirname(os.path.abspath(__file__))
from flint import arb, arb_mat, fmpq, ctx
import numpy as np, json, sys, time, math
sys.path.insert(0,HERE); import num
ctx.prec=128
pi=arb.pi(); four=4/pi**2
def hull(a,b): return arb(a).union(arb(b))
def up(x): return arb(arb(x).abs_upper())
def pm(x): x=up(x); return hull(-x,x)
def Iball(nu,mmax,K,deriv=False):
    """I_m(nu), m = 0..mmax (and d/dnu) from the three term recursion, closed at rung K with |I_K - 1/(2 D_K)| <= 1/(4 lam D_K), |I'_K| <= (2nu+1)(1+1/(2lam))/(2 lam D_K)"""
    lam=nu*(nu+1); two=2*lam; x=[];y=[]
    for m in range(K):
        u=arb((m+1)**3)/(2*m+1); l=arb(m**3)/(2*m+1); d=m*(m+1)+1+two
        den=d-l*x[-1] if m else d; x.append(u/den); y.append((1-l*y[-1])/den if m else 1/den)
    D=K*(K+1)+lam+1; I=[None]*(K+1); I[K]=(1+pm(1/(2*lam)))/(2*D)
    for m in range(K-1,-1,-1): I[m]=y[m]-x[m]*I[m+1]
    if not deriv: return I[:mmax+1],None
    y=[]; tw=-2*(2*nu+1)
    for m in range(K):
        l=arb(m**3)/(2*m+1); d=m*(m+1)+1+two; den=d-l*x[m-1] if m else d; y.append((tw*I[m]-l*y[-1])/den if m else tw*I[m]/den)
    J=[None]*(K+1); J[K]=pm((2*nu+1)*(1+1/(2*lam))/(2*lam*D))
    for m in range(K-1,-1,-1): J[m]=y[m]-x[m]*J[m+1]
    return I[:mmax+1],J[:mmax+1]
def Hbound(nu,mmax):
    """|I''_m| <= t2/D_m from the walker barrier 1/D_m:  |I| <= t0/D, |I'| <= t1/D, |I''| <= t2/D  with  t0 = (1+1/(2 lam))/2, t1 = (2nu+1) t0/lam, t2 = (4(2nu+1) t1 + 4 t0)/(2 lam)"""
    lam=nu*(nu+1); t0=(1+1/(2*lam))/2; t1=(2*nu+1)*t0/lam; t2=(4*(2*nu+1)*t1+4*t0)/(2*lam); return [pm(t2/(m*(m+1)+lam+1)) for m in range(mmax+1)]
def Hball(nu,mmax,K):
    """I''_m on a ball nu by the recursion (X+1+2lam) I'' + ... = -4 I - 4(2nu+1) I'"""
    I,J=Iball(nu,K,K,True); lam=nu*(nu+1); two=2*lam; x=[];y=[]; tw=4*(2*nu+1)
    for m in range(K):
        u=arb((m+1)**3)/(2*m+1); l=arb(m**3)/(2*m+1); d=m*(m+1)+1+two; f=-4*I[m]-tw*J[m]
        den=d-l*x[-1] if m else d; x.append(u/den); y.append((f-l*y[-1])/den if m else f/den)
    H=[None]*(K+1); H[K]=Hbound(nu,K)[K]
    for m in range(K-1,-1,-1): H[m]=y[m]-x[m]*H[m+1]
    return H[:mmax+1]
def hulls(I0,J0,nu,delta,mmax,small):
    """tables of I and I' on the ball nu = nu0 + delta from the tight tables at nu0"""
    H=Hball(nu,mmax,max(150,mmax+20)) if small else Hbound(nu,mmax); J=[a+b*delta for a,b in zip(J0,H)]; return [a+b*delta for a,b in zip(I0,J)],J
def Cf(g): return four*(pi*g/2).sin()**2
def Sf(g): return (pi*g).sin()/pi
def values(n,gam,ns,I):
    """B_k(nu), r_k(nu) for odd k in ns, nu = n+gam  (at k = n without division by gam)"""
    nu=n+gam; lam=nu*(nu+1); t=2*nu+1; s=(gam/2).sinc_pi(); S0=gam.sinc_pi(); C=(gam*s)**2; S=gam*S0; B=[];R=[]
    for k in ns:
        if k==n: tw=1+gam/(2*n+1+gam); B.append(gam*s*s*(tw-t*gam*2*I[k])); R.append(-S0*(tw+t*gam*2*I[k]))
        else: a=1/(lam-k*(k+1)); B.append(t*C*(a-2*I[k])); R.append(-t*S*(a+2*I[k]))
    return B,R
def sincs(gam):
    """s = sinc(gam/2), s', S0 = sinc(gam), S0'  (sinc x = sin(pi x)/(pi x)); C = gam^2 s^2, S = gam S0.  For 0 < gam < 1 the series of the derivatives alternate:
    s' = -(pi^2 gam/12)(1-th (pi gam)^2/40),  S0' = -(pi^2 gam/3)(1-th (pi gam)^2/10),  0 <= th <= 1"""
    y=(pi*gam)**2; th=hull(0,1); return (gam/2).sinc_pi(),-(pi**2*gam/12)*(1-th*y/40),gam.sinc_pi(),-(pi**2*gam/3)*(1-th*y/10)
def derivs(n,gam,ns,I,J):
    nu=n+gam; lam=nu*(nu+1); t=2*nu+1; s,s1,S0,S01=sincs(gam); C=gam**2*s*s; S=gam*S0; C1=2*gam*S0; S1=(pi*gam).cos(); dB=[];dR=[]
    for k in ns:
        if k==n:
            w=2*n+1+gam; tw=1+gam/w; dtw=(2*n+1)/w**2
            dB.append((s*s+2*gam*s*s1)*tw+gam*s*s*dtw-gam*((2*gam*s*s+t*2*S0)*2*I[k]+t*gam*s*s*2*J[k])); dR.append(-(S01*tw+S0*dtw)-2*gam*S0*2*I[k]-t*(S0+gam*S01)*2*I[k]-t*gam*S0*2*J[k])
        else:
            a=1/(lam-k*(k+1)); a1=-t*a*a; L=a-2*I[k]; K=a+2*I[k]; dB.append(gam*((2*gam*s*s+t*2*S0)*L+t*gam*s*s*(a1-2*J[k]))); dR.append(-(2*S+t*S1)*K-t*S*(a1+2*J[k]))
    return dB,dR
def center(e,g,N,M=20001):
    """ordinary numbers: Newton with the tail gam = c/X, P = 2"""
    ns=2*np.arange(N)+1; k=np.arange(2*N+1,M,2.); X=k*(k+1); nue=e-1; gam=P=None; c=0.
    hatB=lambda nu: 4/np.pi**2*(2*nu+1)*np.cos(np.pi*nu/2)**2
    gam,P,F=num.solve(e,g,N)
    for it in range(30):
        gk=c/X; nk=k+gk; lk=nk*(nk+1); Xn=(ns*(ns+1.))[:,None]; Bk=(2*nk+1)*gk**2*(1/(lk-Xn)-1/(lk+Xn+1)); Rk=-(2*nk+1)*gk*(1/(lk-Xn)+1/(lk+Xn+1)); tail=np.r_[2*Bk.sum(1),2*Rk.sum(1)]
        tail[N:]-= 2*2*c*2*(1/(4.*M**2))
        for j in range(3):
            F,R,B=num.residual(gam,P,e,g); F=F+tail; h=1e-5; nu=ns+gam; Bp=(num.Btab(nu+h,ns)-num.Btab(nu-h,ns))/(2*h); Rp=(num.rtab(nu+h,2*N-1)[ns]-num.rtab(nu-h,2*N-1)[ns])/(2*h)
            J=np.block([[Bp*P,B[:,1:]],[Rp*P,R[ns][:,1:]]]); d=np.linalg.solve(J,-F); gam=gam+d[:N]; P=P+d[N:]
        c1=g*hatB(nue)+(P*hatB(ns+gam)).sum()+2*((2*k+1)*gk**2).sum()
        if abs(c1-c)<1e-13: break
        c=c1
    return gam,P,c,J
def tail_V(nu,I,n1):
    """bound for sup over n >= n1+2 of 2 X_n |V_n(nu)|, V_n = I_n - 1/(2 D_n):  |V_m| <= C q^(-b) for all m >= n1, q = m+1/2, with b = min(5/2, 2+nu) (barrier q^(-b)); returned 2 C (n1+5/2)^(2-b)"""
    b=arb(min(2.5,round(2+float(nu.lower()),4)))
    lam=nu*(nu+1); q0=n1+arb(1)/2; V=I[n1]-1/(2*(n1*(n1+1)+lam+1)); t=hull(0,1/q0)
    # (E(t)-1)/t^2 with E = ((1+t/2)^3 (1+t)^-b + (1-t/2)^3 (1-t)^-b)/2 : Taylor, E2 = b^2/2-b+3/4, remainder t^2 * |E''''|/24
    f4=lambda t: sum(math.comb(4,j)*(1+t/2)**(3-j)*[1,arb(3)/2,arb(3)/2,arb(3)/4,0][j]*fall(-b,4-j)*(1+t)**(-b-4+j) for j in range(4))
    rem=up((f4(t)+f4(-t))/48)*up(t)**2; coef=2*lam+arb(3)/4-(b*b/2-b+arb(3)/4)-rem
    if not coef>0: return arb('inf')
    s=((2*lam+1)*(1+0*t)+(lam/2+arb(3)/4)*t*t)/((1-t)**2*(1+t)**2)      # s_m q^4 <= this  (D_m >= q^2, D_(m+-1) >= (q+-1)^2)
    return 2*up(up(V)*q0**b).max(up(s)*q0**(b-4)/coef)*(q0+2)**(2-b)
def fall(a,j):
    r=arb(1)
    for i in range(j): r=r*(a-i)
    return r
def prove(e,g,N=40,rho_g=.005,rho_P=.12,M=4001,verbose=True,save=None,Ke=6000,K1=2000,Kf=600,cen=None):
    """e and g: exact numbers or balls (then the statement holds for every pair in the box)"""
    t0=time.time(); say=(lambda *a: print(*a,flush=True)) if verbose else (lambda *a: None)
    ns=[2*j+1 for j in range(N)]; n1=2*N-1; n2=n1+2; gc,Pc,c,Jd=cen or center(float(e),float(g),N); e=arb(e); g=arb(g); nue=e-1; lame=nue*(nue+1)
    cm,cp=arb(c-rho_g),arb(c+rho_g); 
    if not (cm>0 and lame>0): return None
    X2=arb(n2*(n2+1)); gmax=cp/X2; kk=1+2*gmax+1/X2      # kk bounds 1+2 gam and 1+1/(2 lam) in the tail
    if not (kk<arb(1.01) and X2>1000 and cp<arb(n2+1)/10): return None      # small shifts in the tail (used in the constants of the uniqueness part)
    Pmax=2+rho_P/X2.sqrt(); say('centre c = %.6f'%c,' gam',np.round(gc[:4],6),' P',np.round(Pc[:4],6))
    # finite rows at the centre
    gb=[arb(float(x)) for x in gc]; Pb=[arb(float(x)) for x in Pc]
    nu0=arb(nue.mid()); g0=arb(g.mid()); de=nue-nu0; dg=g-g0; lam0=nu0*(nu0+1); Ie,Je0=Iball(nu0,n1,Ke,True)
    he=four*(2*nue+1)*(pi*nue/2).cos()**2; se=(2*nue+1)*nue.sin_pi()/pi; he0=four*(2*nu0+1)*(pi*nu0/2).cos()**2; se0=(2*nu0+1)*nu0.sin_pi()/pi
    Fg=[he0*(1/(lam0-k*(k+1))-2*Ie[k]) for k in ns]+[se0*(1/(lam0-k*(k+1))+2*Ie[k]) for k in ns]      # B_n(e0), r_n(e0)
    Phi=[g0*x for x in Fg[:N]]; Psi=[2+g0*x for x in Fg[N:]]; Ip=[]; Jp=[]; wide=bool(de.abs_upper()>1e-25); Fe=[arb(0)]*(2*N)
    if wide:      # d/de of g B_n(e), g r_n(e) on the box;  I_m(e) = I_m(e0) + I_m'(box) (e-e0)
        Ie,Je=hulls(Ie,Je0,nue,de,n1,True); t=2*nue+1; co=(pi*nue/2).cos()**2; si=nue.sin_pi()/pi; dh=four*(2*co-t*pi/2*nue.sin_pi()); ds=2*si+t*nue.cos_pi()
        for i,k in enumerate(ns):
            a=1/(lame-k*(k+1)); a1=-t*a*a; Fe[i]=g*(dh*(a-2*Ie[k])+he*(a1-2*Je[k])); Fe[N+i]=g*(ds*(a+2*Ie[k])+se*(a1+2*Je[k]))
    for j,n in enumerate(ns):
        I,J=Iball(n+gb[j],n1,max(Kf,3*n) if n>5 else K1,True); Ip.append(I); Jp.append(J); B,R=values(n,gb[j],ns,I)
        for i in range(N): Phi[i]+=Pb[j]*B[i]; Psi[i]+=Pb[j]*R[i]
    say('  tables done %.1fs'%(time.time()-t0),' residual without tail: Phi %.1e Psi %.1e'%(max(abs(float(x)) for x in Phi),max(abs(float(x)) for x in Psi)))
    # tail contributions to the finite rows
    tau=[arb(0)]*N; ps=[arb(0)]*N; tmax=[arb(0)]*N; smA=[arb(0)]*N; smB=[arb(0)]*N
    for k in range(n2,M+1,2):
        X=arb(k*(k+1)); gk=hull(cm,cp)/X; nu=k+gk; lam=nu*(nu+1); t=2*nu+1; Pk=2+pm(rho_P/X.sqrt()); w=Pk*t*Sf(gk); u=Pk*t*Cf(gk); th=pm(1/(2*lam))
        for i,n in enumerate(ns):
            a=1/(lam-n*(n+1)); d=(1+th)/(lam+n*(n+1)+1); ps[i]-=w*(a+d); tau[i]+=u*(a-d); tmax[i]+=up(u*a); smA[i]+=up(Pk*t/X*(a+d)); smB[i]+=up(w*(a+d))
    fac=1/(1-arb(n1*(n1+1))/(M*(M+1))); restPsi=Pmax*cp*2*(fac+1+arb(1)/M)/(4*arb(M)**2); restPhi=Pmax*cp**2*2*fac/(arb(8)*arb(M)**4)*2
    for i in range(N): Phi[i]+=tau[i]+hull(0,restPhi); Psi[i]+=ps[i]+hull(-restPsi,0)
    say('  with tail (centre, radius): Phi %.1e Psi %.1e'%(max(float(x.abs_upper()) for x in Phi),max(float(x.abs_upper()) for x in Psi)),'%.1fs'%(time.time()-t0))
    A=np.linalg.inv(Jd); FF=Phi+Psi; Aa=arb_mat([[arb(float(A[i,j])) for j in range(2*N)] for i in range(2*N)]); hE=up(de); hG=up(dg)
    # on a box the centre is moved linearly with (e,g):  xc(e,g) = xc + xe (e-e0) + xg (g-g0);  F(xc(e,g);e,g) lies in F(xc;e0,g0) + (F_e + J xe)(e-e0) + (F_g + J xg)(g-g0), all derivatives on the box
    if wide or hG>1e-25:
        t=2*nue+1; Fgb=[he*(1/(lame-k*(k+1))-2*Ie[k]) for k in ns]+[se*(1/(lame-k*(k+1))+2*Ie[k]) for k in ns]
        xe=-A@np.array([float(x.mid()) for x in Fe]); xg=-A@np.array([float(x.mid()) for x in Fgb])
    else: Fgb=Fg; xe=np.zeros(2*N); xg=np.zeros(2*N)
    spread=[up(arb(abs(float(xe[i]))))*hE+up(arb(abs(float(xg[i]))))*hG for i in range(2*N)]; vec=lambda y: arb_mat([[x if isinstance(x,arb) else arb(float(x))] for x in y])
    AF0=Aa*vec(FF); AFe=Aa*vec(Fe); AFg=Aa*vec(Fgb); vxe=vec(xe); vxg=vec(xg)
    r=[float(up(AF0[i,0]))*1.5+.05*float(spread[i])+1e-12 for i in range(2*N)]; ok=False; Ih=[None]*N
    for trial in range(9):
        rr=[up(spread[i]+arb(r[i])) for i in range(2*N)]
        if not max(float(x) for x in rr)<.5 or any(gc[j]-float(rr[j])<=0 for j in range(N)): return None
        Jb=[[None]*(2*N) for _ in range(2*N)]
        for j,n in enumerate(ns):
            G=gb[j]+pm(rr[j]); PP=Pb[j]+pm(rr[N+j]); I,J=hulls(Ip[j],Jp[j],n+G,pm(rr[j]),n1,n==1); Ih[j]=I; dB,dR=derivs(n,G,ns,I,J); B,R=values(n,G,ns,I)
            for i in range(N): Jb[i][j]=PP*dB[i]; Jb[N+i][j]=PP*dR[i]; Jb[i][N+j]=B[i]; Jb[N+i][N+j]=R[i]
        E=Aa*arb_mat(Jb); we=AFe+E*vxe; wg=AFg+E*vxg; new=[]; lin=[]
        for i in range(2*N):
            s=arb(0)
            for j in range(2*N): s+=up((1 if i==j else 0)-E[i,j])*arb(r[j])
            lin.append(s); new.append(up(up(AF0[i,0])+up(we[i,0])*hE+up(wg[i,0])*hG+s))
        ok=all(new[i]<arb(r[i]) for i in range(2*N)); say('  Krawczyk trial',trial,'ok' if ok else 'no','largest new/r %.3f'%max(float(new[i])/r[i] for i in range(2*N)),'%.1fs'%(time.time()-t0))
        if ok: kap=max(float(lin[i].abs_upper())/r[i] for i in range(2*N))*1.0000001; break
        r=[float(x)*1.25+.2*r_ for x,r_ in zip(new,r)]
    if not ok: return None
    r0=r; r=[float(x)*1.0000001 for x in rr]      # hull over the box (r0: radius around the moved centre)
    # A is invertible: sum_j |1 - A J|_ij r_j < r_i for all i, so 1 - A J has norm < 1 in the norm max |x_i|/r_i
    GG=[gb[j]+pm(r[j]) for j in range(N)]; PPs=[Pb[j]+pm(r[N+j]) for j in range(N)]
    # tail rows Phi_n, n >= n2: X_n gam_n
    T=hull(0,1/X2); q2=n2+arb(1)/2
    def hX(lam): return (2+T)/(1+T-lam*(lam+1)*T*T)
    ve=tail_V(nue,Ie,n1); num_=g*he*(hX(lame)+pm(ve)); info=[float(ve)]; vt=[]
    for j,n in enumerate(ns):
        nu=n+GG[j]; lam=nu*(nu+1); w=PPs[j]*(2*nu+1)*Cf(GG[j])
        if n<=5: v=tail_V(nu,Ih[j],n1); info.append(float(v)); vt.append(v)
        else: v=1/(2*lam)
        num_+=w*(hX(lam)+pm(v))
    E3=Pmax*cp**2*(1/(1-gmax/2))*(arb(n2)+2+2*kk)/(n2+1)/(2*(n2-1)); num_+=pm(E3)
    eta=hull(-(pi*gmax)**2/12-gmax*(2*n2+kk)*kk/(2*X2),gmax/(2*n2+1)); q=num_/((2+pm(rho_P/X2.sqrt()))*(1+eta)); okg=bool(q>cm and q<cp)
    say('  tail rows Phi: X_n gam_n in [%.6f, %.6f], allowed [%.6f, %.6f]'%(float(q.lower()),float(q.upper()),float(cm),float(cp)),okg,' coupling of the tail with itself %.1e'%float(E3),' V constants',info)
    # tail rows Psi_m, m >= n2: sqrt(X_m)|P_m-2|
    W=lambda lam: X2.sqrt()*((2*lam+1)/((X2-lam)*(X2+lam+1))+1/(2*lam*(X2+lam+1)))
    fin=g*up(se)*W(lame)
    for j,n in enumerate(ns): nu=n+GG[j]; fin+=PPs[j]*(2*nu+1)*Sf(GG[j])*W(nu*(nu+1))
    m=arb(n2); f1=(1+2*m.log()-(2*arb(n2-1)).log())/(2*m)/(1-gmax/2); f2=((1+m/2).log()+arb(0.5773))/(4*m); f3=kk/(4*arb(n2-1)); far=2*Pmax*cp*(f1+f2+f3); et=(pi*gmax)**2/6+gmax/(2*n2+1)+gmax*(2*n2+kk)*kk/(2*X2)
    tot=(fin+far+2*X2.sqrt()*et)/(1-et); okP=bool(tot<rho_P)
    say('  tail rows Psi: sqrt(X_m)|P_m-2| <= %.5f (finite part %.5f, tail %.5f), allowed %.5f'%(float(tot.upper()),float(fin.upper()),float(far.upper()),rho_P),okP)
    # uniqueness in X: a = finite part in units of the radii, b = sup X_n |d gam_n|, c = sup sqrt(X_n) |d P_n|;  (a,b,c) <= Mx (a,b,c)
    sq=X2.sqrt(); Pmin=2-rho_P/sq; ph=1+8*gmax; ze=10*gmax; far_=far
    aA=[2*ph/cp*(tmax[i]+restPhi) for i in range(N)]+[ph*(smA[i]+restPsi/cp) for i in range(N)]; aB=[(tmax[i]+restPhi)/(Pmax*sq) for i in range(N)]+[(smB[i]+restPsi)/(Pmin*sq) for i in range(N)]
    al=[max(float((sum((abs(arb(float(A[i,j])))*v[j] for j in range(2*N)),arb(0))).abs_upper())/r0[i] for i in range(2*N))*1.0000001 for v in (aA,aB)]
    b1=arb(0); g1=arb(0)
    for j,n in enumerate(ns):
        G=GG[j]; nu=n+G; lam=nu*(nu+1); t=2*nu+1; C=up(Cf(G)); S=up(Sf(G)); C1=up(2/pi*(pi*G).sin()); v=vt[j] if j<3 else 1/(2*lam); Lx=up(hX(lam))+v; dLx=t*(X2/(X2-lam)**2+(1+1/(2*lam))/lam)
        b1+=arb(r0[N+j])*t*C*Lx+PPs[j]*arb(r0[j])*((2*C+t*C1)*Lx+t*C*dLx)
        g1+=arb(r0[N+j])*t*S*W(lam)+PPs[j]*arb(r0[j])*((2*S+t)*W(lam)+t*S*sq*t*(1/(X2-lam)**2+(1+1/(2*lam))/(lam*(X2+lam+1))))
    db=Pmin*(1-ze); dc=1-et
    Mx=[[arb(kap),arb(al[0]),arb(al[1])],[b1/db,2*ph*E3/cp/db,(kk*cp/sq+E3/(Pmax*sq))/db],[g1/dc,(Pmax*2/n2/sq+ph*far/cp)/dc,far/(Pmax*sq)/dc]]
    Mf=np.array([[float(x.abs_upper()) for x in row] for row in Mx]); w_,V_=np.linalg.eig(Mf); k_=int(np.argmax(w_.real)); vec=np.abs(V_[:,k_].real)+1e-12; vv=[arb(float(x)) for x in vec]
    okU=all(bool(sum((Mx[i][j]*vv[j] for j in range(3)),arb(0))<vv[i]) for i in range(3)); say('  uniqueness in X: matrix',[['%.1e'%x for x in row] for row in Mf],'spectral radius %.4f'%w_.real.max(),okU)
    pos=all(x>0 for x in GG) and all(x>0 for x in PPs); say('  all gam_n > 0 and P_n > 0:',pos,' largest radius gam %.1e P %.1e'%(max(r[:N]),max(r[N:])),'time %.1fs'%(time.time()-t0))
    res=dict(e=str(e),g=str(g),N=N,n1=n1,c=c,rho_g=rho_g,rho_P=rho_P,gam=[float(x) for x in gc],P=[float(x) for x in Pc],rad_gam=r[:N],rad_P=r[N:],r0=r0,tilt_e=[float(x) for x in xe],tilt_g=[float(x) for x in xg],ok=bool(ok and okg and okP and pos),unique=bool(okU),contraction=float(w_.real.max()),tail_gam=[float(q.lower()),float(q.upper())],tail_P=float(tot.upper()))
    if save: json.dump(res,open(save,'w'),indent=0)
    return res
if __name__=='__main__':
    r=prove(fmpq(3,2),fmpq(1,2),save=HERE+'/proof_e1.5_g0.5.json'); print('RESULT',r and (r['ok'],r['unique']))
    if r:
        for j in range(8): print('  D_%d = %.8f +- %.1e   P_%d = %.7f +- %.1e'%(j,2*j+2+r['gam'][j],r['rad_gam'][j],j,r['P'][j],r['rad_P'][j]))
