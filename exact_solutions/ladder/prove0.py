"""prove0.py: the strip 0 < g <= g1 next to the free fermion.  Everything is divided by g:  gam_n = g y_n, P_n = 2 + g z_n,  F~ = (Phi/g, Psi/g).  On the ball g in [0,g1] all quantities are regular:
Phi_n/g = B_n(e) + P_n y_n s^2 (t/w - t gam 2 I_n) + sum_{k != n} P_k t g y_k^2 s^2 L_n(nu_k),
Psi_n/g = r_n(e) - z_n S0 (t/w + t gam 2 I_n) + 2 ( (1-S0)/g - S0 y_n/w - S0 t y_n 2 I_n ) - sum_{k != n} P_k t y_k S0 K_n(nu_k),   (1-S0)/g = g y^2 pi^2/6 (1-th (pi gam)^2/20).
The rest is the proof of prove.py with x = (y,z)."""
import os; HERE=os.path.dirname(os.path.abspath(__file__))
import sys, time, json
sys.path.insert(0,HERE); import prove as pr
from prove import *
def scaled(n,g,y,z,ns,I):
    """contribution of the field k = n (column) to Phi/g and Psi/g for all odd rows, without the 2 of the own row counted separately"""
    gam=g*y; nu=n+gam; lam=nu*(nu+1); t=2*nu+1; s=(gam/2).sinc_pi(); S0=gam.sinc_pi(); P=2+g*z; w=2*n+1+gam; f=[];h=[]
    for k in ns:
        if k==n: th=hull(0,1); f.append(P*y*s*s*(1+gam/w-t*gam*2*I[k])); h.append(-z*S0*(1+gam/w+t*gam*2*I[k])+2*(g*y*y*pi**2/6*(1-th*(pi*gam)**2/20)-S0*y/w-S0*t*y*2*I[k]))
        else: a=1/(lam-k*(k+1)); f.append(P*t*g*y*y*s*s*(a-2*I[k])); h.append(-P*t*y*S0*(a+2*I[k]))
    return f,h
def strip(e0,e1,g1,N=16,M=801,Ke=800,K1=400,Kf=200,verbose=False):
    say=(lambda *a: print(*a,flush=True)) if verbose else (lambda *a: None)
    ns=[2*j+1 for j in range(N)]; n1=2*N-1; n2=n1+2; em=float((e0+e1)/2); gm=float(g1)/2; gc,Pc,c,Jd=pr.center(em,gm,N); yc=gc/gm; zc=(Pc-2)/gm; c=c/gm
    e=hull(e0,e1); G1=arb(g1); g=hull(0,G1); nue=e-1; lame=nue*(nue+1); nu0=arb(nue.mid()); de=nue-nu0; lam0=nu0*(nu0+1); hE=up(de); rho_g=.12*c+3*c*float(hE); rho_P=.35+1.0*c
    for attempt in range(3):
        cm,cp=arb(c-rho_g),arb(c+rho_g); X2=arb(n2*(n2+1)); sq=X2.sqrt(); gmax=G1*cp/X2; kk=1+2*gmax+1/X2; Pmax=2+G1*rho_P/sq; Pmin=2-G1*rho_P/sq
        if not (cm>0 and lame>0 and kk<arb(1.01) and G1*cp<arb(n2+1)/10 and Pmin>1): return None
        yb=[arb(float(x)) for x in yc]; zb=[arb(float(x)) for x in zc]; Ie,Je0=Iball(nu0,n1,Ke,True); t0_=2*nu0+1; he0=four*t0_*(pi*nu0/2).cos()**2; se0=t0_*nu0.sin_pi()/pi
        Phi=[he0*(1/(lam0-k*(k+1))-2*Ie[k]) for k in ns]; Psi=[se0*(1/(lam0-k*(k+1))+2*Ie[k]) for k in ns]
        Ie,Je=hulls(Ie,Je0,nue,de,n1,True); t=2*nue+1; co=(pi*nue/2).cos()**2; si=nue.sin_pi()/pi; he=four*t*co; se=t*si; dh=four*(2*co-t*pi/2*nue.sin_pi()); ds=2*si+t*nue.cos_pi(); Fe=[None]*(2*N)
        for i,k in enumerate(ns): a=1/(lame-k*(k+1)); a1=-t*a*a; Fe[i]=dh*(a-2*Ie[k])+he*(a1-2*Je[k]); Fe[N+i]=ds*(a+2*Ie[k])+se*(a1+2*Je[k])
        Ip=[];Jp=[]; mid=[arb(gm)*y for y in yb]
        for j,n in enumerate(ns):
            I,J=Iball(n+mid[j],n1,max(Kf,3*n) if n>5 else K1,True); Ip.append(I); Jp.append(J); I,_=hulls(I,J,n+g*yb[j],g*yb[j]-mid[j],n1,n==1); f,h=scaled(n,g,yb[j],zb[j],ns,I)
            for i in range(N): Phi[i]+=f[i]; Psi[i]+=h[i]
        tmax=[arb(0)]*N; smA=[arb(0)]*N; smB=[arb(0)]*N
        for k in range(n2,M+1,2):
            X=arb(k*(k+1)); y=hull(cm,cp)/X; gk=g*y; nu=k+gk; lam=nu*(nu+1); t=2*nu+1; Pk=2+g*pm(rho_P/X.sqrt()); w=Pk*t*y*gk.sinc_pi(); u=Pk*t*g*(y*(gk/2).sinc_pi())**2; th=pm(1/(2*lam))
            for i,n in enumerate(ns): a=1/(lam-n*(n+1)); d=(1+th)/(lam+n*(n+1)+1); Psi[i]-=w*(a+d); Phi[i]+=u*(a-d); tmax[i]+=up(u*a); smA[i]+=up(Pk*t/X*(a+d)); smB[i]+=up(w*(a+d))
        fac=1/(1-arb(n1*(n1+1))/(M*(M+1))); restPsi=Pmax*cp*2*(fac+1+arb(1)/M)/(4*arb(M)**2); restPhi=G1*Pmax*cp**2*2*fac/(arb(8)*arb(M)**4)*2
        for i in range(N): Phi[i]+=hull(0,restPhi); Psi[i]+=hull(-restPsi,0)
        A=np.linalg.inv(Jd); FF=Phi+Psi; Aa=arb_mat([[arb(float(A[i,j])) for j in range(2*N)] for i in range(2*N)]); vec=lambda y: arb_mat([[x if isinstance(x,arb) else arb(float(x))] for x in y])
        xe=-A@np.array([float(x.mid()) for x in Fe]); spread=[up(arb(abs(float(xe[i]))))*hE for i in range(2*N)]; AF0=Aa*vec(FF); AFe=Aa*vec(Fe); vxe=vec(xe); r=[float(up(AF0[i,0]))*1.3+.05*float(spread[i])+1e-12 for i in range(2*N)]; ok=False; Ih=[None]*N
        for trial in range(8):
            rr=[up(spread[i]+arb(r[i])) for i in range(2*N)]
            if any(yc[j]-float(rr[j])<=0 for j in range(N)): return None
            Jb=[[None]*(2*N) for _ in range(2*N)]
            for j,n in enumerate(ns):
                Y=yb[j]+pm(rr[j]); G=g*Y; PP=2+g*(zb[j]+pm(rr[N+j])); I,J=hulls(Ip[j],Jp[j],n+G,G-mid[j],n1,n==1); Ih[j]=I; dB,dR=derivs(n,G,ns,I,J); B,R=values(n,G,ns,I)
                for i in range(N): Jb[i][j]=PP*dB[i]; Jb[N+i][j]=PP*dR[i]; Jb[i][N+j]=B[i]; Jb[N+i][N+j]=R[i]
            E=Aa*arb_mat(Jb); we=AFe+E*vxe; new=[]; lin=[]
            for i in range(2*N):
                s=arb(0)
                for j in range(2*N): s+=up((1 if i==j else 0)-E[i,j])*arb(r[j])
                lin.append(s); new.append(up(up(AF0[i,0])+up(we[i,0])*hE+s))
            ok=all(new[i]<arb(r[i]) for i in range(2*N)); say('  Krawczyk',trial,ok,max(float(new[i])/r[i] for i in range(2*N)))
            if ok: kap=max(float(lin[i].abs_upper())/r[i] for i in range(2*N))*1.0000001; break
            r=[float(x)*1.25+.2*r_ for x,r_ in zip(new,r)]
        if not ok: return None
        r0=r; YY=[yb[j]+pm(rr[j]) for j in range(N)]; ZZ=[zb[j]+pm(rr[N+j]) for j in range(N)]; T=hull(0,1/X2); hX=lambda lam: (2+T)/(1+T-lam*(lam+1)*T*T)
        ve=tail_V(nue,Ie,n1); num_=he*(hX(lame)+pm(ve)); vs=[]
        W=lambda lam: sq*((2*lam+1)/((X2-lam)*(X2+lam+1))+1/(2*lam*(X2+lam+1))); fin=up(se)*W(lame); b1=arb(0); q1=arb(0)
        for j,n in enumerate(ns):
            G=g*YY[j]; nu=n+G; lam=nu*(nu+1); t=2*nu+1; PP=2+g*ZZ[j]; v=tail_V(nu,Ih[j],n1) if n<=5 else 1/(2*lam); s=(G/2).sinc_pi(); num_+=PP*t*g*(YY[j]*s)**2*(hX(lam)+pm(v)); fin+=PP*t*YY[j]*G.sinc_pi()*W(lam)
            C=up((G*s)**2); S=up(G*G.sinc_pi()); C1=up(2*G*G.sinc_pi()); Lx=up(hX(lam))+v; dLx=t*(X2/(X2-lam)**2+(1+1/(2*lam))/lam)
            b1+=arb(r0[N+j])*t*C*Lx+PP*arb(r0[j])*((2*C+t*C1)*Lx+t*C*dLx); q1+=arb(r0[N+j])*t*S*W(lam)+PP*arb(r0[j])*((2*S+t)*W(lam)+t*S*sq*t*(1/(X2-lam)**2+(1+1/(2*lam))/(lam*(X2+lam+1))))
        E3=G1*Pmax*cp**2*(1/(1-gmax/2))*(arb(n2)+2+2*kk)/(n2+1)/(2*(n2-1)); num_+=pm(E3); eta=hull(-(pi*gmax)**2/12-gmax*(2*n2+kk)*kk/(2*X2),gmax/(2*n2+1)); q=num_/((2+pm(G1*rho_P/sq))*(1+eta)); okg=bool(q>cm and q<cp)
        m=arb(n2); f1=(1+2*m.log()-(2*arb(n2-1)).log())/(2*m)/(1-gmax/2); f2=((1+m/2).log()+arb(0.5773))/(4*m); f3=kk/(4*arb(n2-1)); far=2*Pmax*cp*(f1+f2+f3); yx=cp/X2; et=pi**2*G1*yx**2/6+yx/(2*n2+1)+yx*(2*n2+kk)*kk/(2*X2); tot=(fin+far+2*sq*et)/(1-G1*et); okP=bool(tot<rho_P)
        pos=all(x>0 for x in YY) and all(2+g*z>0 for z in ZZ)
        ph=1+8*gmax; ze=10*gmax; aA=[2*ph/cp*(tmax[i]+restPhi) for i in range(N)]+[ph*(smA[i]+restPsi/cp) for i in range(N)]; aB=[G1*(tmax[i]+restPhi)/(Pmax*sq) for i in range(N)]+[G1*(smB[i]+restPsi)/(Pmin*sq) for i in range(N)]
        al=[max(float((sum((abs(arb(float(A[i,j])))*v[j] for j in range(2*N)),arb(0))).abs_upper())/r0[i] for i in range(2*N))*1.0000001 for v in (aA,aB)]; db=Pmin*(1-ze); dc=1-G1*et
        Mx=[[arb(kap),arb(al[0]),arb(al[1])],[b1/db,2*ph*E3/cp/db,(kk*G1*cp/sq+G1*E3/(Pmax*sq))/db],[q1/dc,(Pmax*2/n2/sq+ph*far/cp)/dc,G1*far/(Pmax*sq)/dc]]; Mf=np.array([[float(x.abs_upper()) for x in row] for row in Mx]); w_,V_=np.linalg.eig(Mf); vv=[arb(float(x)) for x in np.abs(V_[:,int(np.argmax(w_.real))].real)+1e-12]; okU=all(bool(sum((Mx[i][j]*vv[j] for j in range(3)),arb(0))<vv[i]) for i in range(3))
        say('  tail y',float(q.lower()),float(q.upper()),'allowed',float(cm),float(cp),okg,' tail z',float(tot.upper()),rho_P,okP,' pos',pos,' unique',okU,w_.real.max())
        if okg and okP and pos and okU: return dict(e0=str(e0),e1=str(e1),g1=str(g1),y=[float(x) for x in yc],rad_y=[float(x) for x in rr[:N]],z=[float(x) for x in zc],rad_z=[float(x) for x in rr[N:]],tail_y=[float(q.lower()),float(q.upper())],tail_z=float(tot.upper()),contraction=float(w_.real.max()))
        rho_g=max(rho_g,1.3*max(float(q.upper())-c,c-float(q.lower()))); rho_P=max(rho_P,1.3*float(tot.upper()))
    return None
if __name__=='__main__':
    t0=time.time(); out=[]; pr.num.EXTRA=150; e=fmpq(5,4); step=fmpq(1,int(sys.argv[2]) if len(sys.argv)>2 else 25); g1=fmpq(1,int(sys.argv[1]) if len(sys.argv)>1 else 100); good=True
    while e<fmpq(7,4):
        e2=min(e+step,fmpq(7,4)); r=strip(e,e2,g1,verbose=(len(out)==0)); print('e in [%s,%s], 0 < g <= %s:'%(e,e2,g1),None if r is None else 'proved, y_1 = gam_1/g in %.4f +- %.4f, tail y n(n+1) in [%.4f, %.4f], |z| sqrt(n(n+1)) <= %.3f, contraction %.3f'%(r['y'][0],r['rad_y'][0],*r['tail_y'],r['tail_z'],r['contraction']),'%.1fs'%(time.time()-t0),flush=True); good&=r is not None; out.append(r); e=e2
    print('STRIP COMPLETE' if good else 'NOT COMPLETE'); json.dump(out,open(HERE+'/strip.json','w'))
