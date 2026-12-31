"""sample_T.py: end-to-end test with ordinary numbers of the statement T(X) inside X of prove.py: random points x of the set X (random signs at the border), the map T computed directly with a long tail (k up to 40001)."""
import os; HERE=os.path.dirname(os.path.abspath(__file__))
import numpy as np, json, sys
sys.path.insert(0,HERE); import num, prove as pr
d=json.load(open(HERE+'/proof_e1.5_g0.5.json')); N=d['N']; e,g=1.5,.5; ns=2*np.arange(N)+1; n1=d['n1']; gc=np.array(d['gam']); Pc=np.array(d['P']); rg=np.array(d['rad_gam']); rP=np.array(d['rad_P']); c=d['c']; rho_g=d['rho_g']; rho_P=d['rho_P']
Jd=pr.center(e,g,N)[3]; A=np.linalg.inv(Jd); k=np.arange(n1+2,40002,2.); X=k*(k+1); rng=np.random.default_rng(7); C4=lambda x: 4/np.pi**2*np.sin(np.pi*x/2)**2; S=lambda x: np.sin(np.pi*x)/np.pi
rows=np.r_[np.arange(81,161,2),201,301,501,1001,2001,5001,10001,20001]; It={}
def tables(nu,rows): return num.Itab(nu,int(rows.max()) if rows.max()<3000 else 2999,extra=1500)
w=[0,0,0,9,0]
for t in range(12):
    s=rng.choice([-1,1],2*N) if t%2 else rng.uniform(-1,1,2*N); gam=gc+rg*s[:N]; P=Pc+rP*s[N:]; u=rng.choice([-1.,1.],len(k)) if t%3 else np.ones(len(k))*(-1)**t; v=rng.choice([-1.,1.],len(k)) if t%3 else np.ones(len(k))*(-1)**(t//3); gt=(c+rho_g*u)/X; Pt=2+rho_P/np.sqrt(X)*v; nt=k+gt; lt=nt*(nt+1)
    F,_,_=num.residual(gam,P,e,g)
    for i,n in enumerate(ns):
        a=1/(lt-n*(n+1)); I2=1/(lt+n*(n+1)+1); F[i]+=(Pt*(2*nt+1)*C4(gt)*(a-I2)).sum(); F[N+i]-=(Pt*(2*nt+1)*S(gt)*(a+I2)).sum()
    new=np.r_[gam,P]-A@F; dev=np.abs(new-np.r_[gc,Pc])/np.r_[rg,rP]; w[0]=max(w[0],dev.max())
    nu=np.r_[e-1,ns+gam]; wt=np.r_[g,P]; I=num.Itab(nu,20001,extra=300); lam=nu*(nu+1); hB=4/np.pi**2*(2*nu+1)*np.cos(np.pi*nu/2)**2; hr=(2*nu+1)*np.sin(np.pi*nu)/np.pi
    for n in rows:
        Xn=float(n*(n+1)); j=int((n-k[0])/2); o=np.ones(len(k),bool); o[j]=False; a=1/(lam-Xn); a_=1/(lt[o]-Xn); I2=1/(lt[o]+Xn+1); In=1/(2*(Xn+lt[j]+1))
        phi=(wt*hB*(a-2*I[n])).sum()+(Pt[o]*(2*nt[o]+1)*C4(gt[o])*(a_-I2)).sum(); psi=2+(wt*hr*(a+2*I[n])).sum()-(Pt[o]*(2*nt[o]+1)*S(gt[o])*(a_+I2)).sum()
        G=gt[j]; own=(2*nt[j]+1)*C4(G)*(1/(G*(2*n+1+G))-2*In)/G; r=-(2*nt[j]+1)*S(G)*(1/(G*(2*n+1+G))+2*In); q=-phi*Xn/(Pt[j]*own); p=abs(psi/(-r)-2)*np.sqrt(Xn); w[1]=max(w[1],p); w[2]=max(w[2],q); w[3]=min(w[3],q)
print('finite rows: largest |T(x)-centre|/radius = %.3f (proved < 1, Krawczyk value 0.669)'%w[0]); print('tail rows: X_n gam_n(new) in [%.5f, %.5f]  (proved interval [%.5f, %.5f], allowed [%.5f, %.5f])'%(w[3],w[2],d['tail_gam'][0],d['tail_gam'][1],c-rho_g,c+rho_g)); print('tail rows: sqrt(X_n)|P_n(new)-2| <= %.4f (proved %.4f, allowed %.4f)'%(w[1],d['tail_P'],rho_P))
