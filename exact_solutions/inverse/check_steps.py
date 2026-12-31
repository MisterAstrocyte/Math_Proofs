"""check_steps.py: numbers behind the steps of Theorem 1: (i) nu/lambda at the places D_n; (ii) size of R; (iii) the explicit inverse of K4; (iv) injectivity in numbers: smallest singular value of K on l2_al."""
import numpy as np
from scipy.special import gammaln
from rung import rm, columns
w=0
for p in np.linspace(1,1.5,11):
    for n in range(0,60):
        D=p+1+2*n; lam=D*(D-1); b=(p-1)**2; c=p+lam-(p-.5)**2; q=np.arange(0,400)+p-.5; nu=(abs((.5-b-2*c)*q*q-3/8+b/2-c/2+b*c)/(((q-1)**2+c)*((q+1)**2+c))).max(); w=max(w,nu/lam); assert c>0
print('(i) largest nu/lambda for 1<=p<=1.5: %.4f'%w)
for p in (1.,1.2,1.45):
    N=80; n=np.arange(N); Dn=p+1+2*n; R,R1=columns(p,Dn,2*N-1); qe=p-.5+2*n; qo=p+.5+2*n; K=R1[0::2]; K4=4*qo**3/(qo**4-qe[:,None]**4); Rr=K-K4
    print('p=%.2f (ii) largest q'"'"'(q^2+q'"'"'^2)|R|: %.4f'%(p,(abs(Rr)*qo*(qo**2+qe[:,None]**2)).max()),end='   ')
    # explicit inverse: v_j = -Res_(a_j) Phi, u_k = Res_(b_k) Psi, products cut at J with a tail correction by Gamma functions
    from mpmath import mp, mpf, gamma, pi, tan, rgamma
    mp.dps=30; be,ga=mpf(p)/2+mpf(1)/4,mpf(p)/2-mpf(1)/4
    lnG=lambda x: mp.loggamma(x)
    def Phi_reg(u):         # Phi(u^4) without the factor cot: Phi = (G(be)/G(ga))^4 * G(ga+u/2)/G(be+u/2) * |..|^2 * G(1-be+u/2)/G(1-ga+u/2) * cos(pi(ga-u/2))/sin(pi(ga-u/2))
        h=mpf(u)/2; return (gamma(be)/gamma(ga))**4*mp.exp(lnG(ga+h)-lnG(be+h)+lnG(1-be+h)-lnG(1-ga+h))*mp.re(mp.exp(lnG(ga-1j*h)+lnG(ga+1j*h)-lnG(be-1j*h)-lnG(be+1j*h)))
    v=np.array([float(-(Phi_reg(q)*(-2/pi))*4*mpf(q)**3) for q in qe]); u=np.array([float((1/Phi_reg(q))*(2/pi)*4*mpf(q)**3) for q in qo])   # cot(pi(ga-u/2)) has the residue -2/pi in u, tan has +2/pi
    # test: sum_k u_k v_i/((b_k-a_j)(b_k-a_i)) = delta_ij  (many k)
    M=20000; qk=p+.5+2*np.arange(M); uk=np.concatenate([u,np.zeros(M-N)]); big=np.arange(N,M); r=u[-1]/qo[-1]**5
    ca=[float((1/Phi_reg(q))*(2/pi)*4*mpf(q)**3) for q in qk[N:400]]; uk[N:400]=ca; uk[400:]=uk[399]/qk[399]**5*qk[400:]**5
    I=np.array([[np.sum(uk/((qk**4-qe[j]**4)*(qk**4-qe[i]**4)))*v[i] for i in range(4)] for j in range(4)]); print('(iii) K4 B = 1: largest error %.1e'%abs(I-np.eye(4)).max(),end='  '); B=u[:,None]*v/(4*qo[:,None]**3*(qo[:,None]**4-qe**4)); print('B/((16/pi^2) q'"'"'^2 q/(q'"'"'^4-q^4)) far out: %.5f'%(B[70,72]/((16/np.pi**2)*qo[70]**2*qe[72]/(qo[70]**4-qe[72]**4))))
