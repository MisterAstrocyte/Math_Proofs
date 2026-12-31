"""tail.py: heavy fields as random numbers.   Model: every field except 1, sigma, epsilon, T is noise.  Sizes and mean strengths from the generalized free field with the same (s,e); strength = mean x (Gaussian)^2 (Porter-Thomas, the law of squared matrix elements in random matrix theory),
size = free size + shift, shift uniform in [-w,w]; couplings (ss) and (ee) of one field independent, so the mixed strength has mean 0.   Then  R = 1 + light fields + mean of the rest  is a Gaussian vector with covariance kappa C(s,e).
Integrating over the strengths of the light fields (flat) and over kappa (1/kappa):  ln Z(s,e) = - ln det(C)/2 - ln det(X' C^-1 X)/2 - (N-n)/2 ln chi2."""
import sys,time,json; sys.path.insert(0,'.')
from room import *
from scipy.special import poch
from scipy.linalg import qr, solve_triangular
def free(d1,d2,n,l,h):
    P=poch; return P(d1-h+1,n)*P(d2-h+1,n)*P(d1,l+n)*P(d2,l+n)/(P(1.,n)*P(1.,l)*P(l+h,n)*P(d1+d2+n-2*h+1,n)*P(d1+d2+2*n+l-1,l)*P(d1+d2+n+l-h,n))
def freei(d1,d2,n,l,h):
    """strength between the free places: geometric interpolation in n"""
    a=int(np.floor(n+1e-12)); f=max(n-a,0.); p=free(d1,d2,a,l,h); return p if f<1e-9 else p**(1-f)*free(d1,d2,a+1,l,h)**f
class Tail:
    def __init__(s,F,EM=26.,LM=24,w=.8,cut=None,gT=True):
        """cut(sector,spin) = smallest size of a noise field (free places below it are moved there; the places 2s, 2s+2 with spin 2, s+e are taken by epsilon, T, sigma)"""
        s.F=F; s.EM=EM; s.LM=LM; s.w=w; s.h=F.d/2; s.gT=gT; s.cut=cut or (lambda sec,l:(F.d if l==0 else F.G2 if (l==2 and sec=='even' and F.G2) else l+F.d-2))
    def modes(s,sg,ep):
        E=[];O=[]; h=s.h; w=s.w
        for l in range(0,s.LM+1):
            for n in range(0,int(s.EM/2)+1):
                if l%2==0:
                    for D,k in ((2*sg+2*n+l,0),(2*ep+2*n+l,1)):
                        if k==0 and n==0 and l in (0,2): continue            # these places are taken by epsilon and T
                        if D<=s.EM: E.append((l,max(D,s.cut('even',l)),k,n))
                D=sg+ep+2*n+l
                if n==0 and l==0: continue                                       # taken by sigma
                if D<=s.EM: O.append((l,max(D,s.cut('odd',l)),n))
        return E,O
    def model(s,sg,ep):
        """mean, square root of the covariance (rows A, C = A'A), light columns X, identity"""
        F=s.F; h=s.h; w=s.w; E,O=s.modes(sg,ep); sh=(-w*.7746,0.,w*.7746); wt=(5/18,8/18,5/18)       # Gauss, three points
        lo=lambda sec,l,D:max(D,l+F.d-2+1e-3 if l else .05); EE=[(l,lo('even',l,D+x)) for l,D,k,n in E for x in sh]; OO=[(l,lo('odd',l,D+x)) for l,D,n in O for x in sh]
        V,Q,one=F.vectors(sg,ep,EE+[(0,ep),(2,float(F.d))],OO+[(0,sg)]); ne=len(E); no=len(O); W=np.array(wt)
        nn=lambda D,l,a:max((D-2*a-l)/2,0.); Pss=np.array([2*freei(sg,sg,nn(D,l,sg),l,h) for l,D,k,n in E]); Pee=np.array([2*freei(ep,ep,nn(D,l,ep),l,h) for l,D,k,n in E]); Pse=np.array([freei(sg,ep,(D-sg-ep-l)/2 if D>sg+ep+l else 0.,l,h) for l,D,n in O]); k=np.array([q[2] for q in E])
        Ve=V[:-2].reshape(ne,3,3,-1); Vo=Q[:-1].reshape(no,3,-1); mu=np.zeros(F.N); A=[]
        # even: a tower of its own; the other coupling is there too, with the free mean spread over both towers (half each)
        a=np.where(k==0,Pss,0.); c=np.where(k==1,Pee,0.); mu+=np.einsum('k,x,kxn->n',a,W,Ve[:,:,0])+np.einsum('k,x,kxn->n',c,W,Ve[:,:,2])
        for x in range(3): A+= [np.sqrt(3*W[x])*Pss[:,None]*(.5**.5)*Ve[:,x,0],np.sqrt(3*W[x])*Pee[:,None]*(.5**.5)*Ve[:,x,2],np.sqrt(W[x]*Pss*Pee*.5)[:,None]*2*Ve[:,x,1],np.sqrt(3*W[x])*Pse[:,None]*Vo[:,x]]
        mu+=np.einsum('k,x,kxn->n',Pse,W,Vo); eps,T=V[-2],V[-1]; X=[eps[0]+Q[-1],2*eps[1],eps[2]]; X+=[sg*sg*T[0]+2*sg*ep*T[1]+ep*ep*T[2]] if s.gT else [T[0],2*T[1],T[2]]
        return mu,np.vstack(A),np.array(X).T,one
    def evidence(s,sg,ep,full=False,R=None):
        mu,A,X,one=s.model(sg,ep); N=len(one); r=qr(A,mode='r')[0][:N]; dg=np.abs(np.diag(r)); y=solve_triangular(r,one+mu if R is None else R,trans='T'); Z=solve_triangular(r,X,trans='T'); q,t=np.linalg.qr(Z); c=q.T@y; res=y-q@c; chi=res@res; n=X.shape[1]
        lz=-np.log(dg).sum()-np.log(np.abs(np.diag(t))).sum()-(N-n)/2*np.log(chi)
        if not full: return lz
        P=-np.linalg.solve(t,c); er=np.sqrt(chi/(N-n)*np.diag(np.linalg.inv(t.T@t))); return dict(lz=lz,chi=chi/(N-n),P=P,err=er,sv=np.linalg.svd(r,compute_uv=False),res=res,r=r,y=y)
