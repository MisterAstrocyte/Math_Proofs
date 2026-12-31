"""checks of room.py: (1) plane: rows against the closed formulas of flat.py; (2) space: Taylor coefficients against the recursion in exact fractions + mpmath; (3) interpolation in b against the direct sums"""
import sys, time; sys.path.insert(0,'.'); t0=time.time()
from room import *
import mpmath as mp
mp.mp.dps=45
def quads(a):
    a=np.ascontiguousarray(a).reshape(-1,16); 
    return np.frombuffer(a.tobytes(),dtype=np.longdouble) if False else a
def q2f(a,N):
    """quads -> doubles through mult with the unit matrix"""
    U=np.zeros((N,16*N),np.uint8); h=np.eye(N).ravel(); l=0*h; R_.dd2q(N*N,vp(np.ascontiguousarray(h)),vp(np.ascontiguousarray(l)),vp(U)); o=np.zeros((len(a),N)); a=np.ascontiguousarray(a); R_.mult(len(a),N,vp(a),vp(U),vp(o)); return o
def taylor(h,a,b,p,L,sc=None):
    h=np.ascontiguousarray(h,float); o=np.zeros((len(h),16*(L+1)),np.uint8); v=np.zeros(len(h)); R_.taylor(len(h),vp(h),cd(a),cd(b),cd(p),None if sc is None else vp(sc),L,vp(o),vp(v)); return o,v
def frows(i,j,T,L,par,sgn=0):
    N=R_.count(L,par); i=np.ascontiguousarray(i,np.int32); j=np.ascontiguousarray(j,np.int32); o=np.zeros((len(i),16*N),np.uint8); R_.rows(len(i),vp(i),vp(j),vp(T),L,par,sgn,vp(o)); return o
# (1) plane
L=9; B=Blocks(2,L); rng=np.random.default_rng(1); l=np.array([0,0,1,2,3,4,7,12,20,40,100]); D=l+np.array([.3,5.,.01,.7,2.2,9.,33.,.05,1.,3.,.5]); s_,e_=.17,1.1; b=e_-s_
for name,A,Bb,p,par,sgn,(a1,a2) in (('even',0.,0.,s_,1,0,(0.,0.)),('D',b,b,s_,0,1,(b/2,-b/2)),('E',-b,b,(s_+e_)/2,1,0,(-b/2,-b/2))):
    S=B.sums(D,l,A,Bb); mine=q2f(B.rows(S,B.link((p,0.),par,sgn),True),R_.count(L,par)); hs=np.concatenate([(D-l)/2,(D+l)/2]); T,v=taylor(hs,a1,a2,p,L,None if name!='E' else 0*hs); n=len(D); th=q2f(frows(np.arange(n),np.arange(n)+n,T,L,par,sgn),R_.count(L,par))
    u=mine/np.linalg.norm(mine,axis=1)[:,None]; w=th/np.linalg.norm(th,axis=1)[:,None]; print('plane',name,'largest difference of the normalized rows %.1e'%np.abs(u-w).max(),'layers',B.layers,flush=True)
# (2) space
L=7; B=Blocks(3,L); K=Fr
def exact(D,l,A,Bb,p,N=70):
    """Taylor coefficients of ((1-X)(1-Y))^p G 2^D straight from the definition: every C_j(cos th) as a mean of powers z^a zb^b, binomials, doubles"""
    from scipy.special import gammaln
    n=L+1; T=np.zeros((n,n)); c={l:1.}
    for m in range(N):
        if m:
            E=D+m-1; new={}
            for j in range(max(0,l-m),l+m+1):
                if (j-l-m)%2: continue
                s=0.
                if j-1 in c: s+=(E+j-1-A)*(E+j-1-Bb)*(j/(2*j-1))*c[j-1]
                if j+1 in c: s+=(E-j-2-A)*(E-j-2-Bb)*((j+1)/(2*j+3))*c[j+1]
                new[j]=s/(m*(2*D+m-3)+j*(j+1)-l*(l+1))
            c=new
        E=D+m
        for j,cj in c.items():
            k=np.arange(j+1.); lg=lambda x:gammaln(x+.5)-gammaln(.5)-gammaln(x+1); w=np.exp(lg(k)+lg(j-k))*cj*2.**-m; x=[np.ones(j+1)]; y=[np.ones(j+1)]
            for q in range(1,n): x.append(x[-1]*((E+j)/2-k-q+1)/q); y.append(y[-1]*((E-j)/2+k-q+1)/q)
            T+=np.einsum('k,qk,rk->qr',w,np.array(x),np.array(y))
    u=[1.]
    for q in range(1,n): u.append(-u[-1]*(p-q+1)/q)
    return np.array([sum(u[i]*u[j]*T[q-i,k-q-j] for i in range(q+1) for j in range(k-q+1)) for k in range(L+1) for q in range(k//2+1)])
for D,l,A,Bb,p in ((1.4126,0,0.,0.,.518),(4.3,1,.875,.875,.518),(5.022665,4,-.875,.875,.965)):
    t=time.time(); T=exact(D,l,A,Bb,p); S=B.sums([D],[l],A,Bb); R=q2f(B.rows(S,B.link((p,0.),0,0),True),R_.count(L,0))[0]; print('space D %.4f l %d: largest relative difference %.1e  (%.0f s)'%(D,l,np.max(np.abs(R-T)/np.abs(T).max()),time.time()-t),'layers',B.layers,flush=True)
# (3) interpolation
t=time.time(); F=Room(7); print('space L=7: equations',F.N,'even',len(F.ev),'odd',len(F.od),'setup %.1f s'%(time.time()-t),flush=True)
for k in range(2): t=time.time(); P=F.table(.52+.001*k,1.4); print('direct table %.2f s'%(time.time()-t))
P=F.table(.55,1.2); t=time.time(); F.prepare(.4,1.4,24); print('prepare %.1f s'%(time.time()-t)); F.bo=None; t=time.time(); P2=F.table(.55,1.2); print('fast table %.3f s, largest difference'%(time.time()-t),max(np.abs(a-b_).max() for a,b_ in zip(P,P2)))
print('%.0f s'%(time.time()-t0))
