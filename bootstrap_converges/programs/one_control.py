"""python3 one_control.py [one_assumption.json or two_facts.json] [how many]    tests of the strict check for the certificates with the single assumption (T), or with (T) and (F)
 1. an exact solution that anybody can write down, the generalized free field  G = 1 + |z|^(2 ds) (1 + |1-z|^(-2 ds)).
    a) as a sum of plain terms s^E P_j (coefficients from Gegenbauer polynomials): every functional must give zero.  This tests the crossing equation as it is programmed.
    b) as a sum of fields (sizes 2 ds+2 n+l, known strengths) from the tables of blocks, layers up to ES: must be the same as the plain terms up to ES.  This tests the tables.
    c) the only negative fields must be those with spin 2 and size 2 ds+2 (just above T) or 2 ds+4 (about 5.04): exactly the ones that the assumption forbids (with (F) also the one with spin 4 and size 2 ds+4 < 5.02).
 2. wrong inputs must be refused: the range moved onto the magnet, the sign turned, one coefficient doubled, the gap behind T lowered to 4"""
import sys, os, json, random; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from verify_one import *
def poch(a,k):
    r=arb(1)
    for i in range(k): r=r*(a+i)
    return r
def gff(ds,n,l):
    """strength of the field with size 2 ds+2 n+l and spin l (d=3, blocks normalised as in the tables of the magnet)"""
    H=arb(3)/2; f=lambda k: poch(arb(1),k); return 2*poch(ds-H+1,n)**2*poch(ds,l+n)**2/(f(n)*f(l)*poch(l+H,n)*poch(2*ds+n-2*H+1,n)*poch(2*ds+2*n+l-1,l)*poch(2*ds+n+l-H,n))
class Val:
    """values of one functional at one ds"""
    def __init__(s,C,al,ds):
        s.C=C; M,odd,ix=fmap(C.L,arb(ds)); s.be=[sum((M[r][i]*al[r] for r in range(len(odd)) if type(M[r][i]) is not int),arb(0)) for i in range(len(ix))]; s.V=C.C*arb_mat([[x] for x in s.be]); s.one=s.term(arb(0),0); s.ix=[(l,float(x),float(y)) for l,x,y in C.cells]
    def term(s,E,j): return sum((a*b for a,b in zip(gterm(s.C.L,s.C.G,E,arb(j*(j+1))),s.be)),arb(0))*(-E*arb(2).log()).exp()
    def h(s,l,D):
        F=float(D.mid()); c=[i for i,(lc,x,y) in enumerate(s.ix) if lc==l and x<y and x<=F<y][0]; C=s.C; x=D-arb((C.cells[c][1]+C.cells[c][2])/2); t=arb(0)
        for j in reversed(range(C.K+1)): t=t*x+s.V[C.off[c]+j,0]
        return t*(-D*arb(2).log()).exp()*(arb(norm(l)) if l else 1)
def terms(v,ds,ES,nmax=230):
    """sum of the plain terms with E<ES and with E>=ES"""
    lam=arb(ds); lo=arb(0); hi=arb(0); mn=None
    A=[arb(1)]; B=[arb(1)]; F=[arb(1)]; T=[arb(1)]
    for k in range(nmax+1): A.append(A[-1]*(lam+k)); B.append(B[-1]*(lam-arb(1)/2+k)); F.append(F[-1]*(k+1)); T.append(T[-1]*(arb(3)/2+k))
    for n in range(nmax+1):
        E=2*lam+n; low=2*fl(ds)+n<ES
        for k in range(n//2+1):
            j=n-2*k; c=(2*j+1)*A[n-k]*B[k]/(F[k]*T[n-k])+(1 if n==0 else 0); t=c*v.term(E,j)
            if low: lo+=t
            else:
                hi+=t; mn=t if mn is None or not (t>=mn) and float(t.mid())<float(mn.mid()) else mn
    return lo,hi,mn
if __name__=='__main__':
    d=json.load(open(sys.argv[1] if len(sys.argv)>1 else os.path.join(HERE,'..','one_assumption.json'))); m=int(sys.argv[2]) if len(sys.argv)>2 else 12; rnd=random.Random(5); C={}; a_=b_=0.; other=0; refN=[0]*4; cnt=0; tail=0
    for z in rnd.sample(d['cert'],min(m,len(d['cert']))):
        L=z['L']; c=checker(C,L); c.G4=fmpq(251,50) if z['only']=='T and F' else fmpq(5); al=alpha(z); ctx.prec=PR[L]; d0,h=q(z['d0']),q(z['h']); ds=d0+h*fmpq(rnd.randint(-1000,1000),1000); v=Val(c,al,ds); lo,hi,mn=terms(v,ds,ES[L]); f=lambda x: float(x.mid()); s=arb(0); pos=v.one; T2=arb(0)
        for l in range(0,ES[L]+2,2):
            n=0
            while 2*fl(ds)+2*n+l<ES[L]:
                t=gff(arb(ds),n,l)*v.h(l,2*arb(ds)+2*n+l); s+=t
                if (l==2 and 2*fl(ds)+2*n+l<5.5) or (l==4 and z['only']=='T and F' and 2*fl(ds)+2*n+l<5.02): T2+=t
                elif not t>0: other+=1
                else: pos+=t
                n+=1
        a_=max(a_,abs(f(v.one+lo+hi))/f(pos)); b_=max(b_,abs(f(s-lo))/f(pos)); tail+=not mn>0; cnt+=1
        print('  ds %.6f (%d equations)  field 1: %+.3e  forbidden fields (spin 2 at %.4f and %.4f%s): %+.6f  all other fields: %+.6f  sum of all terms %+.1e'%(fl(ds),{15:36,19:55}[L],f(v.one)/f(pos+hi),2*fl(ds)+2,2*fl(ds)+4,', spin 4 at %.4f'%(2*fl(ds)+4) if z['only']=='T and F' and 2*fl(ds)+4<5.02 else '',f(T2)/f(pos+hi),f(pos+hi-v.one)/f(pos+hi),f(v.one+lo+hi)/f(pos+hi)),flush=True)
    print('generalized free field, %d functionals at random places: largest |sum of all terms| %.1e, largest |tables - terms| %.1e (both compared with the positive part); other fields that are not positive: %d, high terms that are not positive: %d'%(cnt,a_,b_,other,tail))
    cnt=0
    for z in d['cert']:
        L=z['L']; c=checker(C,L); c.G4=fmpq(251,50) if z['only']=='T and F' else fmpq(5); al=alpha(z); ctx.prec=PR[L]; d0,h=q(z['d0']),q(z['h'])
        r=[c.check(al,fmpq(518149,10**6),h),c.check([-x for x in al],d0,h)]; a2=list(al); j=rnd.randrange(len(al)); a2[j]=a2[j]*2; r.append(c.check(a2,d0,h)); G=OneChecker.G2; OneChecker.G2=fmpq(4); r.append(c.check(al,d0,h)); OneChecker.G2=G; refN=[a+(not b) for a,b in zip(refN,r)]; cnt+=1
    print('refused: range moved onto the magnet %d of %d;  sign turned %d of %d;  one coefficient doubled %d of %d;  gap behind T lowered to 4: %d of %d'%(refN[0],cnt,refN[1],cnt,refN[2],cnt,refN[3],cnt))
