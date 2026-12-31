"""gram.py: norms of states made by T, exact (fractions, polynomials).
Virasoro: [L_m,L_n]=(m-n)L_(m+n)+c/12 (m^3-m) delta_(m+n,0),  L_n^+ = L_(-n).
(1) states on the vacuum |0> (L_(-1)|0>=0), level N: Gram matrix with entries in Q[c];
(2) states on a primary |h> at a fixed number c: entries in Q[h].
Prints the determinants in factors and their signs."""
import sys
from flint import fmpq,fmpq_poly,fmpq_mat,fmpz_poly,fmpz
X=fmpq_poly([0,1]); one=fmpq_poly([1]); zero=fmpq_poly([0])
def parts(n,mx,mn):
    if n==0: yield (); return
    for k in range(min(n,mx),mn-1,-1):
        for r in parts(n-k,k,mn): yield (k,)+r
class Module:
    def __init__(q,c,h,vac): q.c,q.h,q.vac=c,h,vac; q.mu={}; q.ml={}
    def up(q,a,st):          # L_(-a) on the ordered state st=(n1>=n2>=...)  ->  dict
        if a==0: raise ValueError
        key=(a,st)
        if key in q.mu: return q.mu[key]
        if not st: r={} if (q.vac and a==1) else {(a,):one}
        elif a>=st[0]: r={(a,)+st:one}
        else:                # L_-a L_-b Y = L_-b L_-a Y + (b-a) L_-(a+b) Y
            b,Y=st[0],st[1:]; r={}
            for s,v in q.up(a,Y).items():
                for t,w in q.up(b,s).items(): r[t]=r.get(t,zero)+v*w
            for t,w in q.up(a+b,Y).items(): r[t]=r.get(t,zero)+w*(b-a)
        q.mu[key]=r; return r
    def down(q,n,st):        # L_n, n>0, on st
        key=(n,st)
        if key in q.ml: return q.ml[key]
        if not st: r={}
        else:
            b,Y=st[0],st[1:]; r={}
            for s,v in q.down(n,Y).items():
                for t,w in q.up(b,s).items(): r[t]=r.get(t,zero)+v*w
            if n==b:
                f=(q.h+sum(Y))*(2*n)+q.c*fmpq(n**3-n,12); r[Y]=r.get(Y,zero)+f
            elif n>b:
                for t,w in q.down(n-b,Y).items(): r[t]=r.get(t,zero)+w*(n+b)
            else:
                for t,w in q.up(b-n,Y).items(): r[t]=r.get(t,zero)+w*(n+b)
        q.ml[key]=r; return r
    def ip(q,a,b):           # <a|b>
        cur={b:one}
        for n in a:
            nx={}
            for s,v in cur.items():
                for t,w in q.down(n,s).items(): nx[t]=nx.get(t,zero)+v*w
            cur=nx
        return cur.get((),zero)
    def gram(q,N): B=list(parts(N,N,2 if q.vac else 1)); return B,[[q.ip(a,b) for b in B] for a in B]
def det(G):
    """determinant of a matrix of polynomials: values at whole numbers and interpolation (exact); the degree is bounded by the sum over rows of the largest degree"""
    n=len(G); D=sum(max(max(p.degree(),0) for p in r) for r in G); xs=list(range(-(D//2)-1,D-D//2+1)); ys=[fmpq_mat([[p(fmpq(x)) for p in r] for r in G]).det() for x in xs]
    # Newton interpolation
    c=ys[:]
    for j in range(1,len(xs)):
        for i in range(len(xs)-1,j-1,-1): c[i]=(c[i]-c[i-1])/(xs[i]-xs[i-j])
    p=zero
    for i in range(len(xs)-1,-1,-1): p=p*(X-xs[i])+c[i]
    return p
def fac(p):
    if p==zero: return '0'
    q=p.numer(); u,f=q.factor(); return '(%s/%s) '%(u,p.denom())+' '.join('(%s)^%d'%(a,e) for a,e in f)
def neg(p,lo,hi):
    """proves p<0 on the open interval (lo,hi): sign at one point and no zero inside (exact root isolation by factors of degree 1, Sturm-free: every factor of p must be linear)"""
    u,f=p.numer().factor(); z=[]
    for a,e in f:
        if a.degree()==1: z.append(-fmpq(a[0],a[1]))
        elif a.degree()>1: return None
    ins=[r for r in z if lo<r<hi]; v=p((lo+hi)/2); return (not ins) and v<0
if __name__=='__main__':
    M=Module(X,zero,True)
    for N in (2,4,6,8,9,10,11,12):
        B,G=M.gram(N); assert all(G[i][j]==G[j][i] for i in range(len(B)) for j in range(len(B))); d=det(G); print('vacuum level',N,'states',len(B),'det =',fac(d),flush=True)
        if N==6: print('   det6<0 for 0<c<1/2:',neg(d,fmpq(0),fmpq(1,2)))
        if N==12: print('   det12<0 for 1/2<c<7/10:',neg(d,fmpq(1,2),fmpq(7,10)))
    for c in (fmpq(1,2),fmpq(7,10)):
        P=Module(fmpq_poly([c]),X,False)
        for N in (1,2,3,4,5,6):
            B,G=P.gram(N); d=det(G); print('c =',c,'level',N,'states',len(B),'det(h) =',fac(d),flush=True)
            if c==fmpq(1,2):
                if N==2: print('   level 2 <0 for 1/16<h<1/2:',neg(d,fmpq(1,16),fmpq(1,2)))
                if N==4: print('   level 4 <0 for 0<h<1/16:',neg(d,fmpq(0),fmpq(1,16)))
                if N==3: print('   level 3 <0 for 1/2<h<5/3:',neg(d,fmpq(1,2),fmpq(5,3)))
            else:
                if N==4: print('   level 4 <0 for 0<h<3/80:',neg(d,fmpq(0),fmpq(3,80)))
                if N==6: print('   level 6 <0 for 3/80<h<1/10:',neg(d,fmpq(3,80),fmpq(1,10)),' for 7/16<h<3/5:',neg(d,fmpq(7,16),fmpq(3,5)))
                if N==3: print('   level 3 <0 for 3/5<h<3/2:',neg(d,fmpq(3,5),fmpq(3,2)))
                if N==2: print('   level 2 <0 for 1/10<h<7/16:',neg(d,fmpq(1,10),fmpq(7,16)))
