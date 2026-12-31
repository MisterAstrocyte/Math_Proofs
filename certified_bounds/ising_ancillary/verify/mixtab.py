"""Tables of the low layers (E=D+n<ES) in cells of D, for a slab of delta = Ds-De; and per-box data."""
from mix import *
def cells(lo,p,ES,ratio=0.14):
    """intervals [a,b] from lo to ES; half width = ratio * distance of the centre from the pole p"""
    o=[]; a=fmpq(lo)
    while a<ES:
        d=float(a)-float(p); h=ratio*d/(1-ratio); q=max(1,int(h*64)); b=min(a+fmpq(2*q,64),fmpq(ES)); 
        if float(ES-b)<h: b=fmpq(ES)
        o.append((a,b)); a=b
    return o
def nmx(lo,ES):
    n=0
    while lo+n+1<ES: n+=1
    return n
class Tables:
    def __init__(s,L,ES,K,dc,dh,KD,prec,gap2=None):
        """dc,dh: centre and half width of the delta slab (fmpq)"""
        ctx.prec=prec; s.L,s.ES,s.K,s.dc,s.dh,s.KD=L,ES,K,dc,dh,KD; s.Li=Li=Lin(L); s.n=len(Li.ix); t0=time.time()
        L0=Layers(ES,None,1); s.even=[]      # (l, lo, hi, matrix (K+1) x n): last row = ball for the rest
        def both(Ly,l,a,b,fac):
            c=(a+b)/2; w=(b-a)/2; m=max(nmx(a,ES),1 if fac else 0); A=cellD(Ly,Li,l,arb(c),K,m,fac); B=cellD(Ly,Li,l,arb(c)+arb(0,arb(w).abs_upper()),K+1,m,fac); o=[]
            for q in range(Ly.KD):
                r=[]
                for e in (0,1):
                    if A[q][e] is None: r.append(None); continue
                    r.append([[A[q][e][i,j] for j in range(s.n)] for i in range(K)]+[[B[q][e][K,j] for j in range(s.n)]])
                o.append(r)
            return o
        for l in range(0,ES,2):
            lo,p=(3,0.5) if l==0 else (l+1,l)
            if l==2 and gap2 is not None: lo=gap2          # next field with spin 2; T itself is treated alone
            for a,b in cells(lo,p,ES): s.even.append((l,a,b,both(L0,l,a,b,False)[0][0]))
        s.gap2=gap2; s.T0=None
        if gap2 is not None: c=cellD(L0,Li,2,arb(3),1,nmx(3,ES),False)[0][0]; s.T0=[c[0,i] for i in range(s.n)]
        s.eps=[(0,a,b,both(L0,0,a,b,False)[0][0]) for a,b in [(fmpq(i,40),fmpq(i+2,40)) for i in range(40,68)]]
        s.t_even=time.time()-t0
        LC=Layers(ES,arb(dc),KD); LB=Layers(ES,arb(dc)+arb(0,arb(dh).abs_upper()),KD+1); s.odd=[]   # (l,lo,hi,[order q][parity])
        for l in range(0,ES):
            lo,p=(3,0.5) if l==0 else (l+1,l); fac=l>0
            for a,b in cells(lo,p,ES):
                C=both(LC,l,a,b,fac); R=both(LB,l,a,b,fac)[KD]; sg=(-1)**l; z=[[arb(0)]*s.n for _ in range(K+1)]
                o=[]
                for X in C+[R]:
                    e=X[0]; d=X[1] if X[1] is not None else z
                    o.append(([[x+y for x,y in zip(u,v)] for u,v in zip(e,d)],[[(x-y)*sg for x,y in zip(u,v)] for u,v in zip(e,d)]))    # S and (-1)^j S
                s.odd.append((l,a,b,o))
        s.t=time.time()-t0
        # layers above ES as polynomials in E and rho (J = rho E^2 - 1/4)
        s.tail={}
        for i in range(s.n):
            for (a,b),x in Li.g[i].items():
                c=fmpq(1)
                for t in range(b+1):
                    k=(a+2*t,t); s.tail.setdefault(k,[arb(0)]*s.n); s.tail[k][i]=s.tail[k][i]+x*arb(c*fmpq(-1,4)**(b-t)); c=c*(b-t)/(t+1)
def sigma(Li,x0,d0,hx,hd,ES2=30,ball=False,K=4):
    """the field sigma itself in sigma x epsilon: S-coefficients f[p][q] (vectors) of x^p d^q, dimension x0+x, delta d0+d; and with (-1)^j. All layers E<ES2 exactly"""
    X=arb(x0)+(arb(0,arb(hx).abs_upper()) if ball else 0); D=arb(d0)+(arb(0,arb(hd).abs_upper()) if ball else 0)
    Ly=Layers(ES2,D,K); c=cellD(Ly,Li,0,X,K,nmx(fmpq(1,2),ES2)); n=len(Li.ix)
    return [[([c[q][0][p,i]+c[q][1][p,i] for i in range(n)],[c[q][0][p,i]-c[q][1][p,i] for i in range(n)]) for q in range(K)] for p in range(K)]
if __name__=='__main__':
    t0=time.time(); T=Tables(11,24,14,fmpq(-86,100),fmpq(1,100),4,200); print('cells even',len(T.even),'odd',len(T.odd),'time',T.t_even,T.t)
    # size of the balls against the values
    import collections
    for name,S in (('even',[(l,a,b,M) for l,a,b,M in T.even]),('odd',[(l,a,b,o[0][0]) for l,a,b,o in T.odd])):
        w=0
        for l,a,b,M in S:
            h=float(b-a)/2; v=max(abs(float(x.mid()))/1 for x in M[0]); r=max(float(x.abs_upper())*h**14/ (abs(float(y.mid()))+1e-9*v) for x,y in zip(M[14],M[0])); w=max(w,r)
        print(name,'largest relative rest in D',w)
    w=max(max(float(x.abs_upper())*0.01**4/(abs(float(y.mid()))+1e-9) for x,y in zip(o[4][0][0],o[0][0][0])) for l,a,b,o in T.odd); print('rest in delta',w)
    s=sigma(T.Li,fmpq(518,1000),fmpq(-86,100),0,0); print('sigma',[float(x) for x in s[0][0][0][:4]],[float(x) for x in s[1][0][0][:4]],time.time()-t0)
