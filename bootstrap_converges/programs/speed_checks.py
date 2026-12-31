"""speed_checks.py [part ...]     checks for Section 10 of the paper (how fast the bounds come down on the line)

  lemma       the functional of Lemma 12: two identities in exact fractions, its value on the identity, its formula on blocks
  force       the first order solution T(z): crossing, and the shifts D(D-1)+1/2, in exact fractions
  law         the formula a(s) against the numbers in data/line.json and data/line_size_0.75.json
  positive    Lemma 13 (positivity): its three formulas, and the Taylor coefficients themselves in ball arithmetic (needs python-flint)
  circle      the bound for complex z, the mean over the circles that touch the middle, and the same quantity for real finite solutions

Without arguments everything runs. Needs mpmath; "law" needs numpy; "positive" needs python-flint. Nothing in the proofs rests on this program."""
import sys, os, json, math, random
from fractions import Fraction as Q
HERE=os.path.dirname(os.path.abspath(__file__)); DATA=os.path.join(HERE,'..','data')

def lemma():
    import mpmath as mp
    mp.mp.dps=30
    f=lambda z:(5*z*(1-z)-2)/(z*z*(1-z)**2)                       # both times pi^2
    h=lambda z:(1-z)*(2+z+2*z*z)/(z*z)
    # rational functions of small degree that agree at 60 rational points are equal
    pts=[Q(k,61) for k in range(1,61)]
    a=all(f(z)==-h(z)-h(1-z) and f(z)==f(1-z) for z in pts); b=all(f(1/(1-w))==-(1-w)*h(w) for w in pts)
    print('lemma: f = -h(z)-h(1-z) and f(1/(1-w)) = -(1-w)h(w) in exact fractions at 60 points:',a and b)
    # on the identity 1/z - 1/(1-z):  first integral = 1/2 [ -5/u + 1/u^2 ] from u = 1/4 to infinity, second = [ -1/z^2 + 3/z - 4z ] from 1/2 to 1
    first=-Q(1,2)*(-5/Q(1,4)+1/Q(1,4)**2); F=lambda z:-1/z**2+3/z-4*z; second=F(Q(1))-F(Q(1,2)); print('lemma: value on the identity, times pi^2:',first,'+',second,'=',first+second)
    G=lambda D,z:z**D*mp.hyp2f1(D,D,2*D,z); H=lambda D,z:G(D,z)/z-G(D,1-z)/(1-z)
    for D in (mp.mpf('2.3'),mp.mpf('2.5'),mp.mpf(3),mp.mpf('3.7'),mp.mpf('4.6')):
        line=mp.quad(lambda t:(lambda y:-(f(mp.mpc(.5,y))*H(D,mp.mpc(.5,y))).imag*mp.exp(t))(mp.exp(t)),[-30,-4,-2,0,1,2,3,4,6,9,14,22])/2        # z = 1/2 + i y, y = e^t, dz = i dy
        seg=mp.quad(lambda z:h(z)*H(D,z),[mp.mpf(1)/2,.75,.9,.97,.99,1]); form=2*mp.sin(mp.pi*D/2)**2*mp.quad(lambda w:h(w)/w*G(D,w),[0,1e-6,1e-3,.1,.5,.9,.99,1])
        print('lemma: size %s  functional %s  formula %s'%(mp.nstr(D,4),mp.nstr((line+seg)/mp.pi**2,10),mp.nstr(form/mp.pi**2,10)))

def series_block(D,N):
    """Taylor coefficients of z^-D (block) for a whole number D, exact"""
    c=[Q(1)]
    for n in range(N): c.append(c[-1]*Q((D+n)**2,(2*D+n)*(n+1)))
    return c
def force(N=40):
    import mpmath as mp
    mp.mp.dps=30
    T=lambda z:(z**2+z**2/(1-z)**2+z**2/(2*(1-z)))*mp.log(z)+(1/z-mp.mpf(1)/2+z/2-z**2)*mp.log(1-z)+1/(1-z)-z
    print('force: T(z)/z - T(1-z)/(1-z) at five places, largest value',mp.nstr(max(abs(T(z)/z-T(1-z)/(1-z)) for z in (mp.mpf('.1'),mp.mpf('.23'),mp.mpf('.4'),mp.mpc('.3','1.7'),mp.mpc('.5','40'))),3))
    # 1 + z^2/(1-z) = 1 + sum p_n G(2+2n);  factor of log z in T = sum p_n s_n G(2+2n)
    g=[Q(0)]*(N+1); a=[Q(0)]*(N+1)
    for k in range(2,N+1): g[k]=Q(1); a[k]=(1 if k==2 else 0)+Q(k-1)+Q(1,2)
    out=[]
    for D in range(2,N+1):
        p,q=g[D],a[D]; c=series_block(D,N-D)
        for j in range(N-D+1): g[D+j]-=p*c[j]; a[D+j]-=q*c[j]
        out.append((D,p,q))
    even=all(p>0 and q/p==D*(D-1)+Q(1,2) for D,p,q in out if D%2==0); odd=all(p==0 and q==0 for D,p,q in out if D%2)
    print('force: shifts D(D-1)+1/2 for D = 2, 4, ..., %d and nothing at odd D, in exact fractions:'%(N//2*2),even and odd)

def law():
    import numpy as np
    a=lambda s:4*math.pi*s*math.gamma(4*s+4)/(2**(8*s+5)*math.gamma(s+1)**3*math.gamma(s+2)); R=[]
    for n in ('line.json','line_size_0.75.json'): R+=[(r['s'],r['L'],float(r['error_times_L'])) for r in json.load(open(os.path.join(DATA,n)))]
    for s in (.25,.5,.75,1.):
        q=[(L,y) for t,L,y in R if t==s and L>=47]; L=np.array([x[0] for x in q],float); y=np.array([x[1] for x in q]); A=np.array([[math.log(l)**b/l**k for k,b in ((0,0),(1,0),(1,1),(2,0),(2,1),(2,2))] for l in L]); sc=np.abs(A).max(axis=0); c=np.linalg.lstsq(A/sc,y,rcond=None)[0]/sc
        print('law: size %.2f  error times L for L = %d ... %d, extrapolated %.5f   formula %.5f'%(s,L[0],L[-1],c[0],a(s)))

def positive(K=301,full=True):
    """Lemma 13: Taylor coefficients in v of (1-v^2)^(-1/2) xi^(-2a) z^(-n) g_D, n = smallest whole number >= 2s, 2a = n - 2s, D >= n, xi = (1-v)/(1+v)"""
    # Mehler's formula at equal arguments, exact: exp(2Xv/(1+v)) (1-v^2)^(-1/2) = sum_k H_k(sqrt X)^2/(2^k k!) v^k, both sides polynomials in X
    N=24; L=[[Q(0)]*(N+1) for _ in range(N+1)]                                    # L[k][m]: coefficient of v^k X^m of exp(2Xv/(1+v)); (2v/(1+v))^m/m!
    p=[Q(1)]+[Q(0)]*N
    for m in range(N+1):
        for k in range(N+1): L[k][m]=p[k]
        q=[Q(0)]*(N+1)
        for k in range(N): q[k+1]=2*sum((-1)**i*p[k-i] for i in range(k+1))/(m+1)
        p=q
    r=[Q(0)]*(N+1); r[0]=Q(1)
    for k in range(2,N+1,2): r[k]=r[k-2]*Q(k-1,k)
    H=[[1],[0,2]]
    for k in range(1,N): a=[0]+[2*c for c in H[k]]; b=[2*k*c for c in H[k-1]]+[0,0]; H.append([x-y for x,y in zip(a,b)])
    good=True
    for k in range(N+1):
        left=[sum(r[i]*L[k-i][m] for i in range(0,k+1,2)) for m in range(N+1)]; sq=[0]*(2*k+1)
        for i,c in enumerate(H[k]):
            for j,d in enumerate(H[k]): sq[i+j]+=c*d
        good&=left==[Q(sq[2*m],2**k*math.factorial(k)) if m<=k else Q(0) for m in range(N+1)]
    print("positive: Mehler's formula at equal arguments, orders up to %d, in exact fractions:"%N,good)
    c=lambda D,n:series_block(D,n); ok=True
    for D in range(1,30):
        a,b,d,e=c(D,30),(c(D-1,30) if D>1 else [Q(1)]+[Q(0)]*30),c(D,30),c(D+1,30); ok&=all(a[k]==b[k]+(d[k-1]/2 if k else 0)+(Q(D*D,4*(4*D*D-1))*e[k-2] if k>1 else 0) for k in range(31))
    print('positive: block/z = block(D-1) + block(D)/2 + D^2/(4(4D^2-1)) block(D+1) for D = 1 ... 29, 30 orders, in exact fractions:',ok)
    import mpmath as mp
    mp.mp.dps=20; w=0
    for D,x in ((mp.mpf('.7'),mp.mpf('.8')),(mp.mpf(2),mp.mpf('.5')),(mp.mpf('3.3'),mp.mpf('1.7')),(mp.mpf('7.25'),mp.mpf('.9'))):
        z=1/(1+x*x); a=z**D*mp.hyp2f1(D,D,2*D,z); b=2*mp.pi*mp.gamma(2*D)/mp.gamma(D)**2*mp.quad(lambda u:mp.besselj(D-.5,u)**2*mp.exp(-2*u*x),mp.linspace(0,60,61)); w=max(w,abs(a/b-1))
    print('positive: block = constant x integral of exp(-2 u xi) J(D-1/2,u)^2, largest relative difference at four places %s'%mp.nstr(w,2))
    from flint import arb, arb_series, ctx
    ctx.prec=1600; rnd=random.Random(3); res=dict(lemma=[0,0,[]],without=[0,0,[]])
    for s in ((0,'.1','.25','.5','.75',1,'1.5',2,3,4,5) if full else ('.25','.5',1)):
        t=2*float(s); n=math.ceil(t); s=arb(s); a2=n-2*s; sizes=[arb(x) for x in ('0','.01','.05','.1','.2','.35','.5','.75','.9','1','1.25','1.5','2','2.5','3','3.7','4','5','6','7.3','8','10','12.5','15','18','22','27','33','40','50','62','77','95','118','146','181','225','280','350','450')]+[arb(rnd.random()*20) for _ in range(2)]
        if not full: sizes=sizes[::5]
        ctx.cap=K+2; v=arb_series([0,1]); lz=2*(1+v).log()-(1+v*v).log(); xi=(1-v).log()-(1+v).log()           # log z without log 2, and log xi
        preA=(-n*lz-a2*xi-(1-v*v).log()/2).exp(); preB=(-2*s*lz).exp()
        for kind,lo,pre in (('lemma',arb(n),preA),('without',2*s,preB)):
            for x in sizes:
                D=lo+x
                if float(D.mid())<=0: continue
                half=arb(1)/2; F=lambda a,b,c:half.hypgeom_2f1(a,b,c); g0=half**D*F(D,D,2*D); g1=D*half**(D-1)*F(D,D,2*D)+half**D*D/2*F(D+1,D+1,2*D+1)      # block and slope at z = 1/2;  dz/dv = 1 at v = 0
                c=[g0,g1]; lam=D*(D-1); P=[1,1,0,0,-1,-1]; R=[-2,0,0,-4,-2]                             # (1-v)(1+v)^2(1+v^2) G'' - 2(1+v)(1-v+v^2+v^3) G' - 8 D(D-1)(1-v) G = 0
                for k in range(K-1):
                    t=arb(0)
                    for j in range(1,6):
                        if k-j+2>=2: t+=P[j]*(k-j+2)*(k-j+1)*c[k-j+2]
                    for j in range(5):
                        if k-j+1>=1: t+=R[j]*(k-j+1)*c[k-j+1]
                    t-=8*lam*(c[k]-(c[k-1] if k else 0)); c.append(-t/((k+2)*(k+1)))
                y=arb_series(c)*pre; q=res[kind]
                for k in range(1,K+1,1 if kind=='lemma' else 2):
                    x_=y[k]/g0; q[0]+=1
                    if x_>0: continue
                    if x_<0: q[1]+=1
                    q[2].append((float(s.mid()),round(float(D.mid()),4),k))
    for kind,text in (('lemma','with the factor of Lemma 13, all orders'),('without','without the factor (only observed), odd orders')):
        m,neg,o=res[kind]; print('positive: %s up to %d: %d numbers, %d negative, sign undecided %d'%(text,K,m,neg,len(o)-neg),sorted(set(x[:2] for x in o)),'orders',[x[2] for x in o][:6] if o else '')

def circle():
    """steps 3 to 5 of the proof of Theorem 11: the bound for complex z, the mean over the touching circles, and what real finite solutions do"""
    import cmath
    rnd=random.Random(5); w=[9.,9.]
    for _ in range(200000):
        z=complex(rnd.gauss(0,1),rnd.gauss(0,1))*10**rnd.uniform(-3,4)+.5; 
        if abs(z.imag)<1e-12*abs(z) or z in (0,1): continue
        g=cmath.sqrt(1-z); r=abs((1-g)/(1+g)); one=((1-r)/(1+r))**2; w[0]=min(w[0],one/(g.real/(1+abs(g))**2)**2); w[1]=min(w[1],one*32*abs(1-z)*(1+abs(1-z)**2)/z.imag**2)
    print('circle: 1-z* against its two lower bounds at 200000 places, smallest quotients %.4f and %.4f (must not be below 1)'%tuple(w))
    out=[]
    for y in (.125,.2,.5,1,2,3,10,100,1e3,1e4,1e6):
        n=400000; tot=0.; share=0
        for k in range(n):
            f=2*math.pi*(k+.5)/n; R=2*y*abs(math.sin(f/2))
            if R<.125: share+=1; continue
            z=complex(.5+y*math.sin(f),R*R/(2*y)); tot+=max(0.,math.log((1+abs(z))**4*4*y*y/(abs(z)*abs(1-z)*R**4)))
        out.append((y,tot/n,share/n*y))
    print('circle: mean of the logarithm of the bound over the far part of the circle, and y x share of the near part:',' '.join('y=%g: %.2f, %.3f;'%q for q in out))
    for n in ('line.json',):
        for r in json.load(open(os.path.join(DATA,n))):
            if r['s']==.5 and r['L'] in (31,47,63,79):
                import mpmath as mp
                mp.mp.dps=40; p=[mp.mpf(x) for x in r['strengths']]; D=[mp.mpf(x) for x in r['sizes']]; G=lambda D,z:z**D*mp.hyp2f1(D,D,2*D,z); c=[a/G(d,mp.mpf(1)/2) for a,d in zip(p,D)]; S=lambda z:1+sum(a*G(d,z) for a,d in zip(c,D))
                print('circle: solution with L = %d, -log|H(1/2+iy)| (1+y)/L at y = 1, 2, 4, 8, 16, 32:'%r['L'],' '.join('%.3f'%(-float(mp.log(abs(S(z)/z-S(1-z)/(1-z))))*(1+y)/r['L']) for y in (1,2,4,8,16,32) for z in (mp.mpc(.5,y),)))

if __name__=='__main__':
    todo=sys.argv[1:] or ['lemma','force','law','positive','circle']
    for t in todo: {'lemma':lemma,'force':force,'law':law,'positive':positive,'positive_small':lambda:positive(101,False),'circle':circle}[t]()
