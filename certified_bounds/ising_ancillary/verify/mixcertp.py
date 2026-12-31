"""Strict check with balls for one box: Ds = x0+hx u, De = y0+sl hx u+hy w with u,w in [-1,1]; sl = slope, 0 for an upright box.
Given exact numbers alpha[0..4] (five equations), prove for EVERY pair in the box: the functional is > 0 on 1, the 2x2 matrix is > 0 on every even field that is
allowed (spin 0 from 3, spin 2,4,.. from l+1), the number is > 0 on every odd field (spin 0 from 3, spins 1,2,3.. from l+1), and epsilon together with sigma is > 0.
Everything is a polynomial in u,w up to order ORD=3, all higher orders are one ball."""
from mixtab import *
import os
ORD=int(os.environ.get('MIXORD','5'))      # 3 is enough for fixed functionals on small boxes, 5 for functionals that vary in the box
MON=[(k-j,j) for k in range(ORD+1) for j in range(k+1)]+['r']      # powers of u,w ; 'r' = everything of higher order
NM=len(MON); IDX={m:i for i,m in enumerate(MON)}; R_=NM-1
B11=arb(0,1)
ORDR=[m[0]+m[1] for m in MON[:-1]]+[ORD+1]           # order of every entry, the ball counts as ORD+1
PAIRS=[(i,j,IDX[MON[i][0]+MON[j][0],MON[i][1]+MON[j][1]]) for i in range(NM-1) for j in range(NM-1) if ORDR[i]+ORDR[j]<=ORD]
WHOLE=(-1.0,1.0,-1.0,1.0); TAB={}
def mags(a):
    """for every order the sum of the absolute values (upper bounds) of the entries; polynomials coefficient by coefficient"""
    o=[None]*(ORD+2)
    for x,k in zip(a,ORDR):
        m=arb_poly([arb(x[n].abs_upper()) for n in range(x.length())]) if isinstance(x,arb_poly) else arb(x.abs_upper()); o[k]=m if o[k] is None else o[k]+m
    return o
def ball_series(f,x0,h):
    """Taylor coefficients of f(series) at x0 to order ORD and a ball for the next one (x=x0+h u)"""
    A=f(arb_series([arb(x0),arb(h)],ORD+1)); R=f(arb_series([arb(x0)+arb(0,arb(h).abs_upper()),arb(h)],ORD+2)); return A,R
class Par:
    """a functional that depends on the place in the box: alpha(u,w) = sum of u^i w^j a_ij ; parts = [((i,j), five lists of numbers), ...]"""
    def __init__(s,parts): s.parts=parts
    def sub(s,uc,wc,hu,hw):
        """the same functional in the coordinates of a part of the box: u = uc+hu u', w = wc+hw w'"""
        r={}
        for (i,j),a in s.parts:
            for k in range(i+1):
                for l in range(j+1):
                    f=math.comb(i,k)*math.comb(j,l)*arb(uc)**(i-k)*arb(hu)**k*arb(wc)**(j-l)*arb(hw)**l
                    if f==0: continue
                    b=[[x*f for x in v] for v in a]; r[k,l]=[[x+y for x,y in zip(p,q)] for p,q in zip(r[k,l],b)] if (k,l) in r else b
        return Par(sorted(r.items()))
def recentre(al,uc,wc,hu,hw): return al.sub(uc,wc,hu,hw) if isinstance(al,Par) else al
class MCheck:
    def __init__(s,T,prec=200):
        s.T=T; ctx.prec=prec; s.n=T.n; K=T.K
        s.Ce=arb_mat([r for l,a,b,M in T.even for r in M]); s.Co=[[arb_mat([r for l,a,b,o in T.odd for r in o[q][e]]) for e in (0,1)] for q in range(T.KD+1)]
        s.sub=1; s.deep=4; s.cmax=200000; s.ES2=30          # sigma's own layers are summed exactly below ES2
    def vecs(s,al,x0,y0,hx,hy,sl=fmpq(0)):
        """as vecs1; for a functional that depends on the place the parts are multiplied by their monomials and added, orders above ORD go into the ball"""
        if not isinstance(al,Par): return s.vecs1(al,x0,y0,hx,hy,sl)
        def shift(M,i,j):
            o=[None]*NM; add=lambda k,v: v if o[k] is None else [x+y for x,y in zip(o[k],v)]
            for q,v in enumerate(M):
                k=R_ if q==R_ else IDX.get((MON[q][0]+i,MON[q][1]+j),R_); o[k]=add(k,[x*B11 for x in v] if k==R_ else v)
            z=[arb(0)]*s.n; return [z if v is None else v for v in o]
        R=None
        for (i,j),a in al.parts:
            V=[shift(M,i,j) for M in s.vecs1(a,x0,y0,hx,hy,sl)]; R=V if R is None else [[[x+y for x,y in zip(u,v)] for u,v in zip(M,W)] for M,W in zip(R,V)]
        return R
    def vecs1(s,al,x0,y0,hx,hy,sl=fmpq(0)):
        """functional pulled back to the coefficients of S: each as Q3 of 42-vectors (columns)"""
        T=s.T; L=T.L; n=s.n; hw=sl*hx+hy; hs=((1+sl)*hx+hy)/2
        def pull(which,a,c0,h):
            def f(ser):
                O,E=vmap(L,ser); M=O if which==0 else E
                return [sum((M[r][i]*a[r] for r in range(len(M)) if type(M[r][i]) is not int),ser*0) for i in range(n)]
            A,R=ball_series(f,c0,h); return [[A[i][q] for i in range(n)] for q in range(ORD+1)]+[[R[i][ORD+1] for i in range(n)]]
        # one-variable expansions: in u (Ds), in w (De), in s=(hx u+hy w)/(hx+hy) (mean)
        e1=pull(0,al[0],x0,hx); e2=pull(0,al[1],y0,hw); m3=pull(0,al[2],(x0+y0)/2,hs); m4=pull(0,al[3],(x0+y0)/2,hs); m5=pull(1,al[4],(x0+y0)/2,hs)
        p,q=arb((1+sl)*hx/(2*hs)),arb(hy/(2*hs)); p2,q2=arb(sl*hx/hw),arb(hy/hw); z=[arb(0)]*n
        def inu(e): return ins(e,arb(1),arb(0))
        def ins(e,p=p,q=q): return [[x*(math.comb(a+b,a)*p**a*q**b) for x in e[a+b]] for a,b in MON[:-1]]+[[x*B11 for x in e[ORD+1]]]
        def inw(e): return ins(e,p2,q2)
        ad=lambda a,b,k: [[(x+k*y) for x,y in zip(u,v)] for u,v in zip(a,b)]
        M12=[[x/2 for x in u] for u in ad(ins(m4),ins(m5),-1)]; Od=ad(ins(m4),ins(m5),1)
        return inu(e1),inw(e2),M12,Od,ins(m3)
    @staticmethod
    def pmul(a,b):
        """product of two Q3 lists of scalars/polys; everything of order above ORD is bounded by products of absolute values, order by order"""
        A=mags(a); B=mags(b); T=[None]*(ORD+2); t=None
        for k in range(ORD+1,-1,-1): t=B[k] if t is None else t+B[k]; T[k]=t
        r=[None]*NM; rem=A[ORD+1]*T[0]
        for k in range(ORD+1): rem=rem+A[k]*T[ORD+1-k]
        for i,j,t in PAIRS:
            z=a[i]*b[j]; r[t]=z if r[t] is None else r[t]+z
        r[R_]=rem*B11; return r
    def low(s,c,box):
        """lower bound of the polynomial c (balls) on the box (u0,u1,w0,w1) in [-1,1]^2; second value: at the middle"""
        r=arb(c[R_].abs_upper())
        if box==WHOLE:
            var=arb(0)
            for x in c[1:-1]: var=var+x.abs_upper()
            return c[0]-var-r,c[0]-r
        t=TAB.get(box)
        if t is None:
            u0,u1,w0,w1=box; u=(u0+u1)/2; w=(w0+w1)/2; p=(u1-u0)/2; q=(w1-w0)/2; t=[]
            for (i,j) in MON[:-1]:              # coefficient of (u-uc)^i (w-wc)^j
                t.append((p**i*q**j,[(n,math.comb(k,i)*math.comb(l,j)*u**(k-i)*w**(l-j)) for n,(k,l) in enumerate(MON[:-1]) if k>=i and l>=j and u**(k-i)*w**(l-j)!=0]))
            if len(TAB)>4000: TAB.clear()
            TAB[box]=t
        var=arb(0); cen=None
        for g,L in t:
            if cen is not None and g==0: continue
            z=None
            for n,f in L: z=c[n]*f if z is None else z+c[n]*f
            if cen is None: cen=z
            elif z is not None: var=var+z.abs_upper()*g
        return cen-var-r,cen-r
    def positive(s,polys,a,b,tag,depth=0):
        """list of Q3 polynomials in x: all > 0 for x in [a,b] and all (u,w)"""
        x0=(a+b)/2; w=(b-a)/2*(1+1e-9)+1e-13; s.cnt+=1
        if s.cnt>s.cmax: s.fail=(tag,float(x0),'work'); return False
        X=arb(0,w); sh=arb_poly([arb(x0),arb(1)]); ok=True
        for P in polys:
            hull=[]
            for p in P:
                q=p(sh); hull.append(q(X))
            st=[((-1.0,1.0,-1.0,1.0),0)]
            while st:
                bx,dp=st.pop(); v,c=s.low(hull,bx)
                if v>0: continue
                if not c>0 and depth>=14: s.fail=(tag,float(x0),bx); return False
                if dp>=(s.sub if depth<s.deep or not c>0 else 10): ok=False; break        # in short intervals of x the box is cut further
                m=(bx[2]+bx[3])/2; k=(bx[0]+bx[1])/2; st+=[((bx[0],bx[1],bx[2],m),dp+1),((bx[0],bx[1],m,bx[3]),dp+1)] if dp%2==0 else [((bx[0],k,bx[2],bx[3]),dp+1),((k,bx[1],bx[2],bx[3]),dp+1)]
            if not ok: break
        if ok: return True
        if depth>=14: s.fail=(tag,float(x0),'depth'); return False
        # a point where it is clearly not positive ends the search
        for P in polys:
            pt=[p(arb(x0)) for p in P]
            for uu,ww in ((-1,-1),(1,1),(-1,1),(1,-1)):
                if s.low(pt,(uu,uu,ww,ww))[0]<0 and not s.low(pt,(uu,uu,ww,ww))[1]>0: s.fail=(tag,float(x0),(uu,ww)); return False
        return s.positive(polys,a,x0,tag,depth+1) and s.positive(polys,x0,b,tag,depth+1)
    def check(s,al,x0,y0,hx,hy,stop=True,sl=fmpq(0)):
        T=s.T; n=s.n; K=T.K; s.cnt=0; s.fail=None; s.fails=[]; t0=time.time()
        d0=x0-y0; hd=abs(1-sl)*hx+hy; assert sl>=0 and abs(d0-T.dc)+hd<=T.dh
        M11,M22,M12,Od,Al=s.vecs(al,x0,y0,hx,hy,sl); col=lambda V: arb_mat([[V[q][i] for q in range(NM)] for i in range(n)])
        # identity: S=1, vector (1,1)
        c=[M11[q][0]+M22[q][0]+2*M12[q][0] for q in range(NM)]
        if not s.low(c,(-1.,1.,-1.,1.))[0]>0: s.fail=('identity',0,0); return False
        if T.T0 is not None:                # the stress tensor with the couplings Ds : De
            dt=lambda M: [sum((M[q][i]*T.T0[i] for i in range(n)),arb(0)) for q in range(NM)]; X=[arb(x0),arb(hx)]+[arb(0)]*(NM-2); Y=[arb(y0),arb(sl*hx),arb(hy)]+[arb(0)]*(NM-3)
            c=[a+b+2*e for a,b,e in zip(s.pmul(s.pmul(X,X),dt(M11)),s.pmul(s.pmul(Y,Y),dt(M22)),s.pmul(s.pmul(X,Y),dt(M12)))]
            if not all(s.low(c,(p/8-1,(p+1)/8-1,r/8-1,(r+1)/8-1))[0]>0 for p in range(16) for r in range(16)): s.fail=('T',0,0); return False
        # even fields below ES
        A,B,C=[s.Ce*col(V) for V in (M11,M22,M12)]
        K1=K+1; poly=lambda V,o,q: arb_poly([V[o+j,q] for j in range(K1)])
        for i,(l,a,b,_) in enumerate(T.even):
            o=i*K1; pa=[poly(A,o,q) for q in range(NM)]; pb=[poly(B,o,q) for q in range(NM)]; pc=[poly(C,o,q) for q in range(NM)]
            de=[x-y for x,y in zip(s.pmul(pa,pb),s.pmul(pc,pc))]; h=float((b-a)/2)
            if not s.positive([pa,pb,de],-h,h,('even',l,float((a+b)/2))): s.fails.append(s.fail); 
            if s.fails and stop: return False
        # odd fields below ES: rows(q) t^q with t = delta - dc = (d0-dc) + (1-sl) hx u - hy w
        t=[arb(d0-T.dc),arb((1-sl)*hx),-arb(hy)]+[arb(0)]*(NM-3); co=col(Od); ca=col(Al); V=None; pw=[arb(1)]+[arb(0)]*(NM-1)
        for q in range(T.KD+1):
            R=s.Co[q][0]*co+s.Co[q][1]*ca; cols=[[R[i,j] for i in range(R.nrows())] for j in range(NM)]
            r=s.vmulp(cols,pw); V=r if V is None else [[x+y for x,y in zip(u,v)] for u,v in zip(V,r)]; pw=s.pmul(pw,t)
        for i,(l,a,b,_) in enumerate(T.odd):
            o=i*K1; p=[arb_poly(V[q][o:o+K1]) for q in range(NM)]; h=float((b-a)/2)
            if not s.positive([p],-h,h,('odd',l,float((a+b)/2))): s.fails.append(s.fail)
            if s.fails and stop: return False
        s.t1=time.time()-t0; r=s.tailcheck(M11,M22,M12,Od,Al); s.t2=time.time()-t0
        if s.fail: s.fails.append(s.fail)
        if not r or s.fails: return False
        # epsilon together with sigma
        if not s.eps(al,x0,y0,hx,hy,sl): s.fail=('eps',0,0); return False
        return True
    @staticmethod
    def vmulp(cols,pw):
        """list of NM columns times a scalar polynomial"""
        n=len(cols[0]); r=[[arb(0)]*n for _ in range(NM)]
        for i in range(NM):
            for j in range(NM):
                k=pw[j]
                if j and k==0: continue
                t=R_ if i==R_ or j==R_ else IDX.get((MON[i][0]+MON[j][0],MON[i][1]+MON[j][1]),R_)
                if t==R_: k=k*B11
                r[t]=[x+y*k for x,y in zip(r[t],cols[i])]
        return r
    def eps(s,al,x0,y0,hx,hy,sl=fmpq(0),ORD=5):
        """M(eps) + (4r*)^(Ds-De) diag(theta_sigma,0) > 0 on the whole box. Polynomials in u,w up to order ORD, everything beyond is a ball.
        A polynomial is a dictionary {(i,j):coefficient of u^i w^j, 'r':ball}"""
        T=s.T; n=s.n; L=T.L; Z=arb(0); hw=sl*hx+hy; hs=((1+sl)*hx+hy)/2; hd=abs(1-sl)*hx+hy; pq={'s':(arb((1+sl)*hx/(2*hs)),arb(hy/(2*hs))),'w':(arb(sl*hx/hw),arb(hy/hw))}
        def add(a,b,k=1):
            r=dict(a)
            for m,x in b.items(): r[m]=r[m]+x*k if m in r else x*k
            return r
        def mul(a,b):
            r={}
            for m,x in a.items():
                for k,y in b.items():
                    if m=='r' or k=='r' or m[0]+m[1]+k[0]+k[1]>ORD: r['r']=r.get('r',Z)+(x*y)*B11
                    else: e=(m[0]+k[0],m[1]+k[1]); v=x*y; r[e]=r[e]+v if e in r else v
            return r
        def dot(U,V):
            r={}
            for a,b in zip(U,V): r=add(r,mul(a,b))
            return r
        def one(c,rest,kind):               # series in u, w or the mean s=p u+q w
            r={'r':rest*B11}
            for k,x in enumerate(c):
                if kind=='u': r[k,0]=x
                else:
                    p,q=pq[kind]
                    for i in range(k+1): r[i,k-i]=x*math.comb(k,i)*p**i*q**(k-i)
            return r
        def pull(which,a,c0,h,kind):
            def f(ser):
                O,E=vmap(L,ser); M=O if which==0 else E
                return [sum((M[r][i]*a[r] for r in range(len(M)) if type(M[r][i]) is not int),ser*0) for i in range(n)]
            A=f(arb_series([arb(c0),arb(h)],ORD+1)); R=f(arb_series([arb(c0)+arb(0,arb(h).abs_upper()),arb(h)],ORD+2))
            return [one([A[i][k] for k in range(ORD+1)],R[i][ORD+1],kind) for i in range(n)]
        def times(P,e):                     # polynomial times u^i w^j
            r={}
            for k,x in P.items():
                if k=='r' or k[0]+k[1]+e[0]+e[1]>ORD: r['r']=r.get('r',Z)+x*B11
                else: r[k[0]+e[0],k[1]+e[1]]=x
            return r
        m=(x0+y0)/2; F5=None
        for e,a_ in (al.parts if isinstance(al,Par) else [((0,0),al)]):
            q=[pull(0,a_[0],x0,hx,'u'),pull(0,a_[1],y0,hw,'w'),pull(0,a_[2],m,hs,'s'),pull(0,a_[3],m,hs,'s'),pull(1,a_[4],m,hs,'s')]
            if e!=(0,0): q=[[times(P,e) for P in v] for v in q]
            F5=q if F5 is None else [[add(P,Q) for P,Q in zip(u,v)] for u,v in zip(F5,q)]
        e1,e2,m3,m4,m5=F5
        l,a,b,M=[c for c in T.eps if c[1]<=y0-hw and y0+hw<=c[2]][0]; K=T.K; sh=arb_poly([arb(y0-(a+b)/2),arb(hw)]); ge=[]
        for i in range(n):
            g=arb_poly([M[j][i] for j in range(K+1)])(sh); ge.append(one([g[k] for k in range(ORD+1)],sum((arb(g[k].abs_upper()) for k in range(ORD+1,K+1)),Z),'w'))
        if getattr(s,'sc',None) is not None: f0,f1=s.sc.get(x0,x0-y0,hx,hd,ORD)
        else: f0=sigma(T.Li,x0,x0-y0,hx,hd,ES2=s.ES2,K=ORD+1); f1=sigma(T.Li,x0,x0-y0,hx,hd,ES2=s.ES2,ball=True,K=ORD+2)
        D={(1,0):arb((1-sl)*hx),(0,1):-arb(hy)}; X={(1,0):arb(hx)}; O1={(0,0):arb(1)}
        PX=[O1]; PD=[O1]
        for k in range(ORD): PX.append(mul(PX[-1],X)); PD.append(mul(PD[-1],D))
        PP={(g,k):mul(PX[g],PD[k]) for g in range(ORD+1) for k in range(ORD+1-g)}
        def field(e):
            o=[]
            for i in range(n):
                r={}
                for (g,k),v in PP.items(): r=add(r,v,f0[g][k][e][i])
                o.append(add(r,{'r':sum((arb(f1[g][ORD+1-g][e][i].abs_upper())*arb(hx)**g*arb(hd)**(ORD+1-g) for g in range(ORD+2)),Z)*B11}))
            return o
        Lg=(4*T.Li.rs).log(); ed=dict(O1); z=arb(hd)*arb(Lg.abs_upper())
        for k in range(1,ORD+1): ed=add(ed,PD[k],Lg**k/math.factorial(k))
        ed=add(ed,{'r':arb(0,(z.exp()*z**(ORD+1)/math.factorial(ORD+1)).abs_upper())}); fa=(4*T.Li.rs)**arb(x0-y0); ed={k:v*fa for k,v in ed.items()}
        th=mul(add(dot(field(0),[add(a,b) for a,b in zip(m4,m5)]),dot(field(1),m3)),ed)
        a11=add(dot(ge,e1),th); a22=dot(ge,e2); a12={k:v/2 for k,v in dot(ge,[add(a,b,-1) for a,b in zip(m4,m5)]).items()}; dt=add(mul(a11,a22),mul(a12,a12),-1); s.epsval=[float(q[0,0]) for q in (a11,a22,a12,dt)]
        def low(P,bx):
            u,w=arb((bx[0]+bx[1])/2),arb((bx[2]+bx[3])/2); a,b=arb((bx[1]-bx[0])/2),arb((bx[3]-bx[2])/2); c={}
            for k,v in P.items():
                if k=='r': continue
                for i in range(k[0]+1):
                    for j in range(k[1]+1): c[i,j]=c.get((i,j),Z)+v*math.comb(k[0],i)*math.comb(k[1],j)*u**(k[0]-i)*w**(k[1]-j)
            cen=c.pop((0,0)); rest=arb(P['r'].abs_upper()) if 'r' in P else Z
            return cen-rest-sum((arb(v.abs_upper())*a**k[0]*b**k[1] for k,v in c.items()),Z),cen-rest
        for nm,P in (('11',a11),('22',a22),('det',dt)):
            st=[((-1.,1.,-1.,1.),0)]
            while st:
                bx,dp=st.pop(); v,c=low(P,bx); s.cnt+=1
                if v>0: continue
                if dp>9 or not c>0: s.epsfail=(nm,bx,float(c)); return False
                g=(bx[2]+bx[3])/2; k=(bx[0]+bx[1])/2; st+=[((bx[0],bx[1],bx[2],g),dp+1),((bx[0],bx[1],g,bx[3]),dp+1)] if dp%2==0 else [((bx[0],k,bx[2],bx[3]),dp+1),((k,bx[1],bx[2],bx[3]),dp+1)]
        return True
    def tailcheck(s,M11,M22,M12,Od,Al):
        """layers E>=ES: positive for all E>=ES and all spins j<=E-1 (sigma's own layers are summed up to 30, beyond that j<=E-1/2)"""
        T=s.T; n=s.n; keys=list(T.tail); A=max(a for a,_ in keys); TT=max(t for _,t in keys)
        def co(V): return {k:[sum((T.tail[k][i]*V[q][i] for i in range(n)),arb(0)) for q in range(NM)] for k in keys}
        ev=[co(V) for V in (M11,M22,M12)]; o1=co(Od); o2=co(Al)
        od=[{k:[x+sg*y for x,y in zip(o1[k],o2[k])] for k in keys} for sg in (1,-1)]
        ES=T.ES; E1=2*ES
        # (a) ES<=E<=2ES: one polynomial in E for every spin j ; rho E^2=(j+1/2)^2
        for j in range(0,E1):
            a=max(float(ES),j+0.999999)
            if a>=E1: a=E1-1e-9
            J=arb(2*j+1)**2/4; pw=[J**t for t in range(TT+1)]
            def pol(C): 
                r=[]
                for q in range(NM):
                    c=[arb(0)]*(A+1)
                    for (aa,t) in keys: c[aa-2*t]=c[aa-2*t]+C[aa,t][q]*pw[t]
                    r.append(arb_poly(c))
                return r
            m=(a+E1)/2; h=(E1-a)/2; sh=arb_poly([arb(m),arb(h)]); g=lambda P: [p(sh) for p in P]     # variable in [-1,1]
            if j%2==0:
                P=[g(pol(C)) for C in ev]; de=[x-y for x,y in zip(s.pmul(P[0],P[1]),s.pmul(P[2],P[2]))]
                if not s.positive([P[0],P[1],de],-1.0,1.0,('teven',j,(m,h))): return False
            if not s.positive([g(pol(od[j%2]))],-1.0,1.0,('todd',j,(m,h))): return False
            if j>=s.ES2-1:     # sigma's own layers are summed up to E=ES2 only; beyond that they reach j=E-1/2
                lo=max(float(s.ES2),j+0.499999); m2=(lo+E1)/2; h2=(E1-lo)/2; sh2=arb_poly([arb(m2),arb(h2)])
                if h2>0 and not s.positive([[p(sh2) for p in pol(od[j%2])]],-1.0,1.0,('todd',j,(m2,h2))): return False
        # (b) E>=2ES, 0<=rho<=1: with e=2ES/E in (0,1], P/E^A is a polynomial in e and rho
        def two(C): return [[[C.get((a,t),[arb(0)]*NM)[q]*arb(E1)**(a-A) for t in range(TT+1)] for a in range(A,-1,-1)] for q in range(NM)]    # [q][power of e][power of rho]
        def bivar(C2,e0,he,r0,hr):
            """recentred: list over q of hull ball and centre"""
            o=[]
            for q in range(NM):
                rows=[arb_poly(r)(arb_poly([arb(r0),arb(hr)])) for r in C2[q]]; W=max(len(r) for r in rows) if rows else 1
                tot=arb(0); cen=arb(0); cols=[arb_poly([r[t] for r in rows])(arb_poly([arb(e0),arb(he)])) for t in range(TT+1)]
                cen=cols[0][0]; rad=arb(0)
                for t in range(TT+1):
                    for k in range(A+1):
                        if t or k: rad+=arb(cols[t][k].abs_upper())
                o.append(cen+arb(0,rad.abs_upper()))
            return o
        E2=[two(C) for C in ev]; O2=[two(C) for C in od]
        def rec(kind,e0,e1,r0,r1,dp):
            s.cnt+=1
            if s.cnt>s.cmax: s.fail=('tail',kind,'work'); return False
            m,h,p,k=(e0+e1)/2,(e1-e0)/2*(1+1e-9)+1e-13,(r0+r1)/2,(r1-r0)/2*(1+1e-9)+1e-13
            if kind=='e':
                a,b,c=[bivar(X,m,h,p,k) for X in E2]; ps=[a,b,[x-y for x,y in zip(s.pmul(a,b),s.pmul(c,c))]]
            else: ps=[bivar(O2[kind],m,h,p,k)]
            if all(s.low(q,(-1.,1.,-1.,1.))[0]>0 for q in ps): return True
            if dp>16: s.fail=('tail',kind,(m,p)); return False
            if (e1-e0)>(r1-r0): return rec(kind,e0,m,r0,r1,dp+1) and rec(kind,m,e1,r0,r1,dp+1)
            return rec(kind,e0,e1,r0,p,dp+1) and rec(kind,e0,e1,p,r1,dp+1)
        for kind in ('e',0,1):
            for i in range(4):
                for q in range(4):
                    if not rec(kind,i/4,(i+1)/4,q/4,(q+1)/4,0): return False
        return True
