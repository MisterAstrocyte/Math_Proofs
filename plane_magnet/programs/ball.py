"""ball.py: strict checker (python-flint, ball arithmetic) for functionals on <ssss> in the plane.
A functional is a list of rational numbers a_mn (m<n, m+n odd, m+n<=L) that act on the Taylor coefficients in x, xb (z=(1+x)/2, zb=(1+xb)/2) of
   (1-x)^s (1-xb)^s G(z,zb)      [odd part = crossing equation].
A field (h,hb) contributes a positive multiple of  B(h,hb;s) = sum a_mn [phi_m(h) phi_n(hb) + phi_n(h) phi_m(hb)],  phi_m = sum_j b_j(s) c_(m-j)(h),
   c_m(h) = Taylor coefficients of k_h((1+x)/2)/k_h(1/2),  b_j = coefficients of (1-x)^s.
So B = sum_{p<=q} A_pq(s) W_pq(h,hb),  W_pq = c_p(h)c_q(hb)+c_q(h)c_p(hb).
Facts used:  k_h(z) = (4r)^h S_h(r^2), r = z/(1+sqrt(1-z))^2, S_h(x)=2F1(1/2,h;h+1/2;x) = sum t_j(h);  z^2(1-z)k''-z^2 k' = h(h-1)k ;
 for Re h >= -1/4 every factor |(h+i)/(h+i+1/2)| <= 1, so |t_j| <= r^(2j): tail of the series and (Cauchy, radius 1/4) all its derivatives are bounded."""
import json
from flint import arb,arb_series,arb_mat,arb_poly,fmpq,ctx,fmpz
ctx.prec=160
SQ2=arb(2).sqrt(); X=(3-2*SQ2)**2; JT=34
def pairs(L): return [(p,q) for t in range(L+1) for p in range(t//2+1) for q in [t-p]]          # p<=q, p+q<=L
def index(L): return [(m,S-m) for S in range(1,L+1,2) for m in range((S+1)//2)]
def ball(lo,hi):
    lo,hi=arb(lo),arb(hi); return (lo+hi)/2+arb(0,((hi-lo)/2).abs_upper())
def ser(c,n): return arb_series(c,n)
def c_series(h0,L,n):
    """c_0..c_L as power series (length n) in d, h=h0+d; h0 an arb >= 0 (may be a ball inside [0,oo))"""
    h=ser([h0,arb(1)],n); one=ser([arb(1)],n); t=one; S=one; D=ser([arb(0)],n)
    for j in range(JT):
        t=t*(h+j)/(h+j+fmpq(1,2))*(arb(fmpq(2*j+1,2*(j+1)))*X); S=S+t; D=D+t*(j+1)
    e=(X**(JT+1)*2*(JT+3)).abs_upper()                      # sum_{j>JT} j x^j  <= 2 (JT+1) x^(JT+1)
    err=ser([arb(0,(arb(4)**i*arb(e)).abs_upper()) for i in range(n)],n); S=S+err; D=D+err
    c=[one,(h+D*2/S)*SQ2]; C=h*(h-1)*2
    for k in range(0,L-1):
        T=C*c[k]+c[k+1]*((k+1)-(k+1)*k)+c[k]*(2*k+k*(k-1))
        if k>=1: T=T+c[k-1]*((k-1)+(k-1)*(k-2))
        c.append(T/((k+2)*(k+1)))
    return c[:L+1]
def co(s,i):
    try: return s[i]
    except Exception: return arb(0)
class Table:
    """cells of size 1/4 in hb for every even spin l with h=hb+l<=H"""
    def __init__(q,L,H,K=6):
        q.L,q.H,q.K=L,H,K; q.pq=pairs(L); half=fmpq(1,8); q.cells=[]; R=[]; cache={}
        def get(num,isball):       # center = num/8
            key=(num,isball)
            if key not in cache:
                c0=arb(fmpq(num,8)); cache[key]=c_series(c0+arb(0,arb(half).abs_upper()) if isball else c0,L,K+2 if isball else K+1)
            return cache[key]
        for l in range(0,H+1,2):
            for i in range(0,4*(H-l)):
                num=2*i+1; q.cells.append((l,fmpq(i,4),fmpq(i+1,4)))
                a,b=get(num+8*l,False),get(num,False); A,B=get(num+8*l,True),get(num,True)
                cols=[]
                for (p,r) in q.pq:
                    w=a[p]*b[r]+a[r]*b[p]; W=A[p]*B[r]+A[r]*B[p]; cols.append([co(w,j) for j in range(K+1)]+[co(W,K+1)])
                R+= [[cols[z][j] for z in range(len(q.pq))] for j in range(K+2)]
        q.M=arb_mat(R)
        q.first={}
        for n,(l,lo,hi) in enumerate(q.cells): q.first.setdefault(l,n)
def bpoly(L):
    """b_j(s) as lists of fmpq (powers of s)"""
    b=[[fmpq(1)]]
    for j in range(1,L+1):
        o=b[-1]; n=[fmpq(0)]*(len(o)+1)
        for i,v in enumerate(o): n[i]+=v*fmpq(j-1,j); n[i+1]-=v*fmpq(1,j)
        b.append(n)
    return b
def pmul(a,b):
    o=[fmpq(0)]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        if u!=0:
            for j,v in enumerate(b): o[i+j]+=u*v
    return o
def padd(a,b):
    n=max(len(a),len(b)); return [(a[i] if i<len(a) else fmpq(0))+(b[i] if i<len(b) else fmpq(0)) for i in range(n)]
_bb={}
def Apoly(L,a):
    """A_pq(s) as exact polynomials in s"""
    if L not in _bb: b=bpoly(L); _bb[L]=[[pmul(b[i],b[j]) for j in range(L+1)] for i in range(L+1)]
    bb=_bb[L]; A={pq:[fmpq(0)] for pq in pairs(L)}
    for (m,n),v in zip(index(L),a):
        for j in range(m+1):
            for k in range(n+1):
                p,r=m-j,n-k; key=(min(p,r),max(p,r)); A[key]=padd(A[key],[v*x for x in bb[j][k]])
    return A
def shiftq(p,x0):
    p=list(p); n=len(p)
    for i in range(n-1):
        for j in range(n-2,i-1,-1): p[j]=p[j]+x0*p[j+1]
    return p
def evalb(p,x):
    r=arb(0)
    for c in reversed(p): r=r*x+c
    return r
class Checker:
    def __init__(q,T): q.T=T; q.L=T.L; q.pq=T.pq; q.tailpoly(); q.K2=q.kmid2(); q.c2=[co(s,0) for s in c_series(arb(2),q.L,1)]
    def kmid2(q):
        S=arb(1); t=arb(1)
        for j in range(JT): t=t*fmpq(2+j)/(fmpq(5,2)+j)*fmpq(2*j+1,2*(j+1))*X; S=S+t
        return (4*(3-2*SQ2))**2*(S+arb(0,(X**(JT+1)*2).abs_upper()))
    def tailpoly(q):
        """c_m(h) as polynomial in h with coefficients al+ep*be, ep = 2 x S'/S"""
        L=q.L; al=[[arb(1)],[arb(0),SQ2]]; be=[[arb(0)],[SQ2]]
        def add(*x):
            n=max(len(v) for v in x); return [sum((v[i] for v in x if i<len(v)),arb(0)) for i in range(n)]
        mul=lambda v,f:[u*f for u in v]
        def C(v): # 2h(h-1) v
            o=[arb(0)]*(len(v)+2)
            for i,u in enumerate(v): o[i+2]+=2*u; o[i+1]-=2*u
            return o
        for z in (al,be):
            for k in range(0,L-1):
                T=add(C(z[k]),mul(z[k+1],(k+1)-(k+1)*k),mul(z[k],2*k+k*(k-1)))
                if k>=1: T=add(T,mul(z[k-1],(k-1)+(k-1)*(k-2)))
                z.append(mul(T,arb(1)/((k+2)*(k+1))))
        q.al=[[v[i] if i<len(v) else arb(0) for i in range(L+1)] for v in al]; q.be=[[v[i] if i<len(v) else arb(0) for i in range(L+1)] for v in be]
        Si=1/(1-X).sqrt(); Di=X/2/(1-X)/(1-X).sqrt()
        def epsball(H):          # 2 x S'/S for all h>=H: every term of S and x S' grows with h
            H=arb(H); S=arb(1); D=arb(0); t=arb(1)
            for j in range(JT): t=t*(H+j)/(H+j+fmpq(1,2))*fmpq(2*j+1,2*(j+1))*X; S+=t; D+=(j+1)*t
            return ball((2*D/Si).lower(),(2*Di/S).upper())
        q.HB=4; q.eph=epsball(q.T.H); q.epb=epsball(q.HB)
        q.ch=[[q.al[m][i]+q.eph*q.be[m][i] for i in range(L+1)] for m in range(L+1)]; cb=[[q.al[m][i]+q.epb*q.be[m][i] for i in range(L+1)] for m in range(L+1)]
        q.tw=[]                  # for every pq: coefficients of w^j u^k in u^L W_pq, u=1/h, w=hb/h, for h>=H, hb>=HB
        for (p,r) in q.pq:
            o={}
            for (x,y) in ((p,r),(r,p)):
                for i in range(x+1):
                    for j in range(y+1):
                        k=L-i-j; o[(j,k)]=o.get((j,k),arb(0))+q.ch[x][i]*cb[y][j]
            q.tw.append(o)
        q.small={}
    def smallhb(q,y0,y1):        # c_n(hb) in the middle and its derivative on the whole piece
        if (y0,y1) not in q.small:
            m=arb((y0+y1)/2); q.small[(y0,y1)]=([co(v,0) for v in c_series(m,q.L,1)],[co(v,0) for v in c_series(ball(y0,y1),q.L,1)],[co(v,1) for v in c_series(ball(y0,y1),q.L,2)])
        return q.small[(y0,y1)]
    def check(q,a,s0,s1,e0,e1,c0,G0=fmpq(2),G2=fmpq(3),verbose=False,cmax=60000):
        """True only if proved: for s in (s0,s1], a scalar in [e0,e1], other scalars >= G0, spin 2: T and then >= G2, spin >= 4 anything: no solution with central charge >= c0"""
        assert e0<e1 and s0<s1; L=q.L; T=q.T; K=T.K; A=Apoly(L,a); sm=(s0+s1)/2; hs=(s1-s0)/2; q.cnt=0; q.fail=None; q.minrel=None
        # unit field and T
        A00=A[(0,0)]; assert A00[0]==0; A0s=A00[1:]; n=32
        for i in range(n):
            s=ball(s0+(s1-s0)*fmpq(i,n),s0+(s1-s0)*fmpq(i+1,n)); one=evalb(A0s,s); t=2*evalb(A00,s)+sum((evalb(A[(0,r)],s)*q.c2[r] for r in range(1,L+1)),arb(0))
            if not (one>0 and one+s/(2*c0)*q.K2*t>0): q.fail=('unit',float(s.mid())); return False
        # Taylor in s around sm
        Y=3; rowsA=[]
        for pq in q.pq:
            p=shiftq(A[pq],sm); r=sum((abs(v)*hs**(k-Y) for k,v in enumerate(p) if k>=Y),fmpq(0)); rowsA.append([arb(p[k]) if k<len(p) else arb(0) for k in range(Y)]+[arb(0,arb(r).abs_upper())])
        B=T.M*arb_mat(rowsA); hh=arb(hs); hp=[arb(1),hh,hh**2,hh**3]
        def low(P,x0,w):       # lower bound for |d-x0|<=w
            t=None; xb=x0+arb(0,arb(w).abs_upper()) if w else x0
            for k in range(Y+1):
                v=arb(0)
                for j in range(K+1,-1,-1): v=v*xb+P[j][k]
                if k==0: t=v
                else: t=t-arb(v.abs_upper())*hp[k]
            return t
        def pos(P,lo,hi,dep=0):
            q.cnt+=1; x0=(lo+hi)/2; w=(hi-lo)/2
            if low(P,arb(x0),w)>0: return True
            if dep>9 or q.cnt>cmax or not low(P,arb(x0),0)>0: return False
            return pos(P,lo,x0,dep+1) and pos(P,x0,hi,dep+1)
        el=e0/2
        if e0==0:                # epsilon as light as you like: near h=0 the unit field is close.  h in (0,h1], s in (s0,s1]
            h1=min(e1/2,fmpq(1,8)); el=h1; nh=16; ns_=8
            def B0(Av,h,k):      # k=0: value, k=1: derivative in h of sum A_pq 2 c_p(h) c_q(h)
                c=c_series(h,L,2); z=arb(0)
                for (p,r),v in zip(q.pq,Av):
                    if k: z+=2*v*(co(c[p],0)*co(c[r],1)+co(c[p],1)*co(c[r],0))
                    else: z+=2*v*co(c[p],0)*co(c[r],0)
                return z
            As0=[arb(p[0]) for p in (A[pq] for pq in q.pq)]
            for i in range(nh):
                hb_=ball(h1*fmpq(i,nh),h1*fmpq(i+1,nh)); q.cnt+=1
                if s0==0:        # value = [value at s=0, which is 0 at h=0 and grows] + int_0^s (derivative in s)
                    if not B0(As0,hb_,1)>0: q.fail=('field',0,float(h1*(2*i+1)/nh)); return False
                    for j in range(ns_):
                        sb_=ball(s1*fmpq(j,ns_),s1*fmpq(j+1,ns_)); Ads=[evalb([v*k for k,v in enumerate(A[pq])][1:] or [fmpq(0)],sb_) for pq in q.pq]
                        if not B0(Ads,hb_,0)>0: q.fail=('field',0,float(h1*(2*i+1)/nh)); return False
                else:
                    for j in range(ns_):
                        sb_=ball(s0+(s1-s0)*fmpq(j,ns_),s0+(s1-s0)*fmpq(j+1,ns_)); As=[evalb(A[pq],sb_) for pq in q.pq]
                        if not B0(As,hb_,0)>0: q.fail=('field',0,float(h1*(2*i+1)/nh)); return False
        for n_,(l,lo,hi) in enumerate(T.cells):
            if l==0: iv=[(max(lo,el),min(hi,e1/2)),(max(lo,G0/2),hi)]
            elif l==2: iv=[(max(lo,(G2-2)/2),hi)]
            else: iv=[(lo,hi)]
            iv=[(x,y) for x,y in iv if y>x]        # a single end point lies in the neighbouring cell, too (e0<e1)
            if not iv: continue
            mid=(lo+hi)/2; P=[[B[n_*(K+2)+j,k] for k in range(Y+1)] for j in range(K+2)]
            for x,y in iv:
                if not pos(P,x-mid,y-mid): q.fail=('field',l,float(2*mid+l)); return False
        # tail: h>=H and any 0<=hb<=h (no use of whole spins), by the mean value theorem in u=1/h, hb (or w=hb/h) and s
        def coef(sv,der=False):
            o=[]
            for pq in q.pq:
                p=shiftq(A[pq],sm); d=sv-arb(sm)
                if der: p=[v*k for k,v in enumerate(p)][1:] or [fmpq(0)]
                o.append(evalb(p,d))
            return o
        U=fmpq(1,T.H)
        def tail(sa,sb,dep_s):
            m0=(sa+sb)/2; rs=arb((sb-sa)/2); A0,Ab,Ad=coef(arb(m0)),coef(ball(sa,sb)),coef(ball(sa,sb),True)
            def split(why):
                if dep_s>0 and q.cnt<=cmax: return tail(sa,m0,dep_s-1) and tail(m0,sb,dep_s-1)
                q.fail=why; return False
            # (a) hb<=HB
            def poly(Av,c):      # coefficients in u of u^L sum_pq A_pq [c_p(h) c_q + c_q(h) c_p]
                Q=[arb(0)]*(L+1)
                for (p,r),v in zip(q.pq,Av): Q[p]+=v*c[r]; Q[r]+=v*c[p]
                return [sum((q.ch[m][L-k]*Q[m] for m in range(L-k,L+1)),arb(0)) for k in range(L+1)]
            st=[(fmpq(i,4),fmpq(i+1,4),fmpq(0),U,0) for i in range(4*q.HB)]
            while st:
                y0,y1,u0,u1,dep=st.pop(); q.cnt+=1; cm,cb_,cd=q.smallhb(y0,y1); ry=arb((y1-y0)/2); ub,um,ru=ball(u0,u1),arb((u0+u1)/2),arb((u1-u0)/2)
                v=evalb(poly(A0,cm),um); pb=poly(Ab,cb_); gu=arb(evalb([x*k for k,x in enumerate(pb)][1:],ub).abs_upper())*ru; gy=arb(evalb(poly(Ab,cd),ub).abs_upper())*ry; gs=arb(evalb(poly(Ad,cb_),ub).abs_upper())*rs
                if v-gu-gy-gs>0: continue
                if dep>16 or q.cnt>cmax or not v>0 or (gs>gu and gs>gy): 
                    if gs>0 and dep_s>0: return split(None)
                    q.fail=('tail small hb',float(1/(u0+u1)*2),float((y0+y1)/2)); return False
                if gu>gy: m=(u0+u1)/2; st+=[(y0,y1,u0,m,dep+1),(y0,y1,m,u1,dep+1)]
                else: m=(y0+y1)/2; st+=[(y0,m,u0,u1,dep+1),(m,y1,u0,u1,dep+1)]
            # (b) hb>=HB
            def table(Av):
                co_={}
                for v,o in zip(Av,q.tw):
                    for key,x in o.items(): co_[key]=co_.get(key,arb(0))+v*x
                return [[co_.get((j,k),arb(0)) for k in range(L+1-j)] for j in range(L+1)]      # w^j u^k
            F0,Fb,Fd=table(A0),table(Ab),table(Ad)
            def ev(F,u,w,du=0,dw=0):
                r=arb(0)
                for j in range(L,dw-1,-1):
                    v=arb(0)
                    for k in range(L-j,du-1,-1): v=v*u+(F[j][k]*k if du else F[j][k])
                    r=r*w+(v*j if dw else v)
                return r
            st=[(fmpq(0),U,fmpq(i,8),fmpq(i+1,8),0) for i in range(8)]
            while st:
                u0,u1,w0,w1,dep=st.pop()
                if w1<=q.HB*u0: continue
                q.cnt+=1; um,wm=arb((u0+u1)/2),arb((w0+w1)/2); ru,rw=arb((u1-u0)/2),arb((w1-w0)/2); ub,wb=ball(u0,u1),ball(w0,w1); c=ev(F0,um,wm)
                gu=arb(ev(Fb,ub,wb,1,0).abs_upper())*ru; gw=arb(ev(Fb,ub,wb,0,1).abs_upper())*rw; gs=arb(ev(Fd,ub,wb).abs_upper())*rs
                if c-gu-gw-gs>0: continue
                if dep>16 or q.cnt>cmax or (gs>gu and gs>gw) or (not c>0 and w0>=q.HB*u1):
                    if gs>0 and dep_s>0: return split(None)
                    q.fail=('tail',float(2/(u0+u1)),float((w0+w1)/(u0+u1))); return False
                if gu>gw: m=(u0+u1)/2; st+=[(u0,m,w0,w1,dep+1),(m,u1,w0,w1,dep+1)]
                else: m=(w0+w1)/2; st+=[(u0,u1,w0,m,dep+1),(u0,u1,m,w1,dep+1)]
            return True
        return tail(s0,s1,4)
