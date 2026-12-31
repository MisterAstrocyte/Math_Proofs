"""second.py: a SECOND proof program for the certificates, written with another formula and without ball.py.
(1-x)^s k_h((1+x)/2) = sum_j t_j(h) (1-x)^s (4r)^h r^(2j),  r = r((1+x)/2),  t_j(h) = (1/2)_j (h)_j / ((h+1/2)_j j!), 0 <= t_j <= 1, growing in h.
(1-x)^s (r/r0)^a = sum_m p_m(a,s) x^m with exact polynomials p_m (exponential of a*log(r/r0)+s*log(1-x), d log r/dx = sqrt2/((1+x) sqrt(1-x))).
So up to the factor (4 r0)^h > 0 the coefficient m is  Phi_m(h) = sum_j t_j(h) X^j p_m(h+2j,s),  X = r0^2 = (3-2 sqrt2)^2.   No recursion in m for each field, no function eps(h).
All enclosures by the mean value theorem in h, s (first order).   usage: second.py name [H]"""
import json,sys,os,time
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from flint import arb,fmpq,ctx
ctx.prec=128
SQ=arb(2).sqrt(); X=(3-2*SQ)**2; J=16
q=lambda t: fmpq(Fr(t).numerator,Fr(t).denominator)
def iv(a,b): a,b=arb(a),arb(b); return (a+b)/2+arb(0,((b-a)/2).abs_upper())
def absu(v): return arb(v.abs_upper())
def polys(L):
    """p_m(a,s) as {(i,j): coefficient of a^i s^j}"""
    c=[fmpq(1)]; 
    for k in range(1,L+1): c.append(c[-1]*fmpq(2*k-1,2*k))                     # (1-x)^(-1/2)
    g=[sum(((-1)**(i-k)*c[k] for k in range(i+1)),fmpq(0)) for i in range(L+1)]      # 1/((1+x) sqrt(1-x))
    p=[{(0,0):arb(1)}]
    for m in range(1,L+1):
        o={}
        for i in range(1,m+1):                                                    # m p_m = sum_i i q_i p_(m-i),  i q_i = a sqrt2 g_(i-1) - s
            for (x,y),v in p[m-i].items(): o[(x+1,y)]=o.get((x+1,y),arb(0))+v*SQ*g[i-1]/m; o[(x,y+1)]=o.get((x,y+1),arb(0))-v/m
        p.append(o)
    return p
def ins(p,s,der=False):
    """p_m at a number s (or its derivative in s): coefficients in a"""
    n=max(i for i,_ in p)+1; o=[arb(0)]*n
    for (i,j),v in p.items():
        if der: o[i]+= v*j*s**(j-1) if j else 0
        else: o[i]+=v*s**j
    return o
def val(c,a):
    r=arb(0)
    for v in reversed(c): r=r*a+v
    return r
def dval(c,a):
    r=arb(0)
    for k in range(len(c)-1,0,-1): r=r*a+c[k]*k
    return r
def tj(h):
    o=[arb(1)]
    for j in range(J): o.append(o[-1]*(h+j)/(h+j+fmpq(1,2))*fmpq(2*j+1,2*j+2))
    return o
def tail_bound(c,amax):      # sum_{j>J} X^j (|p|(amax+2j)): each term is less than half of the one before
    j=J+1; return 2*X**j*sum((absu(v)*(amax+2*j)**k for k,v in enumerate(c)),arb(0))
class Box:
    def __init__(z,L,a,s0,s1,H,HB=4):
        z.L,z.H,z.HB=L,H,HB; P=polys(L); z.ix=[(m,S-m) for S in range(1,L+1,2) for m in range((S+1)//2)]; z.a=[q(v) for v in a]; sm=(s0+s1)/2; z.rs=absu(arb((s1-s0)/2)); sb=iv(s0,s1); z.P=P
        z.p0=[ins(p,arb(sm)) for p in P]; z.pb=[ins(p,sb) for p in P]; z.ps=[ins(p,sb,True) for p in P]; z.c0,z.c1={}, {}
    def Phi(z,c,h,der=False):
        """sum_j t_j(h) X^j c_m(h+2j) for all m; der: derivative in h (ball h), t_j' = t_j sum_i (1/2)/((h+i)(h+i+1/2)); written without division by h"""
        t=tj(h); o=[]
        if der:
            d=[arb(0)]                                                             # derivative of t_j: product rule
            for j in range(J): f=(h+j)/(h+j+fmpq(1,2)); f1=fmpq(1,2)/(h+j+fmpq(1,2))**2; d.append((d[-1]*f+t[j]*f1)*fmpq(2*j+1,2*j+2))
        amax=absu(h)
        for cm in c:
            v=arb(0)
            for j in range(J+1):
                x=X**j
                if der: v+=x*(d[j]*val(cm,h+2*j)+t[j]*dval(cm,h+2*j))
                else: v+=x*t[j]*val(cm,h+2*j)
            if der: e=tail_bound([cm[k]*(k if k else 1) for k in range(1,len(cm))] or [arb(0)],amax)+3*tail_bound(cm,amax)        # |t_j'| <= sum_i (1/2)/(i+1/2)^2 X.. <= 3 for h>=0
            else: e=tail_bound(cm,amax)
            o.append(v+arb(0,e.abs_upper()))
        return o
    def cell(z,lo,hi):         # value in the middle (s middle), and enclosures on the cell: value, derivative in h, derivative in s
        k=(lo,hi)
        if k not in z.c0: m,b=arb((lo+hi)/2),iv(lo,hi); z.c0[k]=(z.Phi(z.p0,m),z.Phi(z.pb,b),z.Phi(z.pb,b,True),z.Phi(z.ps,b))
        return z.c0[k]
    def form(z,A,B): return sum((v*(A[m]*B[n]+A[n]*B[m]) for v,(m,n) in zip(z.a,z.ix)),arb(0))
    def pos(z,l,lo,hi,dep=0):
        z.n+=1; A,B=z.cell(lo+l,hi+l),z.cell(lo,hi); r=arb((hi-lo)/2)
        f=z.form(A[0],B[0]); dh=z.form(A[2],B[1])+z.form(A[1],B[2]); ds=z.form(A[3],B[1])+z.form(A[1],B[3])
        if f-absu(dh)*r-absu(ds)*z.rs>0: return True
        if dep>5 or not f>0: z.fail=(l,float(lo+hi)+l); return False
        m=(lo+hi)/2; return z.pos(l,lo,m,dep+1) and z.pos(l,m,hi,dep+1)
    def heavy(z,c,h0):          # Phi_m(h) for h>=h0 as polynomial in h with balls: t_j(h) in [t_j(h0), t_j(oo)]
        t=tj(arb(h0)); ti=arb(1); o=[]; T=[]
        for j in range(J+1): T.append(iv(t[j].lower(),ti.upper())); ti=ti*fmpq(2*j+1,2*j+2)
        for cm in c:
            n=len(cm); w=[arb(0)]*n
            for j in range(J+20):
                x=X**j*(T[j] if j<=J else iv(0,1))
                for k,v in enumerate(cm):
                    b=1
                    for i in range(k,-1,-1): w[i]+=x*v*b*arb(2*j)**(k-i); b=b*i//(k-i+1)
            e=X**(J+19)*sum((absu(v)*(2*J+60)**k*2**k for k,v in enumerate(cm)),arb(0))
            o.append([v+arb(0,e.abs_upper()) for v in w])
        return o
    def tail(z):
        L=z.L; U=fmpq(1,z.H); Hv=[z.heavy(c,z.H) for c in (z.p0,z.pb,z.ps)]
        def up(C,B):            # coefficients of u^k in u^L sum a (Phi_m(h) B_n + Phi_n(h) B_m)
            o=[arb(0)]*(L+1)
            for v,(m,n) in zip(z.a,z.ix):
                for x,y in ((m,n),(n,m)):
                    for i,cc in enumerate(C[x]): o[L-i]+=v*cc*B[y]
            return o
        st=[(fmpq(i,4),fmpq(i+1,4),fmpq(0),U,0) for i in range(4*z.HB)]
        while st:
            y0,y1,u0,u1,dep=st.pop(); z.n+=1; B=z.cell(y0,y1); um,ub=arb((u0+u1)/2),iv(u0,u1); f=val(up(Hv[0],B[0]),um); W=up(Hv[1],B[1])
            du=absu(dval(W,ub))*arb((u1-u0)/2); dy=absu(val(up(Hv[1],B[2]),ub))*arb((y1-y0)/2); ds=absu(val([p+r for p,r in zip(up(Hv[2],B[1]),up(Hv[1],B[3]))],ub))*z.rs
            if f-du-dy-ds>0: continue
            if dep>9 or not f>0: z.fail=('small hb',float(y0+y1)/2,float(2/(u0+u1))); return False
            if du>dy and du>ds or (ds>=dy and dep%2): m=(u0+u1)/2; st+=[(y0,y1,u0,m,dep+1),(y0,y1,m,u1,dep+1)]
            else: m=(y0+y1)/2; st+=[(y0,m,u0,u1,dep+1),(m,y1,u0,u1,dep+1)]
        Hb=[z.heavy(c,z.HB) for c in (z.p0,z.pb,z.ps)]
        def two(C,B):           # {(j,k): coefficient of w^j u^k}
            o=[[arb(0)]*(L+1) for _ in range(L+1)]
            for v,(m,n) in zip(z.a,z.ix):
                for x,y in ((m,n),(n,m)):
                    for i,cc in enumerate(C[x]):
                        for j,bb in enumerate(B[y]): o[j][L-i-j]+=v*cc*bb
            return o
        F0,Fb=two(Hv[0],Hb[0]),two(Hv[1],Hb[1]); G1,G2=two(Hv[2],Hb[1]),two(Hv[1],Hb[2]); Fs=[[x+y for x,y in zip(r,t)] for r,t in zip(G1,G2)]
        ev=lambda F,u,w: val([val(r,u) for r in F],w)
        st=[(fmpq(0),U,fmpq(i,8),fmpq(i+1,8),0) for i in range(8)]
        while st:
            u0,u1,w0,w1,dep=st.pop()
            if w1<=z.HB*u0: continue
            z.n+=1; um,ub,wm,wb=arb((u0+u1)/2),iv(u0,u1),arb((w0+w1)/2),iv(w0,w1); f=ev(F0,um,wm); ds=absu(ev(Fs,ub,wb))*z.rs
            du=absu(val([dval(r,ub) for r in Fb],wb))*arb((u1-u0)/2); dw=absu(dval([val(r,ub) for r in Fb],wb))*arb((w1-w0)/2)
            if f-du-dw-ds>0: continue
            if dep>14: z.fail=('tail',float(w0+w1)/2,float(u0+u1)/2); return False
            if du>dw and du>ds or (ds>=dw and dep%2): m=(u0+u1)/2; st+=[(u0,m,w0,w1,dep+1),(m,u1,w0,w1,dep+1)]
            else: m=(w0+w1)/2; st+=[(u0,u1,w0,m,dep+1),(u0,u1,m,w1,dep+1)]
        return True
def prove_s(c,H,s0,s1):
    e0,e1,c0,G2=[q(v) for v in c['e']+[c['c0'],c['G2']]]; assert e0<e1 and q(c['G0'])==2; z=Box(c["L"],c["a"],s0,s1,H,4 if c["L"]<9 else 16); z.n=0; z.fail=None; step=fmpq(1,8)
    # unit field and T, for s on 40 pieces, divided by s
    for i in range(40):
        s=iv(s0+(s1-s0)*fmpq(i,40),s0+(s1-s0)*fmpq(i+1,40)); ps=[ins(p,s) for p in z.P]; one=[r[0] for r in ps]
        dv=[sum((v*s**(j-1) for (i_,j),v in p.items() if i_==0 and j>0),arb(0)) for p in z.P]                                     # p_m(0,s)/s for m>=1
        unit=sum((v*(one[m]*dv[n]) for v,(m,n) in zip(z.a,z.ix)),arb(0)); F2=z.Phi(ps,arb(2)); k=(4*(3-2*SQ))**2; T=k*sum((v*(F2[m]*one[n]+F2[n]*one[m]) for v,(m,n) in zip(z.a,z.ix)),arb(0))
        if not (unit>0 and unit+s/(2*c0)*T>0): z.fail='unit'; return False,z
    def line(l,lo,hi=None):
        x=lo; hi=hi if hi is not None else fmpq(H-l)
        while x<hi:
            y=min(hi,(fmpq(int((x*8).p//(x*8).q)+1,8)))
            if not z.pos(l,x,y): return False
            x=y
        return True
    if not line(0,e0/2,e1/2) or not line(0,fmpq(1)): return False,z
    if not line(2,(G2-2)/2): return False,z
    for l in range(4,H+1,2):
        if not line(l,fmpq(0)): return False,z
    return z.tail(),z
def prove(c,H,depth=5):
    """splits the interval of s until every part is proved"""
    st=[(q(c['s'][0]),q(c['s'][1]),0)]; n=k=0
    while st:
        s0,s1,d=st.pop(); ok,z=prove_s(c,H,s0,s1); n+=z.n
        if ok: k+=1; continue
        if d>=depth: z.n=n; z.parts=k; return False,z
        m=(s0+s1)/2; st+=[(m,s1,d+1),(s0,m,d+1)]
    z.n=n; z.parts=k; return True,z
if __name__=='__main__':
    D=json.load(open(os.path.dirname(os.path.abspath(__file__))+'/certificates.json')); H=int(sys.argv[2]) if len(sys.argv)>2 else 30; t0=time.time(); allok=True
    for c in D[sys.argv[1]]:
        ok,z=prove(c,H); allok&=ok; print('second program: %s L=%d s in %s e in %s c < %s : %s  parts of s: %d  boxes %d  %.0f s'%(sys.argv[1],c['L'],c['s'],c['e'],c['c0'],'PROVED' if ok else 'not proved '+str(z.fail),z.parts,z.n,time.time()-t0),flush=True)
    print('all:',allok)
