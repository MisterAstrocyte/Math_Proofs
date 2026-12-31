"""Do the tables contain the truth? At random places the low layers are computed afresh, without any Taylor series, and must lie inside the balls."""
import random
from mixcert import *
def contain(T,num=60,seed=1):
    rnd=random.Random(seed); bad=0; mx=0; Li=T.Li; K=T.K; n=T.n; P0=ctx.prec
    for q in range(num):
        ctx.prec=P0+80; dl=arb(T.dc+T.dh*fmpq(rnd.randint(-1000,1000),1000)); odd=q%3>0; l,a,b,M=rnd.choice(T.odd if odd else T.even+T.eps); x=(b-a)*fmpq(rnd.randint(-1000,1000),2000); D=(a+b)/2+x
        Ly=Layers(T.ES,dl if odd else None,1); fac=odd and l>0; m=max(nmx(a,T.ES),1 if fac else 0); c=cellD(Ly,Li,l,arb(D),1,m,fac)[0]; z=[arb(0)]*n; e=[c[0][0,i] for i in range(n)]; o=[c[1][0,i] for i in range(n)] if c[1] is not None else z
        ctx.prec=P0
        def tay(R): return [sum((R[p][i]*arb(x)**p for p in range(K+1)),arb(0)) for i in range(n)]
        if odd:
            t=dl-arb(T.dc); V=[tay(M[r][0]) for r in range(T.KD+1)]; A=[tay(M[r][1]) for r in range(T.KD+1)]
            S=[sum((V[r][i]*t**r for r in range(T.KD+1)),arb(0)) for i in range(n)]; L=[sum((A[r][i]*t**r for r in range(T.KD+1)),arb(0)) for i in range(n)]; sg=(-1)**l
            pairs=[(S[i],e[i]+o[i]) for i in range(n)]+[(L[i],(e[i]-o[i])*sg) for i in range(n)]
        else: pairs=[(y,e[i]) for i,y in enumerate(tay(M))]
        for u,v in pairs:
            if not u.overlaps(v): bad+=1
            # how much of the ball is needed
        big=max(float(abs(v).abs_upper()) for _,v in pairs); mx=max(mx,max(float((u-v).abs_upper()) for u,v in pairs)/big)
    print('containment: %d random places, %d numbers outside their balls, largest distance+radius relative to the largest entry %.1e'%(num,bad,mx),flush=True); return bad
