"""test_explicit.py: an independent test of the explicit solution: at random places of the proved region the blocks are added up and both sides of the crossing equation are compared.
region.py never looks at a block; here the strengths P, Q, k and R_m are put into the sum of the blocks 0, e, 4, 2s+m (m = 3 ... 90)."""
from flint import arb, fmpq, ctx
import random, sys
import region as G
ctx.prec=160
def block(D,z): r=z/(1+(1-z).sqrt())**2; return (4*r)**D*(r*r).hypgeom_2f1(arb(1)/2,D,D+arb(1)/2)
def free(D,p): return D.gamma()**2*(D+p-1).gamma()/(p.gamma()**2*(2*D-1).gamma()*(D-p+1).gamma())
def test(s,e,M=90,K=2500,zs=('0.31','0.2','0.12')):
    s,e=arb(s),arb(e); p=2*s; P,Q,k,R=G.numbers(s,e,K=K,M=M); four=arb(4)
    def F(z): return 1+P*free(e,p)*block(e,z)+Q*free(four,p)*block(four,z)+sum((free(p+m,p)*R[m]*block(p+m,z) for m in range(3,M+1)),arb(0))
    w=0
    for z in zs: z=arb(z); x=F(z)/z**p; y=F(1-z)/(1-z)**p; w=max(w,float(abs(x-y).upper()/x))
    return w,(float(P),float(Q),float(k)),[float(x) for x in R[3:9]]
if __name__=='__main__':
    n=int(sys.argv[1]) if len(sys.argv)>1 else 40; random.seed(5); w=0; k=0
    while k<n:
        s=fmpq(random.randrange(5001,9990),10000); e=fmpq(random.randrange(20000,30000),10000)
        if not e<2*s+1 or not G.check(arb(2*s-1),arb((2*s+1-e)/(2*s-1)))[0]: continue
        x=test(s,e); w=max(w,x[0]); k+=1
    print(n,'random places, largest relative difference of the two sides (with all rounding errors) %.1e'%w)
    for s,e in ((fmpq(4,5),fmpq(5,2)),(fmpq(3,5),fmpq(218,100)),(fmpq(9,10),fmpq(5,2)),(fmpq(3,4),fmpq(242,100))): x=test(s,e); print(s,e,'P Q k',[round(v,6) for v in x[1]],'rungs 3 to 8',[round(v,5) for v in x[2]],'%.1e'%x[0])
