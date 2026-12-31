"""test_crossing.py: an independent test of the yes-certificates: adds up the blocks and compares both sides of the crossing equation.
The program certify.py never looks at a block; here nothing but blocks is used, together with the strengths from the certificate."""
import os; DATA=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','data','')
from flint import arb, ctx
import json, sys, random
import certify as C
ctx.prec=200
def block(D,z): D=arb(D); r=z/(1+(1-z).sqrt())**2; return (4*r)**D*(r*r).hypgeom_2f1(arb(1)/2,D,D+arb(1)/2)      # G_D(z) in the variable rho
def free(D,p): D=arb(D); p=arb(p); return D.gamma()**2*(D+p-1).gamma()/(p.gamma()**2*(2*D-1).gamma()*(D-p+1).gamma())
def test(c,zs=('0.31','0.2','0.12'),K=3000,M=90):
    ok,v,ps=C.check(c); assert ok
    s=C.Q(c['s']); p=2*s; Ds=[C.Q(x) for x in c['fields']]; cols=[C.column(p,D,K,M)[0] for D in Ds]
    # strengths again with the long ladder
    g=C.Q(c['g']); N=[m for m in range(20) if p+m<g]; un=[i for i,x in enumerate(c['strengths']) if x is None]; ps=[None if x is None else arb(C.Q(x)) for x in c['strengths']]
    if N:
        A=C.arb_mat(len(N),len(N),[cols[i][m] for m in N for i in un]); b=C.arb_mat(len(N),1,[-1-sum((ps[i]*cols[i][m] for i in range(len(Ds)) if i not in un),arb(0)) for m in N]); X=A.solve(b)
        for k,i in enumerate(un): ps[i]=X[k,0]
    R=[1+sum((x*cl[m] for x,cl in zip(ps,cols)),arb(0)) for m in range(M+1)]
    def F(z):
        S=arb(1)+sum((x*free(D,p)*block(D,z) for x,D in zip(ps,Ds)),arb(0))
        return S+sum((free(p+m,p)*R[m]*block(p+m,z) for m in range(M+1) if m not in N),arb(0))
    o=[]
    for z in zs:
        z=arb(z); a=F(z)/z**arb(p); b=F(1-z)/(1-z)**arb(p); o.append((float(a),float(abs(a-b).upper()/a)))
    return o
if __name__=='__main__':
    L=json.load(open(DATA+'certificates_line.json')); random.seed(1); pick=sorted(random.sample(range(len(L)),int(sys.argv[1]) if len(sys.argv)>1 else 8)); w=0
    for i in pick:
        o=test(L[i]); w=max(w,max(x[1] for x in o)); print(L[i]['s'],L[i]['e'],len(L[i]['fields']),'fields, largest relative difference of the two sides %.1e'%max(x[1] for x in o))
    print('worst',w)
