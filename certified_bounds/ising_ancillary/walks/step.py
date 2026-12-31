"""Tests of the one-step inequality (the lemma of Section 6 and its parts) on random small graphs, by summing over all spins:
 (1) GHS four-point form   <bcdx> <= <bx><cd>+<cx><bd>+<dx><bc>-2<bx><bc><bd>
 (2) Newman                <S x> <= sum_b <bx><S-b>   for |S|=5
 (3) the step   <a x>_H <= sum_b t/(1+t c_b) <b x>_(H-a) - (2t^3/Z) sum_S <bc><bd><bx>  for every choice of b in S
 (4) chi: the same summed over x, plus 1"""
import itertools, math, random
import numpy as np
rnd=random.Random(5)
def corr(n,E,K):
    S=np.array(list(itertools.product((1,-1),repeat=n)),dtype=np.int8); w=np.ones(len(S))
    for (i,j) in E: w*=np.exp(K*S[:,i]*S[:,j])
    Z=w.sum()
    return lambda A:(w*np.prod(S[:,list(A)],axis=1)).sum()/Z if len(A) else 1.
worst=[9,9,9,9]; cnt=0
for trial in range(220):
    n=rnd.randint(6,10); K=rnd.choice([0.1,0.2165,0.5,1.0]); t=math.tanh(K); a=0; deg=rnd.randint(3,min(6,n-1)); R=list(range(1,deg+1))
    Ep=[(i,j) for i in range(1,n) for j in range(i+1,n) if rnd.random()<rnd.choice([.25,.5])]; E=Ep+[(a,b) for b in R]
    cH=corr(n,E,K); cP=corr(n,Ep,K)
    for S in itertools.combinations(R,3):
        for x in range(1,n):
            for b in S:
                c,d=[y for y in S if y!=b]; A=sorted([b,c,d]+[x]); 
                prod=[y for y in (b,c,d) if y!=x] if x in S else [b,c,d,x]
                lhs=cP(prod); f=lambda p,q:1. if p==q else cP((p,q)); worst[0]=min(worst[0],f(b,x)*f(c,d)+f(c,x)*f(b,d)+f(d,x)*f(b,c)-2*f(b,x)*f(b,c)*f(b,d)-lhs)
    f=lambda p,q:1. if p==q else cP((p,q))
    if deg>=5:
        for S in itertools.combinations(R,5):
            for x in range(1,n):
                lhs=cP([y for y in S if y!=x] if x in S else list(S)+[x]); worst[1]=min(worst[1],sum(f(b,x)*cP([y for y in S if y!=b]) for b in S)-lhs)
    Zr=lambda B:sum(t**len(e)*cP(e) for k in range(0,len(B)+1,2) for e in itertools.combinations(B,k)); ZR=Zr(R)
    chi=0; bound=1; ch={S:rnd.choice(S) for S in itertools.combinations(R,3)}
    for x in range(1,n):
        rhs=sum(t*Zr([y for y in R if y!=b])/ZR*f(b,x) for b in R)-2*t**3/ZR*sum(f(b,x)*f(b,c)*f(b,d) for S,b in ch.items() for c,d in [[y for y in S if y!=b]]); l=cH((a,x)); worst[2]=min(worst[2],rhs-l); chi+=l; bound+=rhs
    worst[3]=min(worst[3],bound-1-chi); cnt+=1
    for b in R:                        # t/(1+t c_b) = t Z(R-b)/Z(R)
        c=corr(n,[e for e in E if e!=(a,b)],K)((a,b)); assert abs(t/(1+t*c)-t*Zr([y for y in R if y!=b])/ZR)<1e-9
print('graphs',cnt,'smallest slack: GHS %.2e, Newman %.2e, step %.2e, sum over x %.2e'%tuple(worst))
