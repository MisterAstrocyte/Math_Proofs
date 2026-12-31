# psi_S(0) = sum over exits (x in S, y not in S) of <s0 sx>_S for all connected S containing 0 (polycubes) up to a size, exact enumeration
import numpy as np, itertools, sys
t=np.tanh(0.221654626)
D=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
add=lambda a,b:(a[0]+b[0],a[1]+b[1],a[2]+b[2])
rots=[]
for p in itertools.permutations(range(3)):
    for s in itertools.product((1,-1),repeat=3): rots.append((p,s))
def canon(S): # keep 0 fixed
    return min(tuple(sorted((s[0]*x[p[0]],s[1]*x[p[1]],s[2]*x[p[2]]) for x in S)) for p,s in rots)
def psi(S,t):
    S=[(0,0,0)]+[x for x in S if x!=(0,0,0)]; ix={x:i for i,x in enumerate(S)}; n=len(S)
    s=np.arange(2**(n-1)); sp=[np.ones(len(s))]+[1-2.0*((s>>i)&1) for i in range(n-1)]
    w=np.ones(len(s))
    for x in S:
        for d in D[::2]:
            y=add(x,d)
            if y in ix: w=w*(1+t*sp[ix[x]]*sp[ix[y]])
    Z=w.sum(); return sum(sum(add(x,d) not in ix for d in D)*(w*sp[ix[x]]).sum()/Z for x in S)
if __name__=='__main__':
    level={canon([(0,0,0)])}
    for n in range(1,int(sys.argv[1])+1):
        v=sorted((psi(S,t),S) for S in level)
        print(n,len(level),'min %.5f'%v[0][0],v[0][1],'max %.4f'%v[-1][0],flush=True)
        if n<int(sys.argv[1]): level={canon(list(S)+[add(x,d)]) for S in level for x in S for d in D if add(x,d) not in S}
