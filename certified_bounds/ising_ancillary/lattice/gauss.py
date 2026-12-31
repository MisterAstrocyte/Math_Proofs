"""The Ising partition function at exp(-2K) = i, for any graph: Gauss sums.  usage: python3 gauss.py [largest L]"""
import sys, itertools, random, cmath
def gauss4(n,edges):
    """sum over spins of i^(number of broken bonds): elimination over F2 with diagonal mod 4. returns None for 0, else (power of 2 halves, eighth root of unity) : Z = 2^(a/2) * exp(i pi b/4)"""
    d=[0]*n; row=[0]*n
    for a,b in edges: d[a]+=1; d[b]+=1; row[a]^=1<<b; row[b]^=1<<a          # q = sum (s_a-s_b)^2 = deg*s - 2*s_a*s_b ; off-diagonal only matters mod 2
    d=[x%4 for x in d]; alive=set(range(n)); A=0; B=0
    def bitsof(x):
        while x: l=x&-x; yield l.bit_length()-1; x^=l
    while alive:
        v=next((i for i in alive if d[i]%2),None)
        if v is not None:                                    # odd diagonal: sum over this spin = (1+i^d) i^(-d l^2)
            alive.discard(v); r=row[v]; dv=d[v]; A+=1; B+=1 if dv==1 else -1
            L=list(bitsof(r))
            for a in L: row[a]^=(r&~(1<<a))|(1<<v); d[a]=(d[a]-dv)%4
            row[v]=0
            for a in L: row[a]&=~(1<<v)
            continue
        v=next(iter(alive)); r=row[v]
        if r==0:
            alive.discard(v)
            if d[v]==2: return None
            A+=2; continue
        w=(r&-r).bit_length()-1                              # both diagonals even: the sum over v forces s_w = d_v/2 + sum of the other neighbours of v
        alive.discard(v); alive.discard(w); A+=2; h=d[v]//2; rv=r&~(1<<w); rw=row[w]&~(1<<v); dw=d[w]
        Lv=list(bitsof(rv)); Lw=list(bitsof(rw))
        for a in Lv: row[a]&=~(1<<v)
        for a in Lw: row[a]&=~(1<<w)
        # substitute s_w = h + l(s), l over rv (mod 2):  d_w s_w^2 + 2 s_w m(s), m over rw
        # s_w^2 as integer 0/1: (h+l)^2 with h+l taken mod 2 = h + l^2 + 2 h l  (mod 4)
        B+=2*(dw*h)%8*1
        for a in Lv: d[a]=(d[a]+dw+2*dw*h)%4
        for a in Lw: d[a]=(d[a]+2*h)%4
        for a in Lv:                                         # 2 l m = 2 sum s_a s_b
            for b in Lw:
                if a==b: d[a]=(d[a]+2)%4
        for a in Lv: row[a]^=rw&~(1<<a)
        for b in Lw: row[b]^=rv&~(1<<b)
    return A,B%8
def torus(L):
    V=list(itertools.product(*map(range,L))); ix={v:i for i,v in enumerate(V)}; E=[]
    for v in V:
        for k in range(len(L)): w=list(v); w[k]=(w[k]+1)%L[k]; E.append((ix[v],ix[tuple(w)]))
    return len(V),E
def brute(n,E): return sum(1j**(sum((c>>a^c>>b)&1 for a,b in E)%4) for c in range(1<<n))
if __name__=='__main__':
    rnd=random.Random(1); bad=0
    for _ in range(200):                                     # random graphs against the direct sum over all states
        n=rnd.randrange(3,10); E=[tuple(rnd.sample(range(n),2)) for _ in range(rnd.randrange(2,16))]; g=gauss4(n,E); v=0 if g is None else 2**(g[0]/2)*cmath.exp(1j*cmath.pi*g[1]/4); bad+=abs(brute(n,E)-v)>1e-6
    print('200 random graphs, wrong:',bad)
    for L in [x for x in (3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,20) if x<=int((sys.argv+['12'])[1])]:
        n,E=torus((L,L,L)); g=gauss4(n,E); print('%2d^3 sites: Z(i) ='%L,'0' if g is None else {0:'',4:'-'}.get(g[1],'phase %d/8 '%g[1])+'2^%g'%(g[0]/2),flush=True)
