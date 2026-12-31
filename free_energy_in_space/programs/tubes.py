"""Tubes of the cubic Ising magnet: which columns, which couplings, and certified limits for ln(largest eigenvalue) from tube.c and tube2.c.
Needs a C compiler (gcc); the two programs are compiled into this folder at the first use."""
import os, subprocess
HERE=os.path.dirname(os.path.abspath(__file__))
def program(name):
    p=os.path.join(HERE,name)
    if not os.path.exists(p): subprocess.run(["gcc","-O3","-march=native","-o",p,p+".c","-lm"],check=True)
    return p
def run(txt,K,eps=1e-10,maxit=2000):
    """tube.c: all couplings K. Returns (at least, at most, layers)"""
    o=subprocess.run([program("tube"),repr(float(K)),repr(eps),str(maxit)],input=txt,capture_output=True,text=True).stdout.split(); return float(o[1]),float(o[2]),int(o[3])
def run2(txt,eps=1e-10,maxit=3000):
    """tube2.c: couplings and fields from the text"""
    o=subprocess.run([program("tube2"),repr(eps),str(maxit)],input=txt,capture_output=True,text=True).stdout.split(); return float(o[1]),float(o[2])

# ---- Theorem 4: columns before (0,0), free walls or + walls ----
def past(c): return c[0]<0 or (c[0]==0 and c[1]<0)
def tube(cols,plus):
    """tube with the columns cols; plus: the columns before (0,0) outside cols are +1, the later ones are absent"""
    cols=sorted(cols); ix={c:i for i,c in enumerate(cols)}; b=[]; n=[0]*len(cols)
    for c in cols:
        for d in ((1,0),(0,1)):
            e=(c[0]+d[0],c[1]+d[1])
            if e in ix: b.append((ix[c],ix[e],1))
        if plus:
            for d in ((1,0),(0,1),(-1,0),(0,-1)):
                e=(c[0]+d[0],c[1]+d[1])
                if e not in ix and past(e): n[ix[c]]+=1
    return "%d %d\n"%(len(cols),len(b))+"".join("%d %d %d\n"%x for x in b)+" ".join(map(str,n))+"\n"
W21=[(x,y) for x in (-3,-2,-1) for y in range(-3,3)]+[(0,-1),(0,-2),(0,-3)]   # found by adding the best column one after the other
W23=W21+[(-4,0),(-4,-1)]
def step(W,plus,K,eps):
    """F(W+0)-F(W): (at least, at most)"""
    A=run(tube(W+[(0,0)],plus),K,eps); B=run(tube(W,plus),K,eps); return A[0]-B[1],A[1]-B[0]

# ---- Theorem 5(a): rings ----
def torus(a,b):
    B={}
    for x in range(a):
        for y in range(b):
            i=x*b+y
            for j in (((x+1)%a)*b+y,x*b+(y+1)%b): k=(min(i,j),max(i,j)); B[k]=B.get(k,0)+1
    return "%d %d\n"%(a*b,len(B))+"".join("%d %d %d\n"%(i,j,m) for (i,j),m in B.items())+" ".join(["0"]*(a*b))+"\n"

# ---- Theorem 5(b): two Rayleigh quotients ----
def grid(K,m,k,par,ring=False):
    """m layers, k rows (free ends or ring). par = (K_s, h_s; first and last row: coupling along the tube, coupling across, field; the same three for its two outer columns)"""
    K=float(K); Ks,hs,Ke3,Ke1,he,Kc3,Kc1,hc=[float(x) for x in par]
    ix=lambda i,j:i*k+j; b=[]; c=[]
    for i in range(m):
        si=(i in (0,m-1))
        for j in range(k):
            sj=(not ring) and (j in (0,k-1))
            K3=[K,Ks][si] if not sj else [Ke3,Kc3][si]
            h=[0,hs][si] if not sj else [he,hc][si]
            c.append((K3,h))
            if i+1<m: b.append((ix(i,j),ix(i+1,j), K if not sj else (Kc1 if (si or i+1==m-1) else Ke1)))
            if j+1<k or ring: b.append((ix(i,j),ix(i,(j+1)%k), [K,Ks][si]))
    return "%d %d\n"%(m*k,len(b))+"".join("%d %d %r\n"%x for x in b)+"".join("%r %r\n"%x for x in c)
def low(K,m,k,b,par,eps=1e-9):
    """F[(m+1) x (k+1)] - F[(m+1) x k] - F[m x ring of b]/b, a proved lower limit for f"""
    A=run2(grid(K,m+1,k+1,par),eps); B=run2(grid(K,m+1,k,par),eps); C=run2(grid(K,m,b,par,True),eps); return A[0]-B[1]-C[1]/b
