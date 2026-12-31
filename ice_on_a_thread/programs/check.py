"""Repeats the numbers of the paper apart from the longest runs.   python3 check.py     (needs numpy and gcc; about half a minute)"""
import collections,itertools,json,math,random,re,subprocess
from fractions import Fraction
import numpy as np, law
subprocess.run('gcc -O3 -march=native -fopenmp -w ice.c -o ice -lm; gcc -O3 -march=native -fopenmp -w sectors.c -o sectors -lm',shell=True,check=True)
print('1. THE CRYSTALS   neighbours of the 1st, 2nd, ... kind of an oxygen, counted along the bonds')
def nb_c(v):
    s,x,y,z=v; g=1 if s==0 else -1
    return [(1-s,x+g*a,y+g*b,z+g*c) for a,b,c in ((0,0,0),(1,0,0),(0,1,0),(0,0,1))]
def nb_h(v):          # A1=0 and B2=3 are black, B1=1 and A2=2 white
    s,x,y,z=v
    if s==0: return [(1,x,y,z),(1,x+1,y,z),(1,x,y+1,z),(2,x,y,z)]
    if s==1: return [(0,x,y,z),(0,x-1,y,z),(0,x,y-1,z),(3,x,y,z-1)]
    if s==2: return [(0,x,y,z),(3,x,y,z),(3,x+1,y,z),(3,x,y+1,z)]
    return [(2,x,y,z),(2,x-1,y,z),(2,x,y-1,z),(1,x,y,z+1)]
for name,nb in (('cubic ice   ',nb_c),('ordinary ice',nb_h)):
    seen={(0,0,0,0)}; fr=[(0,0,0,0)]; c=[]
    for k in range(6): new=set(u for v in fr for u in nb(v))-seen; seen|=new; fr=list(new); c.append(len(new))
    print('  ',name,c,' every bond counted from both ends:',all(v in nb(u) for v in seen for u in nb(v)))
print('2. COVERS   complete counting on random networks with 3+3 and 4+4 atoms, four bonds at every atom')
def count2(nv,E):     # choices of bonds with two at every atom
    E=sorted(E); left=[sum((a==v)+(b==v) for a,b in E) for v in range(nv)]; dp={(0,)*nv:1}
    for a,b in E:
        left[a]-=1; left[b]-=1; nd=collections.Counter()
        for st,c in dp.items():
            for t in (0,1):
                s=list(st); s[a]+=t; s[b]+=t
                if all(s[x]<=2 and s[x]+left[x]>=2 for x in (a,b)): nd[tuple(s)]+=c
        dp=nd
    return sum(dp.values())
random.seed(1); less=0
for trial in range(120):
    m=3+trial%2; E=sorted((i,m+q) for _ in range(4) for i,q in enumerate(random.sample(range(m),m))); c=count2(2*m,E); L=[]
    for a,b in E: s=random.randint(0,1); L+=[(2*a,2*b+s),(2*a+1,2*b+1-s)]
    d=count2(4*m,L); assert d<=c*c; less+=d<c*c
print('   120 random covers with two sheets: never more than the square, less in',less)
print('3. THE MATRIX   closed threads: complete counting against the trace of the power of the matrix (built here from its definition)')
def closed(kind,N,p,q,r):
    nb=nb_c if kind=='c' else nb_h; k=2 if kind=='c' else 4; P=(p,q,r); E=[]
    for n in range(N):
        for s in ((0,) if kind=='c' else (0,3)):
            for t,x,y,z in nb((s,0,0,0)): E.append((k*n+s,k*((n+P[0]*x+P[1]*y+P[2]*z)%N)+t))
    return k*N,E
def trace(kind,N,p,q,r):       # remembers, for every bond that leads g cells back, the last g choices
    steps=[p,q,r] if kind=='c' else [p,q,p,q,r]; D=len(steps); B=sum(steps); off=[sum(steps[:i]) for i in range(D)]; T=np.zeros((1<<B,1<<B),dtype=object)
    for o in range(1<<B):
        old=[o>>(off[i]+steps[i]-1)&1 for i in range(D)]; base=0
        for i in range(D): base|=(((o>>off[i])<<1)&((1<<steps[i])-1))<<off[i]
        for new in itertools.product((0,1),repeat=D):
            if kind=='c': W=sum(u+sum(old)==2==u+sum(new) for u in (0,1))
            else: W=sum(old[0]+old[1]+u+t==2==u+old[4]+new[0]+new[1] and t+old[2]+old[3]+e==2==e+new[2]+new[3]+new[4] for u in (0,1) for t in (0,1) for e in (0,1))
            if W: T[base|sum(x<<off[i] for i,x in enumerate(new)),o]+=W
    M=T
    for _ in range(N-1): M=T.dot(M)
    return int(sum(M[i,i] for i in range(1<<B))),T
for kind,N,t in (('c',8,(1,2,3)),('h',6,(1,1,1))):
    a=count2(*closed(kind,N,*t)); b,T=trace(kind,N,*t); mu=max(abs(np.linalg.eigvals(T.astype(float)))); at=2 if kind=='c' else 4
    print('  ',kind,t,N,'cells:',a,'=',b,a==b,'  largest eigenvalue: W = %.9f'%(mu**(1/at)))
_,T=trace('c',1,1,2,3); M=np.eye(64,dtype=object); tr=[]; lucas=[2,3]; s=[0,1,5,10]
for n in range(1,65): M=T.dot(M); tr.append(int(sum(M[i,i] for i in range(64)))); lucas.append(3*lucas[-1]-lucas[-2]); s.append(s[-1]+2*s[-2]+s[-3])
ok=all(tr[n-1]==2+lucas[n]+(2 if n%3==0 else -1)+2*s[n] for n in range(1,65))
print('   GOLDEN c (1,2,3): for 1 to 64 cells the number of states is 2 + L(2n) + (2 or -1) + 2 s(n), exactly:',ok,'  so the largest eigenvalue is ((1+sqrt 5)/2)^2 and W = (1+sqrt 5)/2 = %.9f'%((1+5**.5)/2))
def ice(k,p,q,r,tol=1e-8):
    o=subprocess.run(['./ice',k,str(p),str(q),str(r),'4000',str(tol)],capture_output=True,text=True).stdout.split(); assert o[-1]=='proved'; return int(o[0]),int(o[2]),float(o[4])
print('   ice.c for the same threads: W = %.9f and %.9f'%(ice('c',1,2,3)[2],ice('h',1,2,1)[2]))
_,T=trace('h',1,1,2,1); print('   ordinary ice: the numbers (p,q,r) of ice.c stand for the thread (p,p-q,r) of the paper.  (1,2,1): counts with 5 to 7 cells for (1,-1,1):',[count2(*closed('h',N,1,-1,1)) for N in (5,6,7)],
  ' for the matrix with the numbers (1,2,1):',[trace('h',N,1,2,1)[0] for N in (5,6,7)],' eigenvalue: W = %.9f'%(max(abs(np.linalg.eigvals(T.astype(float))))**.25))
print('4. THE PLANE   square ice, arrows on the bonds: ln W = (3/2) ln(4/3) = %.10f (Lieb)'%(1.5*math.log(4/3)))
f=1.5*math.log(4/3)
for p,q in ((1,2),(2,3),(1,4),(3,4),(4,5),(5,8),(7,8),(8,9),(1,3),(3,5),(5,7),(7,9)):
    B,n,W=ice('s',p,q,0,1e-10); e=math.log(n/1e9)-f; assert e>0; print('   PLANE',p,q,B,'%.7f %.7f %.5f'%(math.log(n/1e9),e,e*(p*p+q*q)))
print('   limits of the last column: pi/12 = %.5f for an odd number of bits, pi/6 = %.5f for an even one'%(math.pi/12,math.pi/6))
def up(num,at,d=9):             # smallest number with d digits whose at-th power is at least num/10^9, in whole numbers
    x=int((num/1e9)**(1/at)*10**d)-3
    while Fraction(x,10**d)**at<Fraction(num,10**9): x+=1
    return '%d.%0*d'%(x//10**d,d,x%10**d)
print('5. THREADS UP TO 21 BITS   the matrix and the test in whole numbers, once more')
R=json.load(open('runs.json')); by={(x['kind'],x['p'],x['q'],x['r']):x for x in R}
for t in (('h',2,8,1),('h',2,9,1),('h',2,10,1),('c',3,4,16),('c',3,4,18),('c',3,4,20)):
    B,n,W=ice(*t); print('  ',t,B,'bits  W <=',up(n,4 if t[0]=='h' else 2,7),'  runs.json:',up(by[t]['num'],4 if t[0]=='h' else 2,7))
print('6. THE BEST THREADS   (from runs.json)')
KB=8.31446261815324; best={}
for k,name in (('h','ordinary ice'),('c','cubic ice')):
    for B in sorted({x['bits'] for x in R if x['kind']==k}):
        x=min((x for x in R if x['kind']==k and x['bits']==B),key=lambda x:x['num']); at=4 if k=='h' else 2; best[k]=min(best.get(k,'9'),up(x['num'],at))
        g=law.lattice(k,x['p'],x['q'],x['r']); print('   BEST',k,B,x['p'],x['q'],x['r'],up(x['num'],at),'%.4f %.4f %.3f'%(math.sqrt(g[0]),math.sqrt(g[2]),x['A']),sum(1 for y in R if y['kind']==k and y['bits']==B))
    print('   RESULT',k,name,'W <=',best[k],'  R ln W <= %.4f J/(mol K)'%(KB*math.log(float(best[k]))+5e-5))
for n,w in (('Pauling 3/2',1.5),('Boruszewski, proved lower limit',1.506717705),('Kolafa, simulation',1.507466)): print('   ENTROPY %-32s W = %-12s R ln W = %.4f'%(n,w,KB*math.log(w)))
print('7. THE LAW (measured, not proved)')
E=json.load(open('even.json')); c=[x['c1'] for x in E]+[x['c2'] for x in E]; c0=sum(x['c1'] for x in E)/len(E)
print('   the constant c from the blocks of %d threads with an even number of bits: %.4f to %.4f; mean from f=1: %.4f'%(len(E),min(c),max(c),c0))
o=subprocess.run(['./sectors','c','3','4','15','700'],capture_output=True,text=True).stdout.split(); d={float(a):float(b) for a,b in zip(o[1::2],o[2::2])}; A=law.Z_A('c',3,4,15)[1]
print('   once more for c (3,4,15): %.4f'%((d[0]-d[1])*A*A))
for par,nm in ((0,'even'),(1,'odd')):
    for k in 'hc':
        X=[x for x in R if x['kind']==k and x['bits']%2==par and x['Z']<.25]; w=[math.exp(math.log(x['num']/1e9)/(4 if k=='h' else 2)-law.v*x['Z']/(4*math.pi)+(c0/4/x['A']**2 if par else 0)) for x in X]
        s=sorted(zip([x['Z'] for x in X],w))[:3]; print('   LAW',nm,k,len(X),'threads: limit minus law gives W between %.5f and %.5f; the three with the smallest sum:'%(min(w),max(w)),' '.join('%.6f'%b for _,b in s))
w=[(x['bits'],math.exp(math.log(x['num']/1e9)/(4 if x['kind']=='h' else 2)-law.excess(x['kind'],x['p'],x['q'],x['r'],c0))) for x in R if x['Z']<.25]
for lo,hi in ((17,19),(20,22),(23,31)): z=[b for a,b in w if lo<=a<=hi]; print('   SPREAD',lo,hi,len(z),'threads: standard deviation of the estimates of W %.6f'%np.std(z))
for k,B in (('c',33),('h',33)):
    x,t=min((law.excess(k,*t,.4925),t) for t in law.threads(k,B)); print('   33 BITS',k,t,'the rule says %.6f'%(1.50745*math.exp(x)))
h=min(law.excess('h',*t,.4925) for t in law.threads('h',max(x['bits'] for x in R if x['kind']=='h')))/2; B=31
while min(law.excess('h',*t,.4925) for t in law.threads('h',B))>h: B+=2
print('   HALF of the excess of the last thread for ordinary ice needs',B,'bits')
P=json.load(open('predictions.json'))
for x in P['pred']:
    for t,w in zip(x['threads'],x['W']):
        y=by.get((x['kind'],*t)); 
        if y: print('   PREDICTED',x['kind'],x['bits'],*t,'%.6f'%w,'computed afterwards','%.6f'%y['W'])
