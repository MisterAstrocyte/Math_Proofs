"""Computes runs.json: upper limits for W from ice.c, every one tested in whole numbers.   python3 runs.py small    (up to 25 bits, about five minutes)
python3 runs.py even    makes even.json.   python3 runs.py kind p q r    adds one thread;  the threads with 29 and 31 bits are the first ones of predictions.json, chosen by the law of law.py before they ran."""
import subprocess,math,time,json,sys,law
def ice(k,p,q,r,tol):
    o=subprocess.run(['./ice',k,str(p),str(q),str(r),'3000',str(tol)],capture_output=True,text=True).stdout.split(); assert o[-1]=='proved',o
    return dict(kind=k,p=p,q=q,r=r,bits=int(o[0]),steps=int(o[1]),num=int(o[2]),W=float(o[4]))
def add(k,t,tol,s):
    d=ice(k,*t,tol); d['Z'],d['A']=law.Z_A(k,*t); R=json.load(open('runs.json')) if s else []
    R=[x for x in R if (x['kind'],x['p'],x['q'],x['r'])!=(k,*t)]+[d]; json.dump(R,open('runs.json','w'),indent=0); print(k,d['bits'],t,'%.9f'%d['W'],d['num'],d['steps'],'%.0f s'%(time.time()-T0),flush=True)
T0=time.time(); subprocess.run('gcc -O3 -march=native -fopenmp -w ice.c -o ice -lm',shell=True,check=True)
if sys.argv[1]=='even':          # the constant c of the rule, from the blocks with flux 0, 1 and 2 of threads with an even number of bits
    subprocess.run('gcc -O3 -march=native -fopenmp -w sectors.c -o sectors -lm',shell=True,check=True); E=[]
    for k,L in (('c',[(3,4,15),(3,4,17),(4,5,17),(6,7,17),(3,4,19),(4,5,19),(4,5,21)]),('h',[(3,7,2),(1,7,4),(1,8,4),(3,8,4),(3,10,2),(1,9,4)])):
        for t in L:
            o=subprocess.run(['./sectors',k,*map(str,t),'900'],capture_output=True,text=True).stdout.split(); e={float(a):float(b) for a,b in zip(o[1::2],o[2::2])}; Z,A=law.Z_A(k,*t)
            E.append(dict(kind=k,bits=int(o[0]),p=t[0],q=t[1],r=t[2],Z=Z,A=A,lnW=e[0],c1=(e[0]-e[1])*A*A,c2=(e[0]-e[2])*A*A/4)); print(k,t,E[-1]['c1'],E[-1]['c2'],flush=True)
    json.dump(E,open('even.json','w'),indent=0)
elif sys.argv[1]=='small':
    for B,m in ((17,99),(19,99),(20,8),(21,12),(22,8),(23,6),(25,3)):
        for k in 'hc':
            for t in sorted(law.threads(k,B),key=lambda t:law.Z_A(k,*t)[0])[:m]: add(k,t,1e-7,1)
else: add(sys.argv[1],tuple(map(int,sys.argv[2:5])),1e-6,1)
