# Evaluation of the Monte Carlo windows (output files of windows.c).  Ordinary numbers.
# usage: python3 evaluate_windows.py            reads mc64.txt and mc96.txt in the folder of this program, prints the table, writes windows_table.json
# For every window size L (tent of half side L, so the support has the side 2L) the files contain, for 16 blocks of states, sums of powers of
# H = energy in the window and of M^2 = (spin in the window)^2, and a histogram of H.  Errors: jackknife over the blocks.
import json, os
import numpy as np
here=os.path.dirname(os.path.abspath(__file__))
def load(name):
    blocks=[]
    for line in open(os.path.join(here,name)):
        t=line.split()
        if t[0]=='B': cur={'n':int(t[2]),'M':{},'H':{}}; blocks.append(cur)
        elif t[0]=='M': cur['M'][int(t[1])]=np.array([float(x) for x in t[2:]])
        elif t[0]=='H': cur['H'][int(t[1])]=(float(t[2]),[(int(a),float(b)) for a,b in (x.split(':') for x in t[3:])])
    return [b for b in blocks if b['n']>0]
def numbers(blocks,L):
    A=sum(b['M'][L] for b in blocks); n=A[0]; m=A[1]/n; V=A[2]/n-m*m; q=A[3]/n; q2=A[4]/n; qh=A[5]/n-q*m      # q = <M^2>, q2 = <M^4>
    width=blocks[0]['H'][L][0]; h={}
    for b in blocks:
        for k,c in b['H'][L][1]: h[k]=h.get(k,0)+c
    k=np.array(sorted(h)); p=np.array([h[i] for i in k]); p=p/p.sum(); x=k*width; x=x-p@x; z=x/np.sqrt(p@x**2)          # H - mean, in units of its size
    def tilt(tau):                                                                                                 # heating by t = tau/sqrt(V)
        w=p*np.exp(-tau*z); w/=w.sum(); a=w@z; v=w@(z-a)**2; return v,(w@(z-a)**3)/v**1.5
    lo,hi=0.1,6.0                                                                                                  # tau_L: log <exp(-tau z)> = 1
    for _ in range(60):
        mid=(lo+hi)/2
        if np.log(p@np.exp(-mid*z))<1: lo=mid
        else: hi=mid
    return np.array([V/L**3,tilt(0)[1],1/lo,tilt(1.0)[0],min(tilt(t)[1] for t in np.arange(0,2.01,0.25)),qh/np.sqrt((q2-q*q)*V),qh/q/np.sqrt(2*V)])
names=['V/L^3','skewness','N_L/sqrt(V)','Var_t/V at t=1/sqrt(V)','smallest skewness for t<=2/sqrt(V)','correlation of M^2 and H','slope/sqrt(2V)']
out={}
for f in ('mc64.txt','mc96.txt'):
    B=load(f); out[f]={'states':sum(b['n'] for b in B),'blocks':len(B),'windows':{}}
    print(f,'states',out[f]['states'],'blocks',len(B),'states per block',min(b['n'] for b in B),'to',max(b['n'] for b in B))
    for L in sorted(B[0]['M']):
        a=numbers(B,L); J=np.array([numbers(B[:i]+B[i+1:],L) for i in range(len(B))]); e=np.sqrt((len(B)-1)/len(B)*((J-J.mean(0))**2).sum(0))
        out[f]['windows'][L]={k:[float(x),float(y)] for k,x,y in zip(names,a,e)}
        print('  L=%-2d '%L+'  '.join('%s %.4f(%.4f)'%(k,x,y) for k,x,y in zip(names,a,e)))
json.dump(out,open(os.path.join(here,'windows_table.json'),'w'),indent=1)
