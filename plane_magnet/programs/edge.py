"""edge.py (ordinary numbers): line, one correlator, allowed fields: one at exactly 2 and all others >= 4.  For which s do the first N equations have a solution?  distance = min over strengths >= 0 of |unit + sum P V| (scaled); 0 = passes."""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, lpc
from scipy.optimize import nnls
def test(s,L,gap=4.,e=2.):
    D=[e]; x=gap
    while x<60: D.append(x); x+=.004+.02*(x-gap) if x<30 else .05*x
    D=np.array(D+[80.,120.,200.,400.,1000.,3000.]); m=np.arange(1,L+1,2)
    V=lpc.phi(D,2*s,L)[:,m]; u=lpc.phi(np.array([0.]),2*s,L)[0,m]; V=V/np.linalg.norm(V,axis=1)[:,None]
    U=np.linalg.qr(np.vstack([V,u]),mode='r'); Ui=np.linalg.inv(U); A=V@Ui; b=u@Ui; A=A/np.linalg.norm(A,axis=1)[:,None]; b=b/np.linalg.norm(b)
    x,r=nnls(A.T,-b,maxiter=20000); return r
if __name__=='__main__':
    for L in (11,15,19):
        print('N',(L+1)//2,' '.join('%.3f:%.1e'%(s,test(s,L)) for s in (.45,.48,.49,.495,.499,.5,.501,.505,.51,.52,.55,.6,.7,.8,.9,.95,.99,1.,1.01,1.05)),flush=True)
