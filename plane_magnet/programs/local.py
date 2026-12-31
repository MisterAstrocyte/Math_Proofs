"""local.py (exact fractions): the borders of the norms near the magnet (h_sigma,h_eps,c)=(1/16,1/2,1/2).
Claims: near this point a negative norm appears exactly if
 (1) c<1/2 (vacuum, level 6);  (2) c>1/2 (vacuum, level 12);  (3) c < f(h_sigma), f(h)=2h(5-8h)/(2h+1) (sigma, level 2);  (4) h_sigma < (1-c)/8 = h_22 (sigma, level 4);
 (5) c < f(h_eps) (epsilon, level 2);  (6) h_eps > h_13(c) (epsilon, level 3).   Here m real, c=1-6/(m(m+1)), h_13=(m-1)/(m+1)."""
import os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from flint import fmpq,fmpq_poly,fmpq_mat
from gram import Module,X,zero
from check_formulas import signs,at
f=lambda h: 2*h*(5-8*h)/(2*h+1)
def neg(c,h,N): P=Module(fmpq_poly([c]),X,False); B,G=P.gram(N); return signs(at(G,h))[1]
M=Module(X,zero,True)
G6=M.gram(6)[1]; G12=M.gram(12)[1]
for c in (fmpq(49,100),fmpq(51,100)): print('c =',c,' vacuum level 6 negative squares',signs(at(G6,c))[1],' level 12',signs(at(G12,c))[1])
ok=True
for m in (fmpq(29,10),fmpq(299,100),fmpq(301,100),fmpq(31,10)):
    c=1-6/(m*(m+1)); h22=(1-c)/8; h13=(m-1)/(m+1)
    for d in (fmpq(-1,2000),fmpq(1,2000)):
        a=neg(c,h22+d,4)-0; b=neg(c,h22+d,2); e3=neg(c,h13+d,3); e2=neg(c,h13+d,2)
        ok&=(a>0)==(d<0 or c<f(h22+d)); ok&=(b>0)==(c<f(h22+d)); ok&=(e3>0)==(d>0 or c<f(h13+d)); ok&=(e2>0)==(c<f(h13+d))
        print('m',m,'d',d,'| sigma: level 4 neg',a,' level 2 neg',b,'(c-f>0:',c>f(h22+d),') | epsilon: level 3 neg',e3,' level 2 neg',e2,'(c-f>0:',c>f(h13+d),')')
print('claims agree with the signs at all test points:',ok)
# slopes at the magnet, in s=2h_sigma, e=2h_eps
print("f'(1/16)/2 =",(f(fmpq(1,16)+fmpq(1,10**9))-f(fmpq(1,16)-fmpq(1,10**9)))*10**9/4,' f\'(1/2)/2 ~',float(((f(fmpq(1,2)+fmpq(1,10**9))-f(fmpq(1,2)-fmpq(1,10**9)))*10**9/4).p)/float(((f(fmpq(1,2)+fmpq(1,10**9))-f(fmpq(1,2)-fmpq(1,10**9)))*10**9/4).q))
