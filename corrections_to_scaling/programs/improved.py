# The weight g of the state 0 (spins 1,0,-1 with the weights 1/2,g,1/2) at which the leading correction vanishes: a proved interval.
import os; os.chdir(os.path.dirname(os.path.abspath(__file__)))
import json,time
from amps import *
G0=Fr('3.068726297552424309750029337625'); B0=Fr('2.473913727197670512550505337020'); DG=Fr(1,10**16)
def main(log=print):
    t0=time.time(); D=spec.load(72); spec.fixedpoint(D,log=lambda *a:0); spec.spectrum(D,0,4,log=lambda *a:0); K=local.constants(D,log=lambda *a:0); C=Cert(D,K); s=smallnum(K)
    a=[1,0]; g1,g2=G0-DG,G0+DG; N=60; O=search.O
    f=lambda g,x,n:us(orbit(a,[1,g],x,n)[-1])[1]; q=lambda x:Fr(int(x*2**400),2**400)
    e=Fr(1,1<<110); sl=(f(G0,B0+e,N)-f(G0,B0-e,N))/(2*e); d=q(s/5/abs(sl)); bm,bp=B0-d,B0+d
    def orb(b,g,n):
        x=C.start(a,[1,g],b)
        for i in range(n): x=C.step(x)
        return x
    c={(i,j):orb(b,g,N) for i,b in ((0,bm),(1,bp)) for j,g in ((1,g1),(2,g2))}
    v,w=C.coords(C.hull(c[0,2],c[1,1])); m=[max(abs(p),abs(r)) for p,r in v]; log([fmt(x) for x in m],fmt(w),fmt(s)); assert m[0]<=s and m[1]+m[2]+w<=12*s
    lo,_=C.coords(C.hull(c[0,2],c[0,1])); hi,_=C.coords(C.hull(c[1,2],c[1,1])); assert lo[0][1]<=-s/10 and hi[0][0]>=s/10
    log('beta in',dec(bm,24),dec(bp,24),'g in',dec(g1,20),dec(g2,20),': level',N,'all in the box; |u1|,|u2|,|u3| <=',[fmt(x) for x in m],' rest <=',fmt(w))
    out={'beta':[dec(bm,24),dec(bp,24)],'g':[dec(g1,20),dec(g2,20)]}
    for g in (g1,g2):
        b=B0+(g-G0)*Fr(1,3)
        for n in (60,100,140,180,220):
            e=Fr(1,1<<int(n*0.52+30)); r=f(g,b,n); sl=(f(g,b+e,n)-r)/e; b=Fr(int((b-r/sl)*2**480),2**480)
        l,h=bracket(C,a,[1,g],b,220,s); assert bm<l and h<bp
        i=run(C,a,[1,g],l,h,N,220,s,ns=80); log(' g =',dec(g,20),' beta_c in',dec(l,40),dec(h,40),' sign of the amplitude',i['sign'],' u_2 and rest at level 80:',i['n1'],round(time.time()-t0,1)); out[dec(g,20)]=[dec(l,40),i['sign']]
    assert out[dec(g1,20)][1]==-1 and out[dec(g2,20)][1]==1
    json.dump(out,open('improved.json','w'),indent=1)
if __name__=='__main__': main()
