"""python3 new_control.py file.json [how many]     tests of the new strict check
 1. an exact solution that anybody can write down, the generalized free field: sizes 2 ds+2 n+l, known strengths.  Field 1 plus all its fields (partial sums from the new tables) must give zero, up to the layers beyond the table;
    the only fields with a negative value must be those that the assumption forbids: spin 2 at 2 ds+2 (and at 2 ds+4 if the gap is larger than that), spin 4 at 2 ds+4 if (F) is used, and spin 0 at 2 ds if the certificate allows no field there.
 2. random cells of the new tables against the old builder (rb.cell): the balls have to overlap; and at the left end of a cell, where the rest of the Taylor series is largest,
    polynomial plus ball has to overlap with the sum of the layers itself.
 3. wrong inputs must be refused: the range moved onto the magnet, the sign turned, one coefficient doubled, the gap behind T lowered (to 4, or from 4 to 3.5), and (if (F) is used) (F) left out"""
import sys, os, random; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from verify_new import *
from one_control import gff, norm
from rb import cell
from fast import fcell, gmat
def values(C,a0,a1,d0,h,u):
    ds=d0+h*u; al=[x+arb(u)*y for x,y in zip(a0,a1 or [arb(0)]*len(a0))]; M,odd,ix=fmap(C.L,arb(ds)); be=[sum((M[r][i]*al[r] for r in range(len(odd)) if type(M[r][i]) is not int),arb(0)) for i in range(len(ix))]; V=C.C*arb_mat([[x] for x in be]); one=sum((a*b for a,b in zip(gterm(C.L,C.G,arb(0),arb(0)),be)),arb(0)); return ds,V,one
def hval(C,V,l,D):
    F=float(D.mid()); c=[i for i in range(len(C.cells)) if C.cl[i]==l and C.ca[i]<C.cb[i] and C.ca[i]<=F<C.cb[i]][0]; x=D-arb((C.cells[c][1]+C.cells[c][2])/2); t=arb(0)
    for j in reversed(range(C.K+1)): t=t*x+V[C.off[c]+j,0]
    return t*(-D*arb(2).log()).exp()*(arb(norm(l)) if l else 1)
if __name__=='__main__':
    d=json.load(open(sys.argv[1])); m=int(sys.argv[2]) if len(sys.argv)>2 else 6; rnd=random.Random(11); C={}; f=lambda x: float(x.mid()); worst=0.; other=0
    for z in rnd.sample(d['cert'],min(m,len(d['cert']))):
        L=z['L']; c=checker(C,L); a0,a1=load(z); ctx.prec=KT[L][2]; g4=dec2f(z['g4']); g2=fl(dec2f(z['g2'])); u=fmpq(rnd.randint(-1000,1000),1000); ds,V,one=values(c,a0,a1,dec2f(z['d0']),dec2f(z['h']),u); pos=arb(0); forb=arb(0); eb=[fl(dec2f(v)) for v in z['eb']] if z.get('eb') else None; hu=fl(dec2f(z['h'])*u)
        for l in range(0,c.ES,2):
            n=0
            while 2*fl(ds)+2*n+l<c.ES-1:
                D=2*fl(ds)+2*n+l; t=gff(arb(ds),n,l)*hval(c,V,l,2*arb(ds)+2*n+l)
                if (l==2 and D<g2) or (l==4 and D<fl(g4)) or (eb and l==0 and D<3 and not eb[0]+eb[1]*hu<=D<=eb[2]+eb[3]*hu): forb+=t
                else:
                    pos+=t; other+=not t>0
                n+=1
        s=f(one+pos+forb)/f(one+pos); worst=max(worst,abs(s)); print('  ds %.7f (%d equations)  field 1 %+.3e  forbidden fields %+.6f  all other fields %+.6f  sum %+.1e'%(fl(ds),{19:55,23:78,27:105}[L],f(one)/f(one+pos),f(forb)/f(one+pos),f(pos)/f(one+pos),s),flush=True)
    print('generalized free field: largest |sum| %.1e of the positive part; other fields that are not positive: %d'%(worst,other))
    for L in sorted(C):
        ctx.prec=260; ctx.cap=80; G=Poly2(L//2); Gm=arb_mat([[arb(x) for x in r] for r in gmat(L)]); ok=0; nn=0; dmax=0.
        for c in rnd.sample([i for i in range(len(C[L].cells)) if C[L].ca[i]<C[L].cb[i]],10):
            l,lo,hi=C[L].cells[c]; K=C[L].K; old=cell(L,l,lo,hi,C[L].ES,6,G); o=C[L].off[c]; n=len(C[L].ix); nn+=1; ok+=all(old[i][q].overlaps(C[L].C[o+q,i]) for i in range(n) for q in range(6)); dmax=max(dmax,max(float((old[i][q].mid()-C[L].C[o+q,i].mid()).abs_upper())/float(old[i][q].abs_upper()+arb(1e-300)) for i in range(n) for q in range(6)))
        end=0; big=0.
        for c in rnd.sample([i for i in range(len(C[L].cells)) if C[L].ca[i]<C[L].cb[i]],25):
            l,lo,hi=C[L].cells[c]; K=C[L].K; o=C[L].off[c]; n=len(C[L].ix); x=-arb((hi-lo)/2); one=fcell(L,l,lo,lo,C[L].ES,1,Gm) if not (l==0 and hi<=1) else None
            if one is None: end+=1; continue
            v=[]
            for i in range(n):
                t=arb(0)
                for q in reversed(range(K+1)): t=t*x+C[L].C[o+q,i]
                v.append(t.overlaps(one[i][0])); big=max(big,float(t.rad())/float(one[i][0].abs_upper()))
            end+=all(v)
        print('%d equations: %d of %d random cells agree with the old builder, largest relative difference %.1e; at the left end %d of 25 cells agree with the direct sum (largest relative radius %.1e)'%({19:55,23:78,27:105}[L],ok,nn,dmax,end,big),flush=True)
    r=[0]*5; cnt=0
    for z in d['cert']:
        L=z['L']; c=checker(C,L); a0,a1=load(z); ctx.prec=KT[L][2]; d0,h=dec2f(z['d0']),dec2f(z['h']); c.G2,c.G4,c.G0=(dec2f(z[k]) for k in ('g2','g4','g0')); c.eb=tuple(dec2f(v) for v in z['eb']) if z.get('eb') else None; cnt+=1
        eb=c.eb
        if eb: c.eb=(min(eb[0],fmpq(1412,1000)),eb[1],max(eb[2],fmpq(14132,10000)),eb[3])       # the range of the light field without spin has to contain the magnet, too
        r[0]+=not c.check(a0,a1,fmpq(518149,10**6),h); c.eb=eb; r[1]+=not c.check([-x for x in a0],[-x for x in a1] if a1 else None,d0,h); b=list(a0); j=rnd.randrange(len(b)); b[j]=b[j]*2; r[2]+=not c.check(b,a1,d0,h); g=c.G2; c.G2=fmpq(4) if g>fmpq(9,2) else fmpq(7,2); r[3]+=not c.check(a0,a1,d0,h); c.G2=g
        if c.G4>5: c.G4=fmpq(5); r[4]+=not c.check(a0,a1,d0,h)
    print('refused, of %d: range moved onto the magnet %d;  sign turned %d;  one coefficient doubled %d;  gap behind T lowered (to 4, or from 4 to 3.5): %d;  (F) left out: %s'%(cnt,r[0],r[1],r[2],r[3],r[4] if any(dec2f(z['g4'])>5 for z in d['cert']) else 'not used'))
