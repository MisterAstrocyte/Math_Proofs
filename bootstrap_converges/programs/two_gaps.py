"""Two rough gaps against each other: the ends for gap a and gap b with the same number of equations.
If both have the same limit and their distances to it shrink in step, the points (end for b, end for a) lie on a straight line that meets the diagonal at the limit."""
import json, os
HERE=os.path.dirname(os.path.abspath(__file__)); MS,ME=.5181488,1.412625; R={}
for r in json.load(open(os.path.join(HERE,'..','data','ends.json')))['ends']:
    if r.get('fields'): R[round(r['gap'],3),r['N']]=dict(r,g=r['gap'])
mid=lambda r:(r['lo']+r['hi'])/2; hw=lambda r:(r['hi']-r['lo'])/2
def sizes(r):
    F=r['fields']; s0=[d for s,d,p in F if s==0]; cut=(r['g']+5.5)/2; s2=[(d,p) for s,d,p in F if s==2 and d>cut]; s4=[(d,p) for s,d,p in F if s==4 and d<5.4]; ex=sum(p for s,d,p in F if s==2 and 3.01<d<=cut)
    return dict(sigma=mid(r),eps=s0[0],eps2=s0[1],T2=s2[0][0],four=sum(d*p for d,p in s4)/sum(p for d,p in s4),extra=ex)
def cross(a0,a1,b0,b1): r=(a1-a0)/(b1-b0); return (a1-r*b1)/(1-r),r
for a,b in ((4.,5.),(4.,4.5),(4.5,5.)):
    N=sorted(n for g,n in R if g==a and (b,n) in R); print('gaps %g and %g: equations'%(a,b),N)
    for n in N: A,B=R[a,n],R[b,n]; print('   %3d  %.7f +- %.0e   %.7f +- %.0e   distances from the magnet %.6f %.6f ratio %.3f'%(n,mid(A),hw(A),mid(B),hw(B),mid(A)-MS,mid(B)-MS,(mid(A)-MS)/(mid(B)-MS)))
    for n0,n1 in zip(N,N[1:]):
        A0,A1,B0,B1=R[a,n0],R[a,n1],R[b,n0],R[b,n1]; s,r=cross(mid(A0),mid(A1),mid(B0),mid(B1)); v=[cross(mid(A0)+i*hw(A0),mid(A1)+j*hw(A1),mid(B0)+k*hw(B0),mid(B1)+l*hw(B1))[0] for i in (-1,1) for j in (-1,1) for k in (-1,1) for l in (-1,1)]
        x={q:[sizes(y)[q] for y in (A0,A1,B0,B1)] for q in ('eps','eps2','T2','four')}; print('   line through %d and %d: slope %.3f, meets the diagonal at %.7f (%.7f..%.7f), minus magnet %+.1e'%(n0,n1,r,s,min(v),max(v),s-MS),' '.join('%s %.4f'%(q,cross(*x[q])[0]) for q in x))
print('the fading field: line through (strength of the extra spin 2 field, end) for two numbers of equations, read off at strength 0')
def fade(name,rows,low,top):
    P=[(r['N'],sum(p for s,d,p in r['fields'] if s==2 and low<d<=(r['g']+top)/2),mid(r)) for r in rows]
    for (n,x,y),(m,u,v) in zip(P,P[1:]): print('   %s, gap %g, %d and %d equations: strengths %.2e and %.2e, end at strength 0: %.6f'%(name,rows[0]['g'],n,m,x,u,y-x*(v-y)/(u-x)))
F=json.load(open(os.path.join(HERE,'..','data','flat.json')))
for g in (4.,5.): fade('space',[R[g,N] for N in (21,36,55,78,105,136)],3.01,5.5)
for g in (4.,5.): fade('plane',sorted((r for r in F if r['g']==g),key=lambda r:r['N']),2.01,6.)
