from fractions import*
from itertools import*
a=Fraction(1,5);b=Fraction(1,4)
def m(t,n,f):
 V=[*product(range(n),repeat=3)];z=u=0
 for s in product((-1,1),repeat=n**3):
  s=dict(zip(V,s));w=1
  for x,y in combinations(V,2):
   if sum(abs(i-j)for i,j in zip(x,y))==1:w*=1+t*s[x]*s[y]
  z+=w;u+=w*f(s)
 return u/z
while 1:
 print(a,b);p=(a+a+b)/3;q=(a+b+b)/3
 for n in count(1):
  W=lambda s:s[(n//2,)*3]*sum(v*sum((i<1)+(i>n-2)for i in x)for x,v in s.items())
  if p*m(p,n,W)<1:a=p;break
  C=lambda r:lambda s:sum(v for x,v in s.items()if r<=min(x)and max(x)<n-r)**2
  if any(m(q,n,C(r))>3*(n-2*r)**5 for r in range((n+1)//2)):b=q;break
