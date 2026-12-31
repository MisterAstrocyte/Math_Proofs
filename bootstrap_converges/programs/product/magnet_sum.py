"""magnet_sum.py product_ends.json space12.pkl     the crossing equation of the magnet itself, seen by the functionals of the ends
Each end in space has a functional that excludes it.  Applied to the crossing equation of the magnet at the magnet's own size of sigma it must give zero:
      sum over all fields of strength x functional  =  - functional on the identity.
Here only the 41 fields go in whose sizes and strengths are published (D. Simmons-Duffin, JHEP 03 (2017) 086, tables 2 to 7); the printed quotient is - sum / identity."""
import os, sys, json, math, numpy as np
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import pf2
def rows(t): return [tuple(float(x) for x in r.split()) for r in t.strip().split('\n')]
# spin, size, error, strength f, error
SS0=rows('''2 3 0 0.32613776 0.00000045
4 5.022665 0.000028 0.069076 0.000043
6 7.028488 0.000016 0.0157416 0.0000041
8 9.031023 0.000030 0.0036850 0.0000054
10 11.0324141 0.0000099 0.00087562 0.00000013
12 13.033286 0.000012 0.000209920 0.000000037
14 15.033838 0.000015 0.000050650 0.000000099
16 17.034258 0.000034 0.000012280 0.000000018
18 19.034564 0.000012 2.98935e-6 0.00046e-6
20 21.0347884 0.0000084 7.2954e-7 0.0010e-7
22 23.034983 0.000011 1.78412e-7 0.00027e-7
24 25.035122 0.000011 4.37261e-8 0.00060e-8
26 27.035249 0.000011 1.07287e-8 0.00018e-8
28 29.035344 0.000019 2.6409e-9 0.0019e-9
30 31.035452 0.000016 6.447e-10 0.024e-10
32 33.035473 0.000028 1.640e-10 0.025e-10''')
SS1=rows('''2 5.50915 0.00044 0.0105745 0.0000042
4 7.38568 0.00028 0.00237745 0.00000044
6 9.32032 0.00034 0.00055657 0.00000042
8 11.2751 0.0024 0.00013251 0.00000091
10 13.2410 0.0010 0.00003234 0.00000015
12 15.2301 0.0064 7.64e-6 0.14e-6
14 17.1944 0.0055 1.930e-6 0.046e-6
16 19.1950 0.0062 4.568e-7 0.072e-7
18 21.1720 0.0023 1.153e-7 0.027e-7
20 23.167 0.010 2.74e-8 0.11e-8''')
EE0=rows('''4 6.42065 0.00064 0.0019552 0.0000012
6 8.4957 0.0075 0.000472 0.000049
8 10.562 0.012 0.0001084 0.0000069
10 12.5659 0.0057 0.00002598 0.00000039
12 14.633 0.021 6.10e-6 0.33e-6
14 16.6174 0.0075 1.417e-6 0.034e-6
16 18.678 0.024 3.547e-7 0.059e-7
18 20.654 0.022 7.99e-8 0.90e-8''')
REST=rows('''2 7.0758 0.0058 0.0004773 0.0000062
4 8.9410 0.0099 0.0001173 0.0000021
6 10.975 0.013 0.00002437 0.00000059''')
HEAD=rows('''0 1.412625 0.000010 1.0518537 0.0000041
0 3.82968 0.00023 0.053012 0.000055
0 6.8956 0.0043 0.0007338 0.0000031
0 7.2535 0.0051 0.000162 0.000012''')
FIELDS=HEAD+SS0+SS1+EE0+REST
def nm(l): return math.exp(math.lgamma(l+1)-math.lgamma(l+.5)+math.lgamma(.5))/2                     # quotient of the two normalisations of a block, l!/(2 (1/2)_l)
d=json.load(open(sys.argv[1])); s=d['magnet_space']; F=pf2.Fun(sys.argv[2])
print(len(FIELDS),'fields')
for r in d['ends']:
    if r['dimension']!=3: continue
    F.cut(r['M']); al=np.array(r['functional']); T=F.at(s); one=float(pf2.one(F,T)@al); q=[]
    for l,D,e,f,ef in FIELDS: l=int(l); D=D if abs(D-l-1)<1e-8 else D+1e-10; q.append((f*f*nm(l)*4.**D*math.sin(math.pi*(D-2*s)/2)**2*float(pf2.col3c(F,T,[D],[l])[0]@al)/-one,l,D))
    print('%3d tests, gap %g:  - sum / identity = %.5f   largest terms'%(r['N'],r['gap'],sum(x[0] for x in q)),' '.join('(%d, %.3f) %.4f'%(l,D,x) for x,l,D in sorted(q,key=lambda x:-abs(x[0]))[:5]))
