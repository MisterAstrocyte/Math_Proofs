# Are all zeros of E prod cosh(h n_i) at imaginary fields?  python3 zeros.py > zeros_out.txt   (only the standard library, about one minute)
# Complete graph with n atoms, bonds open with p = lam/n, weight q^(number of clusters). With z = exp(2h) and random signs the function is a polynomial of
# degree n in z with real coefficients that read the same backwards. On the circle z = exp(i t) it is, up to a phase, the real sum  sum_j P_j cos((n/2 - j) t).
# Every change of its sign for 0 < t < pi is one pair of zeros on the circle. If there are n/2 changes, all zeros are on the circle. Numbers with 70 digits.
from decimal import Decimal as D, getcontext
from math import comb
getcontext().prec = 80

def pi():
    # Machin
    def atan(x):
        s = t = D(1)/x; k = 1; x2 = x*x
        while abs(t) > D(10)**-85: t = -t/x2; k += 2; s += t/k
        return s
    return 4*(4*atan(D(5)) - atan(D(239)))
PI = pi()
def cos(x):
    s = t = D(1); k = 0
    while abs(t) > D(10)**-82: k += 2; t = -t*x*x/(k*(k-1)); s += t
    return s
def conn(n, p):
    c = [D(0)]*(n+1); c[1] = D(1); r = 1-p
    for m in range(2, n+1): c[m] = sum(comb(m-2, k-1)*r**(k*(m-1-k))*(1-r**k)*c[k]*c[m-k] for k in range(1, m))
    return c
def poly(n, p, q):
    r = 1-p; c = conn(n, p); Z = [[D(1)]]
    for m in range(1, n+1):
        P = [D(0)]*(m+1)
        for k in range(1, m+1):
            w = comb(m-1, k-1)*r**(k*(m-k))*c[k]*q/2
            for j, a in enumerate(Z[m-k]): b = w*a; P[j] += b; P[j+k] += b
        Z.append(P)
    return Z[n]
def changes(P, G):
    n = len(P)-1; tab = [cos(PI*j/(2*G)) for j in range(G+1)]                     # cos(pi j / 2G), first quarter
    def c(j):
        j %= 4*G
        if j > 2*G: j = 4*G-j
        return tab[j] if j <= G else -tab[2*G-j]
    last = None; ch = 0
    for t in range(G):
        s = sum(P[j]*(2 if 2*j != n else 1)*c(t*(n-2*j)) for j in range(n//2+1)); sg = s > 0
        if last is not None and sg != last: ch += 1
        last = sg
    return ch
for n, q, lams in ((20, 1, ('0.5', '1', '1.5', '2.5')), (40, 1, ('0.7', '1', '1.4')), (60, 1, ('0.8', '1.1')), (100, 1, ('0.85', '1', '1.2')), (150, 1, ('0.9', '1.05')), (20, 3, ('1.5', '2.3', '2.7')), (60, 4, ('2.8', '3.0'))):
    for l in lams:
        print(f'n = {n}, q = {q}, lambda = {l:>3s}: {changes(poly(n, D(l)/n, q), 30*n)} of {n//2} pairs of zeros found on the circle', flush=True)
# the same with a grid that is ten times finer, for the case in which pairs are missing
print(f'n = 60, q = 4, lambda = 3.0, finer grid: {changes(poly(60, D(3)/60, 4), 300*60)} of 30')
