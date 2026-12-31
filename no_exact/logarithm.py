# Section 8 of "Is there no exact number of the critical Ising magnet?": the numbers behind the expected logarithm at the edge.
# Start in this folder: python3 logarithm.py      (20 seconds; high precision, but no error bounds: this is no part of a proof)
import mpmath as mp
mp.mp.dps = 120
N = 170

# 1. the critical correlations G(m,n) of one plane and the weights w(m,n) of the energy in the product of two spins
Gd = [mp.mpf(1)]; ratio = 2/mp.pi
for n in range(1, N+2):
    if n > 1: ratio /= 1-mp.mpf(1)/(4*(n-1)**2)
    Gd.append(Gd[-1]*ratio)                                  # G(n,n): product formula of the exact solution
G, w = {}, {}
at = lambda T, m, n: T[min(abs(m), abs(n)), max(abs(m), abs(n))]
for n in range(N+1): G[n, n] = Gd[n]; w[n, n] = mp.pi/mp.sqrt(2)*n*Gd[n]
G[0, 1] = 1/mp.sqrt(2)
for n in range(1, N): G[n, n+1] = G[n, n]**2/G[n-1, n]
for n in range(0, N): w[n, n+1] = (G[n, n]*w[n+1, n+1]+w[n, n]*G[n+1, n+1])/(2*G[n, n+1])
for d in range(1, N):
    for m in range(0, N-d):
        n = m+d
        G[m, n+1] = (2*G[m, n]**2-at(G, m-1, n)*at(G, m+1, n))/at(G, m, n-1)
        w[m, n+1] = (at(G, m-1, n)*at(w, m+1, n)+at(w, m-1, n)*at(G, m+1, n)-at(w, m, n-1)*G[m, n+1])/at(G, m, n-1)
print("1. weights w(m,n) of the energy, w(0,1) = 1")
for m, n in ((0, 1), (1, 1), (0, 2), (1, 2), (2, 2), (0, 5), (10, 20), (0, 100)):
    r = mp.sqrt(m*m+n*n); print("   w%s = %s     w/((pi/2) r G) = %s" % ((m, n), mp.nstr(w[m, n], 14), mp.nstr(w[m, n]/(mp.pi/2*r*G[m, n]), 10)))
bad = max(abs(G[m, n]*w[m+1, n+1]+w[m, n]*G[m+1, n+1]-at(G, m, n+1)*at(w, m+1, n)-at(w, m, n+1)*at(G, m+1, n)) for m in range(60) for n in range(m, 60))
print("   the third relation holds up to", mp.nstr(bad, 3))

# 2. test of w(n,n) = (pi/sqrt 2) n G(n,n): the part delta ln(delta) of the exact determinants for k = 1 - delta
def coeff(n, k):
    "coefficient of z^n of ((1-kz)/(1-k/z))^(1/2)"
    if n >= 0: return mp.rf(-mp.mpf(1)/2, n)/mp.factorial(n)*k**n*mp.hyp2f1(mp.mpf(1)/2, n-mp.mpf(1)/2, n+1, k*k)
    n = -n; return mp.rf(mp.mpf(1)/2, n)/mp.factorial(n)*k**n*mp.hyp2f1(-mp.mpf(1)/2, n+mp.mpf(1)/2, n+1, k*k)
def det(n, k):
    a = {j: coeff(j, k) for j in range(-n-1, n+2)}
    return (-1)**n*mp.det(mp.matrix(n, n)+mp.matrix([[a[i-j+1] for j in range(n)] for i in range(n)]))
print("2. the same weights from determinants close to the critical point (ratio must be 1)")
d1, d2 = mp.mpf(10)**-30, mp.mpf(10)**-40
s = {n: ((det(n, 1-d1)-Gd[n])/d1-(det(n, 1-d2)-Gd[n])/d2)/(mp.log(d1)-mp.log(d2)) for n in range(1, 7)}
for n in range(1, 7): print("   n = %d: %s" % (n, mp.nstr(s[n]/s[1]*w[1, 1]/w[n, n], 15)))

# 3. the finite part of the sum of w^2 over all lattice vectors, with two different smooth cuts
pts = [(m*m+n*n, w[m, n]**2*(4 if m in (0, n) else 8)) for (m, n) in w if 0 < m*m+n*n <= (N-2)**2]
def finite(J, power):
    ex = [mp.mpf(7)/2-2*j for j in range(J)]+[-power*mp.mpf(k) for k in range(J)]          # powers of the cut L
    Ls = [mp.mpf(4)+mp.mpf(12)*i/(len(ex)-1) for i in range(len(ex))]
    A = mp.matrix(len(ex), len(ex)); b = mp.matrix(len(ex), 1)
    for i, L in enumerate(Ls):
        b[i] = mp.fsum(c*mp.exp(-(mp.mpf(r2)/L**2)**(power//2)) for r2, c in pts)
        for j, e in enumerate(ex): A[i, j] = L**e
    x = mp.lu_solve(A, b); return x[0], x[J]
print("3. finite part a of the sum of w^2")
for J, power in ((6, 2), (8, 2), (10, 2), (8, 4), (10, 4)):
    lead, a = finite(J, power); print("   cut exp(-(r/L)^%d), %2d terms: a = %s" % (power, J, mp.nstr(a, 14)))
a = finite(10, 2)[1]; b = 52*a/(49*mp.pi)
print("4. K_* - K_c(u) = A u^(4/7) (1 + ... + b u^2 ln u + ...) with b = 52 a/(49 pi) =", mp.nstr(b, 12))
for u in (0.01, 0.1): print("   size of the logarithmic term for u = %g: %s" % (u, mp.nstr(b*u*u*mp.log(u), 4)))

# 5. test of the exponents: two planes with a four-spin coupling k4 are the exactly solved Ashkin-Teller model
print("5. 1/nu of two planes coupled by k4 (Ashkin-Teller, exact) against 1 + (4/pi) k4")
for k4 in (mp.mpf("1e-3"), mp.mpf("1e-6")):
    y = 2/mp.pi*mp.acos((mp.exp(4*k4)-1)/2); exact = (3-2*y)/(2-y)
    print("   k4 = %s: (1/nu - 1)/k4 = %s,  4/pi = %s" % (mp.nstr(k4, 3), mp.nstr((exact-1)/k4, 10), mp.nstr(4/mp.pi, 10)))
