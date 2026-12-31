"""Numbers of the paper "Limits for the universal amplitude ratios of the Ising magnet: the solvable magnets stand at the ends".
   python3 check.py        needs numpy; about one minute.  The files e_*.txt and h*.txt are results of film.c and hist.c, dos4.txt of dos4.c."""
import numpy as np, math, itertools, glob, os
from fractions import Fraction
here = os.path.dirname(os.path.abspath(__file__)) + '/'
rng = np.random.default_rng(39)
Kc = 0.221654626
zeta3 = 1.2020569031595942

# ---------------------------------------------------------------- 1. small networks, all states
def Z(n, bonds, J):
    s = 1 - 2 * ((np.arange(2 ** n)[:, None] >> np.arange(n)) & 1)
    return np.exp(sum(k * s[:, a] * s[:, b] for (a, b), k in zip(bonds, J))).sum()
def ring(n, bonds, J, link, M, wall):
    "M layers; bonds inside a layer; link: (atom, atom of the next layer, strength); the links that close the ring get the factor wall"
    e, k = [], []
    for j in range(M):
        for (a, b), x in zip(bonds, J): e.append((a + n * j, b + n * j)); k.append(x)
        for a, b, x in link: e.append((a + n * j, b + n * ((j + 1) % M))); k.append(x * (wall if j == M - 1 else 1))
    return Z(n * M, e, k)
print('1. Rings of small layers: s_F = place of ln(Z Z_wall) between the doubled ring without (0) and with a wall (1)')
low, high = 1, 0; nets = 0
for t in range(120):
    n = int(rng.integers(1, 5)); M = int(rng.integers(1, 1 + 16 // (2 * n)))
    bonds = [(a, b) for a in range(n) for b in range(a) if rng.random() < .7]; J = rng.exponential(.5, len(bonds))
    link = [(a, b, rng.exponential(.4)) for a in range(n) for b in range(n) if a == b or rng.random() < .3]
    z, zw, d, dw = [ring(n, bonds, J, link, m, w) for m, w in ((M, 1), (M, -1), (2 * M, 1), (2 * M, -1))]
    if math.log(d / dw) < 1e-6: continue      # too small for double precision
    s = math.log(d / (z * zw)) / math.log(d / dw); low = min(low, s); high = max(high, s); nets += 1
    assert -1e-6 < s < 1 + 1e-6
print('   %d random rings: s_F between %.3f and %.6f' % (nets, low, high))
worst = 0
for t in range(18):                     # flat rings: the layer is a chain, neighbouring layers joined without crossings
    n = int(rng.integers(2, 5)); M = int(rng.integers(1, 1 + 16 // (2 * n)))
    bonds = [(a, a + 1) for a in range(n - 1)]; J = rng.normal(0, .7, n - 1)
    link = [(a, a, rng.normal(0, .7)) for a in range(n)] + [(a, a + 1, rng.normal(0, .7)) for a in range(n - 1) if rng.random() < .7]
    z, zw, dw = ring(n, bonds, J, link, M, 1), ring(n, bonds, J, link, M, -1), ring(n, bonds, J, link, 2 * M, -1)
    worst = max(worst, abs(math.log(z * zw / dw)))
print('   18 random flat rings, strengths of both signs: |ln(Z Z_wall / Z_2M_wall)| < %.1e' % worst)
def layers(A, M, kap, wall):            # every atom sees all atoms of the next layer: sum over the magnetizations of the layers
    m = np.arange(-A, A + 1, 2.); w = np.array([math.comb(A, i) for i in range(A + 1)], float); w /= w.sum()
    T = np.sqrt(w)[:, None] * np.exp(kap / A * np.outer(m, m)) * np.sqrt(w)[None]
    P = np.linalg.matrix_power(T, M); return np.trace(P) if wall == 1 else np.trace(P[::-1])
for A in (4, 16, 64, 256):
    M, kap = 3, .35; z, zw, d, dw = layers(A, M, kap, 1), layers(A, M, kap, -1), layers(A, 2 * M, kap, 1), layers(A, 2 * M, kap, -1)
    print('   layers in which every atom sees all others, A = %3d, M = 3, kappa = 0.35: s_F = %.4f' % (A, math.log(d / (z * zw)) / math.log(d / dw)))

# ---------------------------------------------------------------- 2. films
print('2. Films at the critical point (stored results of film.c)')
def one(M):                             # F(M) and the price of a wall for free massless particles on the lattice, per area
    k = 2 * np.pi * (np.arange(400) + .5) / 400; g, wg = np.polynomial.legendre.leggauss(400); g = np.pi * (g + 1) / 2; wg = wg / 2
    g = g ** 1.0; s = 4 * np.sin(g / 2) ** 2; S = s[:, None] + s[None]; W2 = wg[:, None] * wg[None]
    u = np.exp(-M * 2 * np.arcsinh(np.sqrt(S) / 2)); return -(W2 * np.log1p(-u)).sum(), 2 * (W2 * np.arctanh(u)).sum()
def price_mass(M, m):
    g, wg = np.polynomial.legendre.leggauss(200); g = np.pi * (g + 1) / 2; wg = wg / 2; s = 4 * np.sin(g / 2) ** 2
    S = 4 * math.sinh(m / 2) ** 2 + s[:, None] + s[None]; return 2 * (wg[:, None] * wg[None] * np.arctanh(np.exp(-M * 2 * np.arcsinh(np.sqrt(S) / 2)))).sum()
panels = {1: (0, .07, 4), 2: (.07, .13, 5), 3: (.13, .17, 5), 4: (.17, .20, 5), 5: (.20, .2125, 5), 6: (.2125, Kc, 5)}
E = {}
for f in sorted(glob.glob(here + 'e_*.txt')):
    for l in open(f):
        M, L, a, K, e, de = l.split()[:6]; E.setdefault((int(M), int(a)), []).append((float(K), float(e), float(de)))
def integral(M, a, p):
    lo, hi, n = panels[p]; x, w = np.polynomial.legendre.leggauss(n); x = lo + (hi - lo) * (x + 1) / 2; w = w * (hi - lo) / 2; v = s = 0
    for xi, wi in zip(x, w):
        h = [(e, d) for K, e, d in E.get((M, a), []) if abs(K - xi) < 2e-7]
        if not h: return None
        q = sum(1 / d ** 2 for e, d in h); v += wi * sum(e / d ** 2 for e, d in h) / q; s += wi ** 2 / q
    return v, s
def price(M, first):
    v = s = 0
    for p in range(first, 7):
        x, y = integral(M, 0, p), integral(M, 1, p)
        if x is None or y is None: return None
        v += x[0] - y[0]; s += x[1] + y[1]
    return v, s
def bisect(f, a, b):
    for _ in range(60):
        m = (a + b) / 2
        if f(a) * f(m) <= 0: b = m
        else: a = m
    return (a + b) / 2
def upto(M, last): return sum(integral(M, 0, p)[0] - integral(M, 1, p)[0] for p in range(1, last + 1))
mass = {3: bisect(lambda m: math.log(price_mass(3, m) / upto(3, 2)), .1, 4), 4: bisect(lambda m: math.log(price_mass(4, m) / upto(4, 3)), .1, 4), 5: bisect(lambda m: math.log(price_mass(4, m) / upto(4, 4)), .1, 4)}
print('   masses of the particle at K = 0.13, 0.17, 0.20: %.4f %.4f %.4f' % (mass[3], mass[4], mass[5]))
RW = {}
for M, first, m in ((3, 1, None), (4, 2, 2.36), (5, 3, mass[3]), (6, 3, mass[3]), (8, 3, mass[3]), (10, 4, mass[4]), (12, 5, mass[5])):
    r = price(M, first)                 # the pieces that were simulated; below them the price for a free particle with the mass of the thinner films, uncertain by 3 per cent
    if r is None: continue
    v, s = r; start = price_mass(M, m) if m else 0; v += start; s += (.03 * start) ** 2
    W = one(M)[1]; RW[M] = (v / W, math.sqrt(s) / W); print('   M = %2d: W M^2 = %.5f(%.5f), divided by the free price: %.4f(%.4f)' % (M, v * M * M, math.sqrt(s) * M * M, *RW[M]))
# free energy per atom of the infinite magnet: exact series up to tanh(K)^46 (OEIS A001393, Arisue and Fujiwara), the rest from the known form of the coefficients
lam = [1, 0, 3, 22, 192, 2046, 24853, 329334, 4649601, 68884356, 1059830112, 16809862992, 273374177222, 4539862959852, 76744615270821, 1317316023432372, 22913901542478978, 403242080061821802, 7169757254509112094, 128654570700129670404, 2327634530912450464791, 42424918919225263486322, 778469235834728913157632, 14371906938404203811137770]
n0 = len(lam); co = [Fraction(0)] * n0
for n in range(1, n0): co[n] = Fraction(n * lam[n] - sum(k * co[k] * lam[n - k] for k in range(1, n)), n)
tc = math.tanh(Kc); al, om = 2 - 3 * .629970965, .8295 * .629970965; ex = np.array([3 - al, 3 - al + om, 4 - al, 4 - al + om]); last = np.arange(n0 - 4, n0)
cf = np.linalg.solve(last[:, None].astype(float) ** -ex, np.array([float(co[n]) * tc ** (2 * n) for n in last])); nn = np.arange(n0, 60000, dtype=float); tail = (nn[:, None] ** -ex) @ cf; rest = float((cf * 59999.5 ** (1 - ex) / (ex - 1)).sum())
def bulk(K):
    if K == 0: return math.log(2)
    t = math.tanh(K); z = (t / tc) ** 2; return math.log(2) + 3 * math.log(math.cosh(K)) + sum(float(co[n]) * t ** (2 * n) for n in range(1, n0)) + (float((tail * np.exp(nn * math.log(z))).sum()) if z < 1 - 1e-12 else float(tail.sum()) + rest)
print('   infinite magnet: %.8f per atom at K_c; coefficients of the orders 4 to 46 all positive: %s' % (bulk(Kc), all(x > 0 for x in co[2:])))
def F_mass(M, m):
    g, wg = np.polynomial.legendre.leggauss(200); g = np.pi * (g + 1) / 2; wg = wg / 2; S = 4 * math.sinh(m / 2) ** 2 + (4 * np.sin(g / 2) ** 2)[:, None] + (4 * np.sin(g / 2) ** 2)[None]
    return -(wg[:, None] * wg[None] * np.log1p(-np.exp(-M * 2 * np.arcsinh(np.sqrt(S) / 2)))).sum()
RF = {}
for M, first, m in ((3, 1, None), (4, 2, 2.36), (5, 3, mass[3]), (6, 3, mass[3]), (8, 4, mass[4]), (10, 4, mass[4]), (12, 5, mass[5])):
    q = [integral(M, 0, p) for p in range(first, 7)]
    if None in q or M not in RW: continue
    start = F_mass(M, m) if m else 0; v = start + sum(x[0] for x in q) - M * (bulk(Kc) - bulk(panels[first][0])); d = math.sqrt(sum(x[1] for x in q) + (.03 * start) ** 2)
    fr = one(M)[0]; RF[M] = (v / fr, d / fr); a, da = RF[M]; b, db = RW[M]
    print('   M = %2d: F M^2 = %.5f(%.5f), divided by the free value %.4f(%.4f); -F_wall / F = %.3f; share of fermions 4 (1 - R_F / R_W) = %.3f(%.3f)' % (M, v * M * M, d * M * M, a, da, b * one(M)[1] / v - 1, 4 * (1 - a / b), 4 * a / b * math.hypot(da / a, db / b)))
def fit(R, powers, first=3):            # weighted least squares R(M) = R0 + sum a_p M^-p
    Ms = [M for M in sorted(R) if M >= first]; X = np.array([[1.] + [M ** -p for p in powers] for M in Ms]); y = np.array([R[M][0] for M in Ms]); w = np.array([1 / R[M][1] for M in Ms])
    C = np.linalg.inv((X * w[:, None]).T @ (X * w[:, None])); c = C @ ((X * w[:, None]).T @ (y * w)); return c[0], C[0, 0] ** .5, (((X @ c - y) * w) ** 2).sum(), len(Ms) - 1 - len(powers)
for what, R in (('price of a wall', RW), ('closed film', RF)):
    for name, p, f in (('M^-2', (2,), 3), ('M^-2, M >= 5', (2,), 5), ('M^-0.83 and M^-2', (.83, 2), 3), ('M^-0.83 and M^-2, M >= 4', (.83, 2), 4)):
        print('   %s, limit for thick films with corrections %-25s: %.4f(%.4f), chi^2 %.1f for %d degrees of freedom' % ((what, name) + fit(R, p, f)))
k = {}
for l in open(here + 'size_test.txt'):
    M, L, a, K, e, de = l.split()[:6]; k[int(a), round(float(K), 6)] = (float(e), float(de))
d = [(k[a, K][0] - e, math.hypot(k[a, K][1], de)) for (M, a), v in E.items() if M == 4 for K_, e, de in v for K in [round(K_, 6)] if (a, K) in k]
print('   4 layers, 64 instead of 40 atoms per side: %d energies, chi^2 of the differences %.1f' % (len(d), sum((x / y) ** 2 for x, y in d)))
print('   free particles: 7 zeta(3) / (8 pi) = %.6f, W M^2 on the lattice for M = 200: %.6f' % (7 * zeta3 / 8 / math.pi, one(200)[1] * 200 ** 2))

# ---------------------------------------------------------------- 3. zeros
print('3. Zeros of the partition function')
P = 2 ** 61 - 1; rows = [tuple(map(int, l.split())) for l in open(here + 'dos4.txt') if l.strip()]
# Z(x) = sum g_k x^k, k = 0..192, g_k = g_(192-k), only even k: with y = x + 1/x a polynomial of degree 48 in ... solved modulo P
xs = [r[0] for r in rows]; cols = list(range(0, 97, 2)); A = [[(pow(x, k, P) + (pow(x, 192 - k, P) if k != 96 else 0)) % P for k in cols] for x in xs[:49]]; b = [r[1] % P for r in rows[:49]]
for i in range(49):
    p = next(j for j in range(i, 49) if A[j][i]); A[i], A[p] = A[p], A[i]; b[i], b[p] = b[p], b[i]; q = pow(A[i][i], P - 2, P)
    A[i] = [v * q % P for v in A[i]]; b[i] = b[i] * q % P
    for j in range(49):
        if j != i and A[j][i]:
            f = A[j][i]; A[j] = [(u - f * v) % P for u, v in zip(A[j], A[i])]; b[j] = (b[j] - f * b[i]) % P
g = {k: v for k, v in zip(cols, b)}
print('   cube of 64 atoms: the number of states is 2^64:', sum(v * (2 if k != 96 else 1) for k, v in g.items()) == 2 ** 64, '; ground states', g[0], ', one turned atom', g[6])
# Z = sum g_k e^(K (192 - 2 k)) = polynomial of degree 48 in y = 2 cosh 4 K (only even k, symmetric); the zeros in double precision, then Newton steps with exact coefficients
def poly_y():                           # w^j + w^-j as a polynomial in y = w + 1/w
    p, q = [2], [0, 1]; out = [p, q]
    for _ in range(2, 49):
        r = [0] + q; r = [u - v for u, v in itertools.zip_longest(r, p, fillvalue=0)]; p, q = q, r; out.append(r)
    return out
c = [0] * 49
for k in cols:
    j = 48 - k // 2
    if j == 0: c[0] += g[96]
    else:
        for i, v in enumerate(poly_y()[j]): c[i] += g[k] * v
def newton(y):                          # exact integers, complex number as a pair of fractions with 200 binary digits
    N = 2 ** 200; re, im = int(y.real * N), int(y.imag * N)
    for _ in range(8):
        pr = pi = dr = di = 0
        for a in reversed(c):
            dr, di = (dr * re - di * im) // N + pr, (dr * im + di * re) // N + pi
            pr, pi = (pr * re - pi * im) // N + a * N, (pr * im + pi * re) // N
        q = dr * dr + di * di; re -= (pr * dr + pi * di) * N // q; im -= (pi * dr - pr * di) * N // q
    return complex(re / N, im / N)
s0 = max(abs(v) for v in c); ys = np.array([newton(y) for y in np.roots([float(Fraction(v, s0)) for v in reversed(c)])])
zK = np.arccosh(ys / 2 + 0j) / 4; zK = np.concatenate([z + 1j * np.pi / 2 * n for z in (zK, -zK) for n in range(-2, 3)]); zK = zK[(abs(zK.imag) <= np.pi / 4 + 1e-9)]
v4 = np.tanh(zK); o = np.argsort(abs(zK - Kc)); assert len({(round(y.real, 9), round(y.imag, 9)) for y in ys}) == 48
print('   the three zeros nearest to K_c:', ', '.join('%.4f + %.4f i' % (z.real, z.imag) for z in [z for z in zK[o] if z.imag > 0][:3]))
print('   smallest |tanh K| of all zeros %.5f, tanh K_c = %.5f' % (abs(v4).min(), math.tanh(Kc)))
for L in (6, 8, 12, 16, 24):
    a = np.loadtxt(here + 'h%d.txt' % L); n, H = a[:, 0], a[:, 1]; K0 = float(open(here + 'h%d.txt' % L).readline().split()[4]); m = n - (n * H).sum() / H.sum()
    k = (.0073 + .0285j) * (6 / L) ** 1.5874
    for _ in range(60): w = H * np.exp(-2 * k * m); k += w.sum() / (2 * m * w).sum()
    print('   simulated cube L = %2d: first zero %.5f + %.5f i, angle to the cold axis %.1f degrees' % (L, K0 + k.real, k.imag, math.degrees(math.atan2(k.imag, K0 + k.real - Kc))))
al = .10994; la = 2 - al; f = lambda p: math.cos(la * p) / math.cos(la * (math.pi - p)) - .536
print('   one line of zeros with A+/A- = 0.536 and alpha = 0.110: angle %.1f degrees' % math.degrees(bisect(f, math.radians(50), math.radians(89))))

good = 0                                # the formula with the directions of the zeros: g'' + (2 - alpha)^2 g = mu, g symmetric, zeros only between 0 and 90 degrees from the cold axis
for t in range(2000):
    a = rng.uniform(.02, .9); l = 2 - a; ph = rng.uniform(0, math.pi / 2, int(rng.integers(1, 6))); w = rng.exponential(1, len(ph)); c1, s1 = math.cos(l * math.pi / 2), math.sin(l * math.pi / 2)
    u, v = (w * np.sin(l * (math.pi / 2 - ph))).sum() / l, (w * np.cos(l * (math.pi / 2 - ph))).sum()       # value and slope at 90 degrees that the zeros add
    cold, hot = np.linalg.solve([[c1, -c1], [-l * s1, -l * s1]], [-u, -v]); good += abs(cold - hot - u / math.cos(math.pi * a / 2)) < 1e-9 and cold >= hot
print('   2000 random sets of directions: c- - c+ agrees with the formula and is not negative in', good)

# ---------------------------------------------------------------- 4. the cold side
b, a, r, x, rx = .32653, .1096, .02242, 4.76, 1.660
AG = r / a; AD = AG * x / rx
print('4. Cold side: beta^2 B^2 / (A- Gamma-) = %.3f(%.3f), beta D B^(delta+1) / A- = %.3f(%.3f)' % (b * b / AG, b * b / AG * math.hypot(.12 / 22.42, 5 / 1096), b / AD, b / AD * math.sqrt((.12 / 22.42) ** 2 + (5 / 1096) ** 2 + (.02 / 4.76) ** 2 + (4 / 1660) ** 2)))

# ---------------------------------------------------------------- 5. four spins
print('5. Four spins')
lo, hi = 1, 0
for t in range(200):
    n = int(rng.integers(4, 9)); bonds = [(i, j) for i in range(n) for j in range(i) if rng.random() < .6]; J = rng.exponential(.5, len(bonds))
    s = 1 - 2 * ((np.arange(2 ** n)[:, None] >> np.arange(n)) & 1); w = np.exp(sum(k * s[:, i] * s[:, j] for (i, j), k in zip(bonds, J)) if bonds else np.zeros(2 ** n)); w /= w.sum()
    c2 = (s * w[:, None]).T @ s; q = [c2[0, 1] * c2[2, 3], c2[0, 2] * c2[1, 3], c2[0, 3] * c2[1, 2]]; u = sum(q) - (w * s[:, 0] * s[:, 1] * s[:, 2] * s[:, 3]).sum()
    assert -1e-12 < u < 2 * min(q) + 1e-12
    if min(q) > 1e-9: lo = min(lo, u / 2 / min(q)); hi = max(hi, u / 2 / min(q))
print('   200 random networks: -U4 / (2 min) between %.4f and %.4f' % (lo, hi))
def bessel_k(v, x): t = np.linspace(0, 12, 2401); return (np.exp(-np.multiply.outer(x, np.cosh(t))) * np.cosh(v * t)).sum(-1) * (t[1] - t[0]) - np.exp(-x) * (t[1] - t[0]) / 2
def painleve():                         # Wu, McCoy, Tracy, Barouch: G above T_c in the plane, r = 2 theta
    th = 12.; y = np.array([1 - 2 / np.pi * bessel_k(0, np.array(2 * th)), 4 / np.pi * bessel_k(1, np.array(2 * th)), 0.]); n = 60000; h = (math.log(1e-4) - math.log(12)) / n; out = []
    def d(l, y): t = math.exp(l); e, p, i = y; return np.array([p * t, (p * p / e - p / t + e ** 3 - 1 / e) * t, -t * t / 4 / e ** 2 * ((1 - e * e) ** 2 - p * p)])
    l = math.log(12.)
    for i in range(n + 1):
        if i % 20 == 0: out.append((2 * math.exp(l), (1 - y[0]) * y[0] ** -.5 * math.exp(y[2])))
        k1 = d(l, y); k2 = d(l + h / 2, y + h / 2 * k1); k3 = d(l + h / 2, y + h / 2 * k2); k4 = d(l + h, y + h * k3); y = y + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4); l += h
    a = np.array(out[::-1]); return a[:, 0], a[:, 1]
r2, G2 = painleve()
def table(d, r, G):                     # normalize to integral 1 and second moment 2 d, then interpolate
    S = {2: 2 * np.pi, 3: 4 * np.pi}[d]; f = lambda n: np.sum((G[1:] * r[1:] ** (n + d) + G[:-1] * r[:-1] ** (n + d)) / 2 * np.diff(np.log(r))) * S
    c0 = f(0); xi = math.sqrt(f(2) / (2 * d * c0)); lr, lg = np.log(r / xi), np.log(G * xi ** d / c0 + 1e-300); return lambda x: np.exp(np.interp(np.log(x), lr, lg))
r3 = np.exp(np.linspace(math.log(1e-5), math.log(40), 6000)); fun = {'line': (1, lambda x: .5 * np.exp(-x), 6, 0), 'plane': (2, table(2, r2, G2), 14.69735, .00003), 'space': (3, table(3, r3, np.exp(-r3) / r3 * (1 + 1 / r3) ** .0362976), 23.56, .02), 'space, free function': (3, table(3, r3, np.exp(-r3) / r3), 23.56, .02)}
def draw(n, d, sh, rate):
    r = rng.gamma(sh, 1 / rate, n); v = rng.normal(size=(n, d)); return v / np.linalg.norm(v, axis=1)[:, None] * r[:, None]
for name, (d, G, g4, dg) in fun.items():
    sh, rate = {1: 1., 2: 1.6, 3: 2.4}[d], .55; S = {1: 2, 2: 2 * np.pi, 3: 4 * np.pi}[d]; out = []
    dens = lambda r: rate ** sh * r ** (sh - d) * np.exp(-rate * r) / math.gamma(sh) / S; nn = lambda v: np.sqrt((v * v).sum(1))
    for b in range(10):
        n = 300000; a1, a2, a3 = (draw(n, d, sh, rate) for _ in range(3)); X = np.stack([a1, a1 + a2, a1 + a2 + a3], 1); X = np.take_along_axis(X, np.array([[0, 1, 2], [0, 2, 1], [1, 0, 2]])[rng.integers(0, 3, n)][:, :, None], 1); x, y, z = X[:, 0], X[:, 1], X[:, 2]
        ox, oy, oz, xy, xz, yz = nn(x), nn(y), nn(z), nn(x - y), nn(x - z), nn(y - z); q = (dens(ox) * dens(xy) * dens(yz) + dens(ox) * dens(xz) * dens(yz) + dens(oy) * dens(xy) * dens(xz)) / 3
        out.append((2 * np.minimum(np.minimum(G(ox) * G(yz), G(oy) * G(xz)), G(oz) * G(xy)) / q).mean())
    I, dI = np.mean(out), np.std(out, ddof=1) / 10 ** .5; print('   %-21s g4_max = %.2f(%.2f), g4 = %s, quotient %.4f(%.4f)' % (name + ':', I, dI, g4, g4 / I, g4 / I * math.hypot(dI / I, dg / g4)))

# ---------------------------------------------------------------- 6. long cold magnets
C = lambda n: math.comb(2 * n, n) // (n + 1); kap = lambda n: (-1) ** (n - 1) * math.factorial(2 * n) * C(n - 1)
print('6. Long cold magnets: kappa_4^2 / (kappa_2 kappa_6) =', Fraction(kap(2) ** 2, kap(1) * kap(3)), '; g_4, g_6, g_8 =', *(abs(kap(n)) // 2 ** n for n in (2, 3, 4)))
x = .3; t = math.sqrt(1 + 4 * x * x) / 2 - .5; print('   the series and the level of the matrix: %.12f %.12f' % (sum(kap(n) * x ** (2 * n) / math.factorial(2 * n) for n in range(1, 60)), t))
