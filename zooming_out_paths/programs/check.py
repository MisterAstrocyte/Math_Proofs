"""Checks for the paper "The paths of the Ising magnet under zooming out".   python3 check.py     (needs numpy; about one minute)
1. exact, with fractions: the three sums over the zeros and the fence, on random small networks
2. the path of long cold boxes: closed forms against sums, monotone, inside the fence, the chain on a ring
3. the path of the complete graph: finite graphs against the limit
4. special distributions on the edges of the fence
5. the simulated cubes (files cubes_LL.txt, made by flow.c): the path, the critical point, the step for doubling, the ends
The results go to check.json, from which the numbers of the paper are taken."""
import itertools, json, math, os, random, sys
from fractions import Fraction as F
import numpy as np
trap = getattr(np, 'trapezoid', None) or np.trapz
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
def ac(q, r): return (3 - q) / 6, (r - 15 * q + 30) / 120
def lower(a): return max(a * a, (6 * a * a + 9 * a - 1) / 20)
def upper(a): return a ** 1.5 / math.sqrt(2)

# ---------------------------------------------------------------- 1. exact check on small networks
def padd(p, q):
    r = [F(0)] * max(len(p), len(q))
    for i, x in enumerate(p): r[i] += x
    for i, x in enumerate(q): r[i] += x
    return r
def pmul(p, q):
    r = [F(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q): r[i + j] += x * y
    return r
def ppow(p, k):
    r = [F(1)]
    for _ in range(k): r = pmul(r, p)
    return r
random.seed(7); nets = 0; equal = 0; smallest = [None] * 6
for trial in range(300):
    n = random.randint(2, 9); nb = random.randint(1, 2 * n)
    bonds = [(random.randrange(n), random.randrange(n)) for _ in range(nb)]; bonds = [b for b in bonds if b[0] != b[1]]
    x = [F(random.randint(10, 60), 10) for _ in bonds]          # x = exp(2K) for a bond, a fraction between 1 and 6
    dist = {}
    for st in itertools.product((-1, 1), repeat=n):
        w = F(1)
        for (i, j), xb in zip(bonds, x):
            if st[i] == st[j]: w *= xb
        s = sum(st); dist[s] = dist.get(s, F(0)) + w
    Z = sum(dist.values()); A2 = sum(w * s ** 2 for s, w in dist.items()) / Z; A4 = sum(w * s ** 4 for s, w in dist.items()) / Z; A6 = sum(w * s ** 6 for s, w in dist.items()) / Z
    k4 = A4 - 3 * A2 ** 2; k6 = A6 - 15 * A2 * A4 + 30 * A2 ** 3; V = (4 * A2 - k4) / 6; T = (64 * A2 - 20 * k4 + k6) / 120
    # the zeros, exactly: <exp(hS)> = cosh(h)^n P(t), t = tanh h, P(t) = prod over pairs (1 + g t^2); the numbers of the paper are w = 1 + g, twice for each pair, and 1 for each missing zero
    P = [F(0)]
    for s, w in dist.items(): P = padd(P, [c * w / Z for c in pmul(ppow([F(1), F(1)], (n + s) // 2), ppow([F(1), F(-1)], (n - s) // 2))])
    assert all(P[i] == 0 for i in range(1, len(P), 2)) and P[0] == 1
    e = [P[2 * k] if 2 * k < len(P) else F(0) for k in range(4)]
    g1 = e[1]; g2 = e[1] ** 2 - 2 * e[2]; g3 = e[1] ** 3 - 3 * e[1] * e[2] + 3 * e[3]
    assert n + 2 * g1 == A2 and n + 4 * g1 + 2 * g2 == V and n + 6 * g1 + 6 * g2 + 2 * g3 == T, 'sums over the zeros'
    q = A4 / A2 ** 2; r = A6 / A2 ** 3; a = (3 - q) / 6; c = (r - 15 * q + 30) / 120
    m = [V - A2, A2 * T - V ** 2, V ** 3 - 2 * T ** 2, A4 - A2 ** 2, A2 * A6 - A4 ** 2, c - a * a - 1 / (45 * A2 ** 2)]
    assert all(v >= 0 for v in m), 'fence'
    assert V / A2 ** 2 == a + F(2, 3) / A2 and T / A2 ** 3 == c + a / A2 + F(8, 15) / A2 ** 2
    assert c - a * a - 1 / (45 * A2 ** 2) == (3 * (A2 * T - V ** 2) + A2 * (V - A2)) / (3 * A2 ** 4)
    smallest = [v if s is None or v < s else s for v, s in zip(m, smallest)]; nets += 1; equal += (A2 * T == V ** 2) + (V ** 3 == 2 * T ** 2)
print('1. %d random networks with 2 to 9 atoms, exact fractions: the sums of the first three powers over the zeros are A2, V and T; the six inequalities hold' % nets)
print('   smallest margins  V-A2, A2*T-V^2, V^3-2T^2, A4-A2^2, A2*A6-A4^2, c-a^2-1/(45 A2^2):', ' '.join('%.3g' % float(v) for v in smallest), ' (equalities: %d)' % equal)
OUT['NNET'] = nets
# two atoms lie on the lower edge
for K in (0.1, 0.5, 2.0):
    p0 = 1 / (1 + math.exp(2 * K)); q = 1 / (1 - p0); a, c = ac(q, q * q); assert abs(c - (6 * a * a + 9 * a - 1) / 20) < 1e-14 and 1 / 6 <= a <= 1 / 3

# ---------------------------------------------------------------- 2. long cold boxes
def alpha(mu): return 1 / (2 * mu) if mu > 40 else (math.sinh(mu) * math.cosh(mu) - mu) / (2 * mu * math.sinh(mu) ** 2)      # beyond mu = 40 the rest is below 1e-30
def gamma(mu): return 3 / (8 * mu * mu) if mu > 40 else (3 * math.sinh(mu) * math.cosh(mu) ** 2 - 3 * mu * math.cosh(mu) - 2 * mu ** 2 * math.sinh(mu)) / (8 * mu ** 2 * math.sinh(mu) ** 3)
j = np.arange(1, 2000001); pj = (np.pi * (j - 0.5)) ** 2; worst = 0
for mu in (0.3, 1.0, 1.84, 3.0, 6.0, 12.0):
    u = 1 / (mu * mu + pj); tail1 = 1 / (np.pi ** 2 * j[-1])                       # the rest of the first sum
    s1 = u.sum() + tail1; s2 = (u * u).sum(); s3 = (u ** 3).sum()
    worst = max(worst, abs(s2 / (2 * s1 * s1) - alpha(mu)) / alpha(mu), abs(s3 / (4 * s1 ** 3) - gamma(mu)) / gamma(mu), abs(1 / (2 * s1) - mu / math.tanh(mu)) / mu)
grid = np.concatenate([np.linspace(0.05, 1, 200)[:-1], np.linspace(1, 40, 3000)]); al = np.array([alpha(x) for x in grid]); ga = np.array([gamma(x) for x in grid])
assert worst < 1e-6 and np.all(np.diff(al) < 0) and np.all(np.diff(ga) < 0)
assert all(lower(x) <= y <= upper(x) for x, y in zip(al, ga)) and np.all(np.diff((ga / al ** 2)[grid < 12]) > 0)      # beyond mu = 12 the ratio is 3/2 to all digits
e = 0.05; slope0 = (2 / 15 - gamma(e)) / (1 / 3 - alpha(e)); ratio_inf = gamma(40) / alpha(40) ** 2
print('2. cold boxes: closed forms agree with the sums over the zeros to %.1e; alpha and gamma fall, gamma/alpha^2 rises, the path lies inside the fence' % worst)
print('   slope at the cold point %.5f (9/14 = %.5f), gamma/alpha^2 at mu = 40: %.6f (3/2)' % (slope0, 9 / 14, ratio_inf))
# a ring of n spins on a line, exactly: the distribution of S by adding one spin after the other
def ring(n, J):
    x = math.exp(2 * J); res = np.zeros(2 * n + 1)
    for first in (0, 1):                                              # first spin down or up; v[last][S + n]
        v = np.zeros((2, 2 * n + 1)); v[first, n + (1 if first else -1)] = 1.0
        for _ in range(n - 1):
            nv = np.zeros_like(v)
            nv[1, 1:] = v[1, :-1] * x + v[0, :-1]; nv[0, :-1] = v[0, 1:] * x + v[1, 1:]
            v = nv / nv.sum()
        w = v.copy(); w[first] *= x; res += w.sum(0)                   # close the ring
    S = np.arange(-n, n + 1); p = res / res.sum(); A2 = (p * S ** 2).sum(); return ac((p * S ** 4).sum() / A2 ** 2, (p * S ** 6).sum() / A2 ** 3)
print('   a ring of n spins on a line with n ln(coth J)/2 = mu:  n, mu, a, c, and the limit alpha(mu), gamma(mu)')
OUT['RING'] = []
for n, mu in ((200, 0.5), (800, 0.5), (800, 1.84), (800, 6.0)):
    J = math.atanh(math.exp(-2 * mu / n)); a, c = ring(n, J); print('   %4d %5.2f  %.5f %.5f   %.5f %.5f' % (n, mu, a, c, alpha(mu), gamma(mu))); OUT['RING'].append([n, mu, a, c, alpha(mu), gamma(mu)])
    assert abs(a - alpha(mu)) < 0.02 * alpha(mu) and abs(c - gamma(mu)) < 0.03 * gamma(mu)
OUT['MUSTAR'] = None

# ---------------------------------------------------------------- 3. the complete graph
xg = np.linspace(0, 40, 400001)
def cw(lam):
    w = np.exp(-xg ** 4 / 12 - lam * xg ** 2 / 2 - (3 * lam * lam / 4 if lam < 0 else 0)); m = [trap(xg ** (2 * k) * w, xg) for k in range(4)]     # the shift keeps the numbers small
    return ac(m[2] * m[0] / m[1] ** 2, m[3] * m[0] ** 2 / m[1] ** 3)
def cwn(n, beta):
    s = np.arange(-n, n + 1, 2, dtype=float); k = (n + s) / 2
    lg = np.array([math.lgamma(n + 1) - math.lgamma(x + 1) - math.lgamma(n - x + 1) for x in k]) + beta * s * s / (2 * n); p = np.exp(lg - lg.max()); p /= p.sum(); A2 = (p * s ** 2).sum()
    return ac((p * s ** 4).sum() / A2 ** 2, (p * s ** 6).sum() / A2 ** 3)
a0, c0 = cw(0.0); q0 = math.gamma(.25) * math.gamma(1.25) / math.gamma(.75) ** 2; assert abs(3 - 6 * a0 - q0) < 1e-6
print('3. complete graph: critical point a = %.5f c = %.5f (q = %.5f from Gamma functions)' % (a0, c0, q0)); OUT['CW'] = [a0, c0, q0]
print('   finite graphs with (1 - beta) sqrt(n) = lambda:  n, lambda, a, c, and the limit')
for n, lam in ((1000, 0.0), (100000, 0.0), (100000, 2.0), (100000, -2.0)):
    a, c = cwn(n, 1 - lam / math.sqrt(n)); al_, cl_ = cw(lam); print('   %6d %5.1f  %.5f %.5f   %.5f %.5f' % (n, lam, a, c, al_, cl_)); assert abs(a - al_) < (0.06 if n < 5000 else 0.01) * al_ + 1e-4
lam = np.concatenate([-np.logspace(1.3, -1.5, 40), [0.0], np.logspace(-1.5, 2, 50)]); CW = np.array([cw(x) for x in lam])
assert all(lower(x) - 1e-9 <= y <= upper(x) + 1e-9 for x, y in CW)
a1, c1 = cw(-25.0); a2, c2 = cw(300.0); print('   slope at the cold point %.4f (3/5), c/a^2 at the hot end %.4f (3)' % ((2 / 15 - c1) / (1 / 3 - a1), c2 / a2 ** 2))

# ---------------------------------------------------------------- 4. special distributions
for b in (0.1, 0.2, 1 / 3):                                           # (1 + b t^2) exp((1/2 - b) t^2): density (1 + b (x^2/s^4 - 1/s^2)) N(0, s^2), s^2 = 1 - 2b
    s2 = 1 - 2 * b; xx = np.linspace(-12, 12, 480001); d = (1 + b * (xx ** 2 / s2 ** 2 - 1 / s2)) * np.exp(-xx ** 2 / (2 * s2)) / math.sqrt(2 * math.pi * s2)
    assert d.min() > -1e-12 and abs(trap(d, xx) - 1) < 1e-9; m2 = trap(d * xx ** 2, xx); a, c = ac(trap(d * xx ** 4, xx) / m2 ** 2, trap(d * xx ** 6, xx) / m2 ** 3)
    assert abs(m2 - 1) < 1e-8 and abs(a - 2 * b * b) < 1e-8 and abs(c - 2 * b ** 3) < 1e-8 and abs(c - upper(a)) < 1e-8
print('4. the upper edge is reached for a <= 2/9 by the densities with one pair of zeros; b = 1/3 is the distribution of Maxwell with a sign: a = 2/9, c = 2/27')
for m in (5, 7, 9, 51):
    a = (m - 1) / (3 * m); c = (2 * m - 1) * (m - 1) / (15 * m * m); assert lower(a) <= c <= upper(a) and c > 0.979 * upper(a)
OUT['FENCESTAR'] = [lower(0.23273), upper(0.23273)]

# ---------------------------------------------------------------- 5. the simulated cubes
KC = 0.221654626; YT = 1 / 0.62997; SIZES = (8, 12, 16, 24, 32)
def jack(rows, L, K):
    """rows: one line per block with the means of A2 A4 A6 o A2*o A4*o A6*o |S|/N.  Returns the numbers and their errors from leaving out one block at a time."""
    n = len(rows); N = L ** 3; p = 1 - math.exp(-2 * K); out = []
    for i in range(-1, n):
        m = rows.mean(0) if i < 0 else (rows.sum(0) - rows[i]) / (n - 1)
        m2, m4, m6, o = m[0], m[1], m[2], m[3]; d2, d4, d6 = [2 / p * N * (m[4 + k] - m[k] * o) for k in range(3)]
        q = m4 / m2 ** 2; r = m6 / m2 ** 3; dq = q * (d4 / m4 - 2 * d2 / m2); dr = r * (d6 / m6 - 3 * d2 / m2)
        a, c = ac(q, r); da = -dq / 6; dc = (dr - 15 * dq) / 120
        out.append([a, c, da, dc, dc / da, c / a ** 2, m2 * N * N, q, r])
    out = np.array(out); val = out[0]; err = np.sqrt((n - 1) / n * ((out[1:] - out[1:].mean(0)) ** 2).sum(0))
    perp = out[1:, 1] - val[4] * out[1:, 0]; eperp = math.sqrt((n - 1) / n * ((perp - perp.mean()) ** 2).sum())      # error of c across the path
    return val, err, eperp
DATA = {}; SWEEPS = {}
for L in SIZES:                                                       # cubes_LL.txt: one line for each block: L, K, sweeps of the block, and the eight means
    t = np.loadtxt(os.path.join(HERE, 'cubes_%02d.txt' % L)); pts = []
    for K in sorted(set(t[:, 1])):
        b = t[t[:, 1] == K]; assert len(b) >= 20 and len(set(b[:, 2])) == 1
        val, err, eperp = jack(b[:, 3:], L, K); pts.append([K, (K / KC - 1) * L ** YT] + list(val) + list(err) + [eperp]); SWEEPS[L] = SWEEPS.get(L, []) + [int(b[:, 2].sum())]
    DATA[L] = np.array(pts)
# columns: 0 K, 1 x, 2 a, 3 c, 4 da/dK, 5 dc/dK, 6 slope, 7 c/a^2, 8 A2, 9 q, 10 r, 11.. the errors in the same order, 20 error across the path
print('5. simulated cubes: sizes', sorted(DATA), ' temperatures per size', [len(DATA[L]) for L in sorted(DATA)], ' sweeps per temperature', {L: min(SWEEPS[L]) for L in sorted(DATA)}, ' at the critical coupling', {L: max(SWEEPS[L]) for L in sorted(DATA)})
OUT['SWEEPS'] = {str(L): [min(SWEEPS[L]), max(SWEEPS[L])] for L in DATA}
# the fence, for every simulated point, in the exact form for finite magnets (within three standard errors)
viol = 0; npts = 0
for L, D in DATA.items():
    for row in D:
        a, c, A2 = row[2], row[3], row[8]; ea, ec = row[11], row[12]; npts += 1
        ok = (a >= 1 / (3 * A2) - 3 * ea) and (a <= 1 / 3 + 3 * ea) and (c >= a * a + 1 / (45 * A2 ** 2) - 3 * (ec + 2 * a * ea)) and (c >= (6 * a * a + 9 * a - 1) / 20 - 3 * (ec + 1.3 * ea)) \
            and (2 * (c + a / A2 + 8 / (15 * A2 ** 2)) ** 2 <= (a + 2 / (3 * A2)) ** 3 + 3 * (4 * c * ec + 3 * a * a * ea))
        viol += not ok
print('   all %d points lie inside the fence: %s' % (npts, viol == 0)); assert viol == 0
OUT['NPTS'] = npts
# the critical point
print('   at the critical coupling %.9f:   L, a, c, slope dc/da, c/a^2' % KC); CRIT = {}
for L in sorted(DATA):
    D = DATA[L]; i = int(np.argmin(abs(D[:, 1]))); assert abs(D[i, 1]) < 1e-6; CRIT[L] = D[i]
    print('   %2d  %.5f(%d)  %.5f(%d)  %.4f(%d)  %.4f(%d)' % (L, D[i, 2], round(D[i, 11] * 1e5), D[i, 3], round(D[i, 12] * 1e5), D[i, 6], round(D[i, 15] * 1e4), D[i, 7], round(D[i, 16] * 1e4)))
OUT['CRIT'] = {str(L): [float(v) for v in CRIT[L]] for L in CRIT}
# limit of large cubes: value + const * L^(-omega), omega = 0.83, weighted least squares over all sizes
def extrap(col, ecol, omega=0.83, sizes=None):
    Ls = [L for L in sorted(CRIT) if sizes is None or L in sizes]; y = np.array([CRIT[L][col] for L in Ls]); e = np.array([CRIT[L][ecol] for L in Ls]); X = np.array([[1, L ** -omega] for L in Ls])
    W = np.diag(1 / e ** 2); cov = np.linalg.inv(X.T @ W @ X); b = cov @ X.T @ W @ y; chi2 = float(((y - X @ b) ** 2 / e ** 2).sum()); return float(b[0]), float(math.sqrt(cov[0, 0])), float(b[1]), chi2, len(Ls) - 2
if len(CRIT) >= 3:
    EX = {k: extrap(c1, c2) for k, (c1, c2) in {'a': (2, 11), 'c': (3, 12), 'slope': (6, 15)}.items()}
    for k, v in EX.items(): print('   large cubes, %s: %.5f +- %.5f   (correction %.3f L^-0.83, chi^2 = %.1f for %d free)' % (k, v[0], v[1], v[2], v[3], v[4]))
    OUT['EXTRAP'] = EX; print('   Hasenbusch (2010): q = 1.6036(1), r = 3.1053(5), that is a = %.5f, c = %.5f' % ac(1.6036, 3.1053))
# cubic interpolation in K with the measured derivatives
def herm(D, K, col, dcol):
    Ks = D[:, 0]; i = int(np.clip(np.searchsorted(Ks, K) - 1, 0, len(Ks) - 2)); h = Ks[i + 1] - Ks[i]; t = (K - Ks[i]) / h
    return (2 * t ** 3 - 3 * t ** 2 + 1) * D[i, col] + (t ** 3 - 2 * t ** 2 + t) * h * D[i, dcol] + (-2 * t ** 3 + 3 * t ** 2) * D[i + 1, col] + (t ** 3 - t ** 2) * h * D[i + 1, dcol], (1 - t) * D[i, col + 9] + t * D[i + 1, col + 9]
# the step for doubling
print('   doubling the side:  L -> 2L,  ratio of da/dK at the critical coupling (exponent: 2^(1/nu) = %.4f)' % 2 ** YT); OUT['STEP'] = {}
for L in (8, 12, 16):
    if L in CRIT and 2 * L in CRIT:
        r_ = CRIT[2 * L][4] / CRIT[L][4]; e_ = r_ * math.hypot(CRIT[2 * L][13] / CRIT[2 * L][4], CRIT[L][13] / CRIT[L][4]); print('   %2d -> %2d   %.3f(%d)' % (L, 2 * L, r_, round(e_ * 1e3))); OUT['STEP'][str(L)] = [float(r_), float(e_)]
# ln(da/dK) = const + y ln L + b L^(-omega) over the five sizes, which are independent of each other
Ls = sorted(CRIT); Y = np.array([math.log(CRIT[L][4]) for L in Ls]); E = np.array([CRIT[L][13] / CRIT[L][4] for L in Ls]); OUT['STEPFIT'] = {}
for om in (0.83, None):
    X = np.array([[1, math.log(L)] + ([L ** -om] if om else []) for L in Ls]); W = np.diag(1 / E ** 2); cov = np.linalg.inv(X.T @ W @ X); b = cov @ X.T @ W @ Y; chi2 = float(((Y - X @ b) ** 2 / E ** 2).sum()); st = 2 ** b[1]; es = st * math.log(2) * math.sqrt(cov[1, 1])
    print('   growth of da/dK with the side, %s: 2^y = %.3f +- %.3f, y = %.3f +- %.3f (chi^2 = %.1f for %d free)' % ('with a correction L^-0.83' if om else 'pure power', st, es, b[1], math.sqrt(cov[1, 1]), chi2, len(Ls) - X.shape[1])); OUT['STEPFIT'][str(om)] = [float(st), float(es), chi2, len(Ls) - X.shape[1]]
print('   the map a(L) -> a(2L) at equal coupling:  x of the larger cube, a(L), a(2L)'); OUT['MAP'] = {}
for L in (8, 12, 16):
    if L in DATA and 2 * L in DATA:
        M = []
        for row in DATA[2 * L]:
            if DATA[L][0, 0] <= row[0] <= DATA[L][-1, 0]:
                v, e = herm(DATA[L], row[0], 2, 4); M.append([float(row[1]), float(v), float(e), float(row[2]), float(row[11])])
        OUT['MAP'][str(L)] = M
        print('   %2d -> %2d: ' % (L, 2 * L) + '  '.join('%.3f>%.3f' % (m[1], m[3]) for m in M[::2]))
# the path as a table: c at given a, for each size
def c_at(D, a0):
    lo, hi = D[0, 0], D[-1, 0]
    if not (herm(D, lo, 2, 4)[0] < a0 < herm(D, hi, 2, 4)[0]): return None
    for _ in range(60):
        mid = (lo + hi) / 2
        if herm(D, mid, 2, 4)[0] < a0: lo = mid
        else: hi = mid
    i = int(np.argmin(abs(D[:, 0] - lo))); return float(herm(D, lo, 3, 5)[0]), float(D[i, 20])
def mu_of(a0):
    lo, hi = 1e-6, 400.0
    for _ in range(80):
        mid = (lo + hi) / 2
        if alpha(mid) > a0: lo = mid
        else: hi = mid
    return lo
lamg = np.concatenate([-np.logspace(1.5, -2, 80), [0.0], np.logspace(-2, 2.3, 100)]); CWP = np.array([cw(x) for x in lamg]); o_ = np.argsort(CWP[:, 0])
print('   the path: c at given a.   a | cubes 16, 24, 32 | lower and upper fence | cold boxes | complete graph'); OUT['PATH'] = []
for a0 in (0.02, 0.05, 0.10, 0.15, 0.20, 0.2327, 0.26, 0.29, 0.31, 0.325):
    cs = [c_at(DATA[L], a0) if L in DATA else None for L in (16, 24, 32)]; ch = gamma(mu_of(a0)); cg = float(np.interp(a0, CWP[o_, 0], CWP[o_, 1]))
    print('   %.4f | %s | %.5f %.5f | %.5f | %.5f' % (a0, ' '.join('%.5f(%d)' % (v[0], max(1, round(v[1] * 1e5))) if v else '   -     ' for v in cs), lower(a0), upper(a0), ch, cg)); OUT['PATH'].append([a0, cs, lower(a0), upper(a0), ch, cg])
# the hot end: c/a^2 for small a, straight line to a = 0, cubes with at least 16 atoms per side
H = np.array([[row[2], row[7], row[16], L] for L in DATA if L >= 16 for row in DATA[L] if row[2] < 0.07])
if len(H) >= 4:
    X = np.array([[1, v] for v in H[:, 0]]); W = np.diag(1 / H[:, 2] ** 2); cov = np.linalg.inv(X.T @ W @ X); b = cov @ X.T @ W @ H[:, 1]; chi2 = float(((H[:, 1] - X @ b) ** 2 / H[:, 2] ** 2).sum())
    print('   hot end: c/a^2 at a -> 0 from %d points with a < 0.07: %.3f +- %.3f (chi^2 = %.1f for %d free);  3 - 0.3 r6 with r6 = 2.056(5): %.3f' % (len(H), b[0], math.sqrt(cov[0, 0]), chi2, len(H) - 2, 3 - 0.3 * 2.056))
    OUT['HOT'] = [float(b[0]), float(math.sqrt(cov[0, 0])), float(b[1]), chi2, len(H) - 2, H.tolist()]
# the cold end: slope (2/15 - c)/(1/3 - a) for a > 0.3
Cc = np.array([[row[2], (2 / 15 - row[3]) / (1 / 3 - row[2]), L, row[1]] for L in DATA for row in DATA[L] if row[2] > 0.3])
if len(Cc): print('   cold end: (2/15 - c)/(1/3 - a) for the %d points with a > 0.3: between %.4f and %.4f (two narrow peaks: 3/5; walls: 9/14)' % (len(Cc), Cc[:, 1].min(), Cc[:, 1].max())); OUT['COLD'] = Cc.tolist()
OUT['ALL'] = {str(L): DATA[L].tolist() for L in DATA}
OUT['CHAIN'] = [[float(alpha(m)), float(gamma(m))] for m in np.concatenate([np.linspace(0.02, 3, 150), np.logspace(math.log10(3), 2.5, 150)])]; OUT['CWPATH'] = CWP[o_].tolist()
json.dump(OUT, open(os.path.join(HERE, 'check.json'), 'w'))
