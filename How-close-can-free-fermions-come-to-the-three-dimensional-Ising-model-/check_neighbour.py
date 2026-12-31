"""Checks for the paper "How close can free fermions come to the three-dimensional Ising model?". Needs numpy and sympy. About one minute:
python3 check_neighbour.py

 1  the weights M of the neighbour: norm, weights of four and six ends
 2  the formula D(p) against the determinant, exactly (computer algebra), and its values at the corner waves
 3  the series per atom, exactly, up to fourteen steps
 4  Z of the neighbour against the Ising model on small boxes, summed over all spins
 5  random weights: no antisymmetric matrix with entries of size one has a norm above the limit
 6  the rule and the first zero over all waves for seven lattices
 7  the free energies at the critical point of the Ising model
 8  the integrals G_d of the theorem of Froehlich, Simon and Spencer against the limit, for d = 3 ... 12
 9  the other numbers of the paper: shares at smaller couplings, independent layers, 3K, Camp's fermion model
"""
import itertools, math, cmath
from collections import defaultdict
from fractions import Fraction as Fr
import numpy as np
R2 = math.sqrt(2); G = 4 * R2 - 5; W = cmath.exp(1j * math.pi / 4); V = W.conjugate()
M = np.array([[0, -1, -W, -W, -1, -1], [1, 0, V, -V, 1, -1], [W, -V, 0, -1, 1j, -1], [W, V, 1, 0, 1, -1j], [1, -1, -1j, -1, 0, -1], [1, 1, 1, 1j, 1, 0]])
SIDE = [1, -1, 1, -1, 1, -1]; OPP = [1, 0, 3, 2, 5, 4]; STEP = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
limit = lambda z: min(math.sqrt(z * (z - 1) / 2), ((4 + 3 * R2) * z - 12 + 6 * R2) / 12)
def D(T, a, b, c): return 1 + 3 * T**2 + 3 * T**4 + G * G * T**6 - 2 * T * (1 - 2 * T**2 - G * T**4) * (a + b + c) + 8 * (R2 - 1) * T**4 * (a * b + b * c + c * a) + 8 * (2 - R2) * T**3 * a * b * c
def pf(A):
    n = len(A)
    if n == 0: return 1
    return sum((-1)**(j - 1) * A[0][j] * pf(A[np.ix_([k for k in range(1, n) if k != j], [k for k in range(1, n) if k != j])]) for j in range(1, n))

def exact_determinant():
    """det(T M + J(p)) as a Laurent polynomial in the waves, coefficients a + b sqrt2 with whole numbers a, b"""
    def mul(a, b):
        c = [0] * 8
        for i, u in enumerate(a):
            for j, v in enumerate(b): c[i + j] += u * v
        return tuple(c[i] - c[i + 4] for i in range(4))                     # numbers in Z[w], w = exp(i pi/4), w^4 = -1
    U = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]; U += [tuple(-q for q in x) for x in U]
    num = lambda c: U[round(cmath.phase(c) / (math.pi / 4)) % 8]
    out = defaultdict(lambda: (0, 0, 0, 0))
    for pm in itertools.permutations(range(6)):
        if any(pm[i] == i for i in range(6)): continue                      # the diagonal is zero
        sg = 1; seen = [0] * 6
        for i in range(6):
            j, n = i, 0
            while not seen[j]: seen[j] = 1; j = pm[j]; n += 1
            if n and n % 2 == 0: sg = -sg
        free = [i for i in range(6) if pm[i] == OPP[i]]                     # there the entry is T M + s exp(ip), everywhere else T M
        for r in range(len(free) + 1):
            for J in itertools.combinations(free, r):
                c = (1, 0, 0, 0)
                for i in range(6): c = mul(c, U[0] if i in J and SIDE[i] == 1 else U[4] if i in J else num(M[i, pm[i]]))
                key = (6 - r, *(sum(STEP[i][k] for i in J) for k in range(3))); out[key] = tuple(u + sg * v for u, v in zip(out[key], c))
    out = {k: v for k, v in out.items() if any(v)}; assert all(v[2] == 0 and v[1] == -v[3] for v in out.values())
    return {k: (v[0], v[1]) for k, v in out.items()}
def exact_formula():
    F = defaultdict(lambda: [Fr(0), Fr(0)])
    def add(t, e, a, b): F[(t, *e)][0] += Fr(a); F[(t, *e)][1] += Fr(b)
    add(0, (0, 0, 0), 1, 0); add(2, (0, 0, 0), 3, 0); add(4, (0, 0, 0), 3, 0); add(6, (0, 0, 0), 57, -40)
    for k in range(3):
        for s in (1, -1): e = [0, 0, 0]; e[k] = s; add(1, e, -1, 0); add(3, e, 2, 0); add(5, e, -5, 4)
    for k, l in ((0, 1), (1, 2), (2, 0)):
        for s, r in itertools.product((1, -1), repeat=2): e = [0, 0, 0]; e[k] = s; e[l] = r; add(4, e, -2, 2)
    for s in itertools.product((1, -1), repeat=3): add(3, s, 2, -1)
    return {k: (int(v[0]), int(v[1])) for k, v in F.items() if any(v)}
def series(P, N):
    """exp of half the average of ln D over all waves, exactly"""
    m2 = lambda a, b: (a[0] * b[0] + 2 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])
    X = {k: v for k, v in P.items() if k != (0, 0, 0, 0)}; Pw = {(0, 0, 0, 0): (1, 0)}; L = [[Fr(0), Fr(0)] for _ in range(N + 1)]
    for n in range(1, N + 1):
        new = defaultdict(lambda: [0, 0])
        for (t, i, j, k), v in Pw.items():
            for (t2, i2, j2, k2), v2 in X.items():
                if t + t2 <= N: q = m2(v, v2); u = new[(t + t2, i + i2, j + j2, k + k2)]; u[0] += q[0]; u[1] += q[1]
        Pw = {k: tuple(v) for k, v in new.items() if any(v) and max(map(abs, k[1:])) <= N - k[0]}
        for (t, i, j, k), v in Pw.items():
            if i == j == k == 0: L[t][0] += Fr((-1)**(n + 1) * v[0], 2 * n); L[t][1] += Fr((-1)**(n + 1) * v[1], 2 * n)
    E = [(Fr(1), Fr(0))]
    for n in range(1, N + 1):
        s = [Fr(0), Fr(0)]
        for k in range(1, n + 1): q = m2((k * L[k][0], k * L[k][1]), E[n - k]); s[0] += q[0]; s[1] += q[1]
        E.append((s[0] / n, s[1] / n))
    return E
def box(L, per):
    P = list(itertools.product(*map(range, L))); ix = {v: n for n, v in enumerate(P)}; B = []
    for v in P:
        for k in range(3):
            u = list(v); u[k] += 1
            if u[k] == L[k] and not per: continue
            u[k] %= L[k]; B.append((ix[v], 2 * k, ix[tuple(u)], 2 * k + 1))
    return len(P), B
def ln_free(B, T):
    H = sorted({(a, e) for a, e, b, f in B} | {(b, f) for a, e, b, f in B}); ix = {x: k for k, x in enumerate(H)}; A = np.zeros((len(H),) * 2, complex)
    for (a, e), k in ix.items():
        for (b, f), l in ix.items():
            if a == b: A[k, l] = T * M[e, f]
    for a, e, b, f in B: A[ix[a, e], ix[b, f]] += 1; A[ix[b, f], ix[a, e]] -= 1
    return np.linalg.slogdet(A)[1] / 2
def ln_ising(n, B, T):
    s = np.array(list(itertools.product((1, -1), repeat=n)), dtype=float); w = np.ones(len(s))
    for a, e, b, f in B: w *= 1 + T * s[:, a] * s[:, b]
    return math.log(w.mean())
def ascend(z, rng):
    A = np.exp(2j * np.pi * rng.random((z, z))); A = np.triu(A, 1); A = A - A.T; best = 0
    for _ in range(400):
        U, s, X = np.linalg.svd(A); C = np.conj(np.outer(U[:, 0].conj(), X[0].conj())); C = C - C.T; n = np.abs(C); A = np.where(n > 1e-14, C / np.maximum(n, 1e-300), 0); new = np.linalg.svd(A)[1][0]
        if new < best + 1e-13: break
        best = new
    return best
def lattice(name):
    c = lambda a: (math.cos(a), math.sin(a), 0.); r3 = math.sqrt(3)
    two = {'honeycomb': [c(2 * math.pi * k / 3) for k in range(3)], 'diamond': [tuple(q / r3 for q in v) for v in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))]}
    if name in two: return [(0, 1, v) for v in two[name]] + [(1, 0, tuple(-q for q in v)) for v in two[name]]
    one = {'square': [c(math.pi * k / 2) for k in range(4)], 'triangular': [c(math.pi * k / 3) for k in range(6)], 'cubic': STEP, 'bcc': [tuple(q / r3 for q in v) for v in itertools.product((1, -1), repeat=3)],
           'fcc': [tuple(q / R2 for q in v) for v in sorted({p for q in itertools.product((1, -1), repeat=2) for p in itertools.permutations((*q, 0))})]}
    return [(0, 0, tuple(map(float, v))) for v in one[name]]
def walk(E):
    pauli = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]]); u = [np.linalg.eigh(np.tensordot(e[2], pauli, 1))[1][:, 1] for e in E]; X = np.zeros((len(E),) * 2, complex)
    for i, e in enumerate(E):
        for j, f in enumerate(E):
            if e[1] == f[0] and np.dot(e[2], f[2]) > -1 + 1e-9: o = np.vdot(u[i], u[j]); X[i, j] = o / abs(o)
    return X, np.array([e[2] for e in E])
if __name__ == '__main__':
    rng = np.random.default_rng(27)
    print('1. norm of M: %.10f, 1 + 2 sqrt2 = %.10f' % (np.linalg.svd(M)[1][0], 1 + 2 * R2)); w4 = [abs(pf(M[np.ix_(c, c)])) for c in itertools.combinations(range(6), 4)]
    print('   weights of four ends: %d times %.9f, %d times %.9f; six ends: %.9f' % (sum(w > .9 for w in w4), max(w4), sum(w < .9 for w in w4), min(w4), abs(pf(M))))
    P = exact_determinant(); print('2. det(T M + J(p)) equals the formula, all %d coefficients, exactly: %s' % (len(P), P == exact_formula()))
    import sympy as S
    T = S.symbols('T'); q = S.sqrt(2)
    for c in ((1, 1, 1), (1, 1, -1), (1, -1, -1), (-1, -1, -1)): print('   D at cos p =', c, ':', S.factor(S.expand(sum((v[0] + v[1] * q) * T**k[0] * S.prod(x**abs(n) for x, n in zip(c, k[1:])) for k, v in P.items())), extension=q))
    print('3. per atom:', ', '.join('T^%d: %s + %s sqrt2 = %.3f' % (n, a, b, float(a) + float(b) * R2) for n, (a, b) in enumerate(series(P, 14)) if n % 2 == 0 and n > 2)); print('   Ising:    T^4: 3, T^6: 22, T^8: 192, T^10: 2046, T^12: 24853, T^14: 329334')
    for L, per in (((2, 2, 2), 0), ((3, 2, 2), 0), ((2, 2, 2), 1), ((3, 2, 2), 1), ((4, 2, 2), 1)):
        n, B = box(L, per); print('4. box', L, 'periodic' if per else 'open', ' ln Z of the loops, (tanh K, neighbour, Ising):', [(t, float(round(ln_free(B, t), 12)), round(ln_ising(n, B, t), 12)) for t in (.15, .22, .5)])
    print('5. largest norm found, limit:', [(z, float(round(max(ascend(z, rng) for _ in range(150)), 7)), round(limit(z), 7)) for z in range(3, 13)])
    critical = {'honeycomb': math.atanh(3**-.5), 'square': math.atanh(R2 - 1), 'triangular': math.atanh(2 - 3**.5), 'diamond': .3697398, 'cubic': .221654626, 'bcc': .1573725, 'fcc': .1020707}
    for name in ('honeycomb', 'square', 'triangular', 'diamond', 'cubic', 'bcc', 'fcc'):
        E = lattice(name); X, N = walk(E); d = 2 if name in ('honeycomb', 'square', 'triangular') else 3; p = rng.uniform(-8, 8, (20000, 3)); p[:, d:] = 0; top = max(np.abs(np.linalg.eigvals(X[None] * np.exp(1j * p[a:a + 2000] @ N.T)[:, None, :])).max() for a in range(0, 20000, 2000))
        out = [e[2] for e in E if e[0] == 0]; rule = sum(math.sin(math.acos(max(-1, min(1, np.dot(out[0], v)))) / 2) for v in out[1:]); print('6. %-11s rule %.7f, eigenvalue at p = 0 %.7f, largest at 20000 other waves %.7f, tanh K* = %.6f; Ising model tanh K_c = %.6f; no free model below %.6f' % (name, rule, np.abs(np.linalg.eigvals(X)).max(), top, 1 / rule, math.tanh(critical[name]), 1 / limit(len(out))))
    K = .221654626; t = math.tanh(K); c = np.cos(2 * np.pi * (np.arange(96) + .5) / 96); tree = math.log(2) + 3 * math.log(math.cosh(K)); near = .5 * np.log(D(t, c[:, None, None], c[None, :, None], c[None, None, :])).mean()
    C = [0, 12, 132, 1500, 19800, 288528, 4468380, 72236124, 1206062448, 20649134532, 360734896500, 6407011137168, 115377512914248, 2102198327465304, 38689706180947212, 718308793902839388, 13438556034117121248, 253123946265846246252, 4796565528753165122916,
         91384350663935239955700, 1749547722665811743147640, 33642889049516940194746416, 649534453416831109276857660]; m = np.arange(1, 24); a = np.array([x / (2 * k) for x, k in zip(C, m)]) * t**(2 * m)
    ex = (0, .5227, 1., 1.0454); fit = np.linalg.lstsq(np.array([m[10:]**-e for e in ex]).T, a[10:] * m[10:]**2.8899129, rcond=None)[0]; far = np.arange(24., 200001); ising = a.sum() + sum(f * (far**(-e - 2.8899129)).sum() for f, e in zip(fit, ex))
    print('7. at K_c: without loops %.7f, loops of the Ising model %.7f, of the neighbour %.7f, share %.4f; free energies %.6f and %.7f' % (tree, ising, near, near / ising, tree + ising, tree + near))
    x, w = np.polynomial.legendre.leggauss(400); th = np.pi * (np.arange(4000) + .5) / 4000; y = (x + 1) * math.log(4001) / 2; u = np.exp(y) - 1; phi = np.array([np.exp(-v * (1 - np.cos(th))).mean() for v in u])      # exp(-u) I_0(u)
    def G_d(d):                                                                 # d times the integral of (exp(-u) I_0(u))^d over u, with the tail beyond 4000
        return d * ((w * phi**d * (u + 1)).sum() * math.log(4001) / 2 + (2 * math.pi)**(-d / 2) * (4000**(1 - d / 2) / (d / 2 - 1) + d / 8 * 4000**(-d / 2) / (d / 2)))
    g = lambda q: math.gamma(q / 24); print('8. G_3 = %.10f, from the Gamma function %.10f' % (G_d(3), 6**.5 / (32 * math.pi**3) * g(1) * g(5) * g(7) * g(11)))
    for d in range(3, 13): print('   d = %2d: G_d = %.6f, the Ising model is ordered for K > %.6f, no free model has a zero for K < %.6f' % (d, G_d(d), G_d(d) / 2 / d, math.atanh(1 / limit(2 * d))))
    tree_ = lambda K: math.log(2) + 3 * math.log(math.cosh(K)); wave = lambda K: float(.5 * np.log(D(math.tanh(K), c[:, None, None], c[None, :, None], c[None, None, :])).mean())
    for k in (.10, .15, .20):
        r = (math.tanh(k) / t)**2; loops = (a * r**m).sum() + sum(f * (far**(-e - 2.8899129) * r**far).sum() for f, e in zip(fit, ex)); print('9. K = %.2f: the neighbour contains %.1f %% of the part of the loops' % (k, 100 * wave(k) / loops))
    print('   independent layers at K_c: %.6f' % (tree + .5 * np.log((1 + t * t)**2 - 2 * t * (1 - t * t) * (c[:, None] + c[None])).mean()))
    lo, hi = .275, .30
    for _ in range(40): mid = (lo + hi) / 2; lo, hi = (mid, hi) if tree_(mid) + wave(mid) > 3 * mid else (lo, mid)
    print('   the floor is above 3K for K < %.4f' % lo)
    lo, hi = 0., 1.
    for _ in range(60): mid = (lo + hi) / 2; lo, hi = (mid, hi) if mid**3 + mid**2 + mid < 1 else (lo, mid)
    print('   Camp (1973), x^3 + x^2 + x = 1 with x = exp(-2K): K = %.5f; the neighbour: K* = %.6f' % (-math.log(lo) / 2, .5 * math.log(1 + 1 / R2)))
