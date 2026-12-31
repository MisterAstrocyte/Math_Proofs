"""Checks for the paper "What can be proved about the three-dimensional Ising model? Theorems for a list of open problems".
Needs numpy, sympy and the files cube5.txt, cube4_field.txt and wall_bonds.txt in the same folder. About one minute:   python3 check_theorems.py

 1  a gauge force on one face of a cube: the whole gauge theory against the magnet with one additional term (Theorem 2)
 2  the certificates for the Galois groups of the zeros (Theorem 5)
 3  the first zero between its two bounds (Theorem 6)
 4  the divisibility of all known coefficients (Theorem 8)
 5  the simplest fractions for the exponents (Section 5.2)
 6  the formula with three couplings, exactly (Theorem 10)
 7  the wall: the inequality for fixed t_i on random networks, and the limits for the blocks, with two ways to solve the plane (Theorem 11)
 8  loops and coins against random clusters (Proposition 12)
 9  the sharper inequality for four spins on random networks (Theorem 13)
"""
import os; os.environ.setdefault('OMP_NUM_THREADS', '1')
import itertools, math, cmath, time, sys
from collections import defaultdict
from fractions import Fraction as Fr
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); rng = np.random.default_rng(271226); Kc = .221654626

# ---------------------------------------------------------------- 1
def gauge_force():
    """atoms = corners of a cube, bonds = its edges, one point for each atom, two colours, SO(2)"""
    w = np.exp(2j * np.pi / 3); U = lambda c: np.array([1, -w**c]); W = lambda c: np.array([1, -w**(-c)]); k = 2
    atoms = list(itertools.product((0, 1), repeat=3)); idx = {v: i for i, v in enumerate(atoms)}; bonds = []
    for v in atoms:
        if sum(v) % 2 == 0:
            for c in range(3): u = list(v); u[c] ^= 1; bonds.append((idx[v], idx[tuple(u)], c))
    def pfaffian(A):
        A = A.copy(); B, n = A.shape[:2]; pf = np.ones(B, complex); r = np.arange(B)
        for i in range(0, n - 1, 2):
            p = np.argmax(np.abs(A[:, i, i + 1:]), axis=1) + i + 1
            t = A[r, i + 1, :].copy(); A[:, i + 1, :] = A[r, p, :]; A[r, p, :] = t; t = A[r, :, i + 1].copy(); A[:, :, i + 1] = A[r, :, p]; A[r, :, p] = t
            pf *= np.where(p == i + 1, 1, -1) * A[:, i, i + 1]; x = A[:, i, i + 2:] / A[:, i, i + 1][:, None]; y = A[:, i + 1, i + 2:]
            A[:, i + 2:, i + 2:] += y[:, :, None] * x[:, None, :] - x[:, :, None] * y[:, None, :]
        return pf
    def action(points, js, T, theta):
        B = len(theta); pos = {v: i for i, v in enumerate(points)}; n = len(points) * 4; A = np.zeros((B, n, n), complex); q = lambda x, a, s: (pos[x] * k + a) * 2 + s
        for x in points:
            for a in range(k): A[:, q(x, a, 0), q(x, a, 1)] += 1; A[:, q(x, a, 1), q(x, a, 0)] -= 1
        for j in js:
            x, y, c = bonds[j]; kap = 1j / np.sqrt(3) * T[j]**(1 / k); u = kap * np.array([U(c)[1], -U(c)[0]]); v = W(c); cs, sn = np.cos(theta[:, j]), np.sin(theta[:, j]); O = [[cs, -sn], [sn, cs]]
            for a, b, s, t in itertools.product(range(2), repeat=4): z = u[s] * O[a][b] * v[t]; A[:, q(x, a, s), q(y, b, t)] += z; A[:, q(y, b, t), q(x, a, s)] -= z
        return A, q
    face = [j for j, (x, y, c) in enumerate(bonds) if atoms[x][2] == 0 and c != 2]; legs = [j for j, b in enumerate(bonds) if b[2] == 2]; inner = [i for i, v in enumerate(atoms) if v[2] == 0]; outer = [i for i, v in enumerate(atoms) if v[2] == 1]
    sign, cur, rest = {}, bonds[face[0]][0], list(face)
    while rest:
        for j in rest:
            x, y, c = bonds[j]
            if cur in (x, y): sign[j] = 1 if cur == x else -1; cur = y if cur == x else x; rest.remove(j); break
    seen, tree = {0}, []
    while len(seen) < 8:
        for j, (x, y, c) in enumerate(bonds):
            if (x in seen) != (y in seen): seen |= {x, y}; tree.append(j)
    free = [j for j in range(12) if j not in tree]; m = 48; spins = np.array(list(itertools.product((1, -1), repeat=8)))
    def whole(beta, T):                                             # matrices: 1 on a tree, signs on bonds away from the force, a fine grid of angles on the face
        th = np.zeros((int(np.prod([m if j in face else 2 for j in free])), 12)); th[:, free] = np.array(list(itertools.product(*[2 * np.pi * np.arange(m) / m if j in face else (0, np.pi) for j in free])))
        return (np.exp(beta * np.cos(sum(sign[j] * th[:, j] for j in face))) * pfaffian(action(range(8), range(12), T, th)[0])).mean()
    def part(beta, T, out, force):                                  # integral over the four points of the face; out: spins of the four outer atoms
        th = np.zeros((m, 12)); th[:, face[0]] = 2 * np.pi * np.arange(m) / m * sign[face[0]]; A, q = action(inner, face, T, th)
        for j in legs:
            x, y, c = bonds[j]; first = x in inner; me, other = (x, y) if first else (y, x); kap = 1j / np.sqrt(3) * T[j]**(1 / k)
            sp = kap * np.array([U(c)[1], -U(c)[0]]) if first else W(c); g = 1j * np.sqrt(3) * w**(-c) if first else kap**2 * 1j * np.sqrt(3) * w**c; J = 1j * g * out[outer.index(other)]
            for s, t in itertools.product(range(2), repeat=2): z = J * sp[s] * sp[t]; A[:, q(me, 0, s), q(me, 1, t)] += z; A[:, q(me, 1, t), q(me, 0, s)] -= z
        return ((np.exp(beta * np.cos(2 * np.pi * np.arange(m) / m)) - 1 if force else np.ones(m)) * pfaffian(A)).mean()
    worst = im = odd = 0
    for _ in range(6):
        T = rng.uniform(.05, .95, 12); beta = rng.uniform(-1.5, 1.5); A = {s: part(beta, T, s, True) / part(beta, T, s, False) for s in itertools.product((1, -1), repeat=4)}
        im = max(im, max(abs(v.imag) for v in A.values())); odd = max(odd, max(abs(A[s] - A[tuple(-x for x in s)]) for s in A)); f = np.ones(256)
        for j, (x, y, c) in enumerate(bonds): f = f * (1 + T[j] * spins[:, x] * spins[:, y])
        z = whole(beta, T); r = (f * np.array([1 + A[tuple(s)].real for s in spins[:, outer]])).sum() / 256; worst = max(worst, abs(z / r - 1))
    print('1. force on one face, 6 random cases: relative difference %.1e; additional term: imaginary part %.1e, odd part %.1e' % (worst, im, odd))

# ---------------------------------------------------------------- polynomials modulo p
def trim(a):
    while a and a[-1] == 0: a.pop()
    return a
def add(a, b, p): n = max(len(a), len(b)); return trim([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)])
def mul(a, b, p):
    if not a or not b: return []
    return trim([int(v) % p for v in np.convolve(np.array(a, dtype=object), np.array(b, dtype=object))])
def div(a, b, p):
    a = a[:]; inv = pow(b[-1], -1, p); q = [0] * max(0, len(a) - len(b) + 1)
    while len(a) >= len(b):
        c = a[-1] * inv % p; s = len(a) - len(b); q[s] = c
        for i, x in enumerate(b): a[s + i] = (a[s + i] - c * x) % p
        trim(a)
    return q, a
def gcd(a, b, p):
    while b: a, b = b, div(a, b, p)[1]
    return [x * pow(a[-1], -1, p) % p for x in a]
def factor_degrees(f, p):
    """degrees of the irreducible factors modulo p; None if a factor is repeated or the degree falls"""
    d = trim([i * x % p for i, x in enumerate(f)][1:]); out = []; h = [0, 1]; g = f; k = 0
    if not d or len(gcd(f, d, p)) > 1: return None
    while len(g) - 1 >= 2 * (k + 1):
        k += 1; e, b, r = p, h, [1]
        while e:
            if e & 1: r = div(mul(r, b, p), g, p)[1]
            b = div(mul(b, b, p), g, p)[1]; e >>= 1
        h = r; u = gcd(g, add(h, [0, p - 1], p), p)
        if len(u) > 1: out += [k] * ((len(u) - 1) // k); g = div(g, u, p)[0]; h = div(h, g, p)[1]
    return sorted(out + ([len(g) - 1] if len(g) > 1 else []), reverse=True)
def cube(L, p, x, periodic=False):
    """sum over states of x^(unequal bonds) z^(spins down) modulo p, layer by layer; coefficients in z"""
    n = L * L; S = 1 << n; s = np.arange(S); bit = [(s >> i) & 1 for i in range(n)]; e = np.zeros(S, int)
    for a in range(L):
        for b in range(L):
            i = a * L + b
            if b + 1 < L or periodic: e += bit[i] ^ bit[a * L + (b + 1) % L]
            if a + 1 < L or periodic: e += bit[i] ^ bit[(a + 1) % L * L + b]
    w = np.array([pow(x, int(k), p) for k in range(e.max() + 1)])[e]; down = sum(bit); N = L**3
    def layer(v):
        r = np.zeros_like(v)
        for d in range(n + 1): r[..., down == d, d:] = v[..., down == d, :N + 1 - d]
        return r * w[:, None] % p
    def up(v):
        for i in range(n): q = v.reshape(*v.shape[:-2], -1, 2, 1 << i, N + 1); v = np.stack([q[..., 0, :, :] + x * q[..., 1, :, :], x * q[..., 0, :, :] + q[..., 1, :, :]], -3).reshape(v.shape) % p
        return v
    if periodic: v = np.zeros((S, S, N + 1), int); v[s, s, 0] = 1
    else: v = np.zeros((S, N + 1), int); v[:, 0] = 1
    v = layer(v)
    for _ in range(L - 1): v = layer(up(v))
    return [int(c) % p for c in (up(v)[s, s].sum(0) if periodic else v.sum(0))]
def in_y(c, p):
    """palindromic polynomial in z -> polynomial in y = z + 1/z, after division by z + 1 if the degree is odd"""
    if len(c) % 2 == 0: c, r = div(c, [1, 1], p); assert not r
    n = (len(c) - 1) // 2; assert c == c[::-1]; Q = [c[n]]; a, b = [2], [0, 1]
    for k in range(1, n + 1): Q = add(Q, [c[n + k] * v % p for v in b], p); a, b = b, add(mul([0, 1], b, p), [(-v) % p for v in a], p)
    return Q
def galois():
    cases = {'3x3x3 free': [(p, in_y(cube(3, p, pow(2, -1, p)), p)) for p in (41, 67, 83)], '3x3x3 periodic': [(p, in_y(cube(3, p, pow(2, -1, p), True), p)) for p in (17, 13)],
             '4x4x4 free': [(p, in_y(cube(4, p, pow(2, -1, p)), p)) for p in (1009, 1151)], '5x5x5 free': []}
    data = defaultdict(list)
    for l in open(os.path.join(HERE, 'cube5.txt')):
        if l[0] != '#': p, y, q = map(int, l.split()); data[p].append((y, q))
    pts = list(itertools.product(range(5), repeat=3)); near = lambda a, b: sum(abs(i - j) for i, j in zip(a, b)) == 1; deg = [sum(0 <= c + e < 5 for c in v for e in (1, -1)) for v in pts]
    for p, d in data.items():
        xs = [y for y, _ in d]; c = [q for _, q in d]                 # Newton's interpolation
        for j in range(1, len(d)):
            for i in range(len(d) - 1, j - 1, -1): c[i] = (c[i] - c[i - 1]) * pow(xs[i] - xs[i - j], -1, p) % p
        Q = [c[-1]]
        for i in range(len(d) - 2, -1, -1): Q = add(mul(Q, [-xs[i] % p, 1], p), [c[i]], p)
        x = pow(2, -1, p); n = len(Q) - 1; Z = [0] * (2 * n + 1)          # back to z, and compare with a direct count of the states with one and two spins down
        for k, q in enumerate(Q):
            for j in range(k + 1): Z[n + k - 2 * j] = (Z[n + k - 2 * j] + q * math.comb(k, j)) % p
        Z = mul(Z, [1, 1], p); one = sum(pow(x, k, p) for k in deg) % p; two = sum(pow(x, deg[i] + deg[j] - 2 * near(pts[i], pts[j]), p) for i in range(125) for j in range(i)) % p
        assert n == 62 and Z[:3] == [1, one, two]; cases['5x5x5 free'].append((p, Q))
    prime = lambda n: n > 1 and all(n % k for k in range(2, int(n**.5) + 1))
    for name, L in cases.items():
        pat = {p: factor_degrees(Q, p) for p, Q in L}; n = sum(L and pat[L[0][0]]); possible = None
        for d in pat.values():
            s = {0}
            for k in d: s |= {a + k for a in s}
            possible = s if possible is None else possible & s
        cyc = [k for d in pat.values() for k in d if prime(k) and n / 2 < k <= n - 3]; odd = [p for p, d in pat.items() if (n - len(d)) % 2]
        print('2. %-15s n = %d, factors %s; transitive: %s, prime cycle: %s, odd permutation for p = %s -> S_%d: %s' % (name, n, pat, possible == {0, n}, cyc, odd, n, possible == {0, n} and bool(cyc) and bool(odd)))

# ---------------------------------------------------------------- 3
def first_zero():
    g4 = np.array([float(l.split()[1]) for l in open(os.path.join(HERE, 'cube4_field.txt')) if l[0] != '#'])
    def direct(L):                                                   # periodic cube, L = 2 or 3, sum over all states in layers
        n = L * L; S = 1 << n; s = np.arange(S); sp = 1 - 2 * ((s[:, None] >> np.arange(n)) & 1); E = sum(sp[:, a * L + b] * (sp[:, a * L + (b + 1) % L] + sp[:, (a + 1) % L * L + b]) for a in range(L) for b in range(L))
        V = np.exp(Kc * (sp @ sp.T)); w = np.exp(Kc * E); down = (n - sp.sum(1)) // 2; N = L**3; g = np.zeros(N + 1)
        for th in range(N + 1):                                         # Fourier transform in the number of spins down
            q = np.exp(2j * np.pi * th / (N + 1) * down) * w; T = V * q[None]; t = np.trace(np.linalg.matrix_power(T, L)); g = g + (t * np.exp(-2j * np.pi * th * np.arange(N + 1) / (N + 1))).real / (N + 1)
        return g
    for name, g in (('2x2x2', direct(2)), ('3x3x3', direct(3)), ('4x4x4', g4)):
        N = len(g) - 1; g = (g + g[::-1]) / 2 / g.sum(); M = N - 2 * np.arange(N + 1); m2, m4 = (g * M**2).sum(), (g * M**4.).sum(); F = lambda a: (g * np.cos(M * a)).sum(); x = np.linspace(0, np.pi / 2, 100001); v = np.zeros(len(x))
        for i in range(0, len(x), 5000): v[i:i + 5000] = np.cos(np.outer(x[i:i + 5000], M)) @ g
        z = []
        for i in np.where(v[:-1] * v[1:] < 0)[0]:
            a, b = x[i], x[i + 1]
            for _ in range(60): c = (a + b) / 2; a, b = (c, b) if F(a) * F(c) > 0 else (a, c)
            z.append((a + b) / 2)
        s = 1 / np.sin(np.array(z))**2; S1 = 2 * s.sum() + N % 2; S2 = 2 * (s**2).sum() + N % 2; r = math.sqrt(m2)
        print('3. %s at K_c: %d zeros; sums %.6f = %.6f and %.5f = %.5f; a_1 sqrt<M^2> = %.4f between %.4f and %.4f' % (name, 2 * len(z) + N % 2, S1, m2, S2, (3 * m2**2 - m4 + 4 * m2) / 6, z[0] * r, math.asin((S2 / 2)**-.25) * r, math.asin((S2 / S1)**-.5) * r))
    print('   large cubes with <M^4>/<M^2>^2 = 1.6036: between %.3f and %.3f' % ((12 / 1.3964)**.25, (6 / 1.3964)**.5))

# ---------------------------------------------------------------- 4
def divisibility():
    warm = [1, 0, 3, 22, 192, 2046, 24853, 329334, 4649601, 68884356, 1059830112, 16809862992, 273374177222, 4539862959852, 76744615270821, 1317316023432372, 22913901542478978, 403242080061821802, 7169757254509112094, 128654570700129670404, 2327634530912450464791, 42424918919225263486322, 778469235834728913157632, 14371906938404203811137770]
    cold = [1, 0, 0, 1, 0, 3, -3, 15, -30, 101, -261, 807, -2308, 7065, -21171, 65337, -200934, 627249, -1962034, 6192066, -19610346, 62482527, -199807110, 641837193, -2068695927, 6691611633, -21710041944, 70645706963, -230488840446, 753903842400, -2471624380458, 8120879664294, -26736570257010]
    mag = [1, 0, 0, -2, 0, -12, 14, -90, 192, -792, 2148, -7716, 23262, -79512, 252054, -846628, 2753520, -9205800, 30371124, -101585544, 338095596, -1133491188, 3794908752, -12758932158, 42903505030, -144655483440, 488092130664, -1650000819068, 5583090702798, -18918470423736, 64167341172984, -217893807812346, 740578734923544]
    chi = [1, 6, 30, 150, 726, 3510, 16710, 79494, 375174, 1769686, 8306862, 38975286, 182265822, 852063558, 3973784886, 18527532310, 86228667894, 401225368086, 1864308847838, 8660961643254, 40190947325670, 186475398518726, 864404776466406, 4006394107568934, 18554916271112254, 85923704942057238]
    def logder(a):
        c = [0] * len(a)
        for n in range(1, len(a)): c[n] = n * a[n] - sum(c[k] * a[n - k] for k in range(1, n))
        return c
    print('4. t Lambda\'/Lambda up to t^46, multiples of 12:', all(2 * v % 12 == 0 for v in logder(warm)), '; chi up to t^25, multiples of 6 unless 3 | n:', all(v % 6 == 0 for n, v in enumerate(chi) if n % 3),
          '; magnetization up to u^32, the same:', all(v % 6 == 0 for n, v in enumerate(mag) if n % 3), '; cold partition function up to u^32, multiples of 3 unless 3 | n:', all(v % 3 == 0 for n, v in enumerate(cold) if n % 3))

# ---------------------------------------------------------------- 5
def fractions():
    def simplest(lo, hi):
        a = lo.numerator // lo.denominator
        if Fr(a) >= lo: return Fr(a)
        if a + 1 <= hi: return Fr(a + 1)
        return a + 1 / simplest(1 / (hi - a), 1 / (lo - a))
    s0, ds, e0, de = Fr(5181488023, 10**10), Fr(33, 10**10), Fr(1412625255, 10**9), Fr(40, 10**9)    # Chang et al., 17 December 2026
    for name, f in (('gamma', lambda s, e: (3 - 2 * s) / (3 - e)), ('alpha', lambda s, e: 2 - 3 / (3 - e)), ('nu', lambda s, e: 1 / (3 - e))):
        v = [f(s0 + a * ds, e0 + b * de) for a in (-1, 1) for b in (-1, 1)]; q = simplest(min(v), max(v)); print('5. %s between %.10f and %.10f, simplest fraction %s' % (name, min(v), max(v), q))

# ---------------------------------------------------------------- 6
def three_couplings():
    import sympy as S
    W = cmath.exp(1j * math.pi / 4); V = W.conjugate(); M = np.array([[0, -1, -W, -W, -1, -1], [1, 0, V, -V, 1, -1], [W, -V, 0, -1, 1j, -1], [W, V, 1, 0, 1, -1j], [1, -1, -1j, -1, 0, -1], [1, 1, 1, 1j, 1, 0]])   # the pair weights of the neighbour
    SIDE = [1, -1] * 3; OPP = [1, 0, 3, 2, 5, 4]; STEP = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
    def times(a, b):
        c = [0] * 8
        for i, u in enumerate(a):
            for j, v in enumerate(b): c[i + j] += u * v
        return tuple(c[i] - c[i + 4] for i in range(4))                        # numbers in Z[w], w = exp(i pi/4)
    U = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]; U += [tuple(-q for q in x) for x in U]; num = lambda c: U[round(cmath.phase(c) / (math.pi / 4)) % 8]; out = defaultdict(lambda: (0, 0, 0, 0))
    for pm in itertools.permutations(range(6)):
        if any(pm[i] == i for i in range(6)): continue
        sg, seen = 1, [0] * 6
        for i in range(6):
            j, n = i, 0
            while not seen[j]: seen[j] = 1; j = pm[j]; n += 1
            if n and n % 2 == 0: sg = -sg
        free = [i for i in range(6) if pm[i] == OPP[i]]
        for r in range(len(free) + 1):
            for J in itertools.combinations(free, r):
                c, h = (1, 0, 0, 0), [0, 0, 0]
                for i in range(6):
                    if i in J: c = times(c, U[0] if SIDE[i] == 1 else U[4])
                    else: c = times(c, num(M[i, pm[i]])); h[i // 2] += 1; h[pm[i] // 2] += 1
                key = (*h, *(sum(STEP[i][k] for i in J) for k in range(3))); out[key] = tuple(u + sg * v for u, v in zip(out[key], c))
    out = {k: v for k, v in out.items() if any(v)}; assert all(v[2] == 0 and v[1] == -v[3] and all(x % 2 == 0 for x in k[:3]) for k, v in out.items())
    T = S.symbols('T1:4'); c = S.symbols('c1:4'); q = S.sqrt(2); D = 0
    for k, v in out.items():
        if min(k[3:]) >= 0: D += (v[0] + v[1] * q) * S.prod(T[i]**(k[i] // 2) for i in range(3)) * S.prod(2 * c[i] for i in range(3) if k[3 + i])
    P = lambda a, b, d: 1 - (a + b + d) - (a * b + b * d + d * a) - (4 * q - 5) * a * b * d
    E = sum(S.prod((1 + e[i] * c[i]) / 2 for i in range(3)) * P(*(e[i] * T[i] for i in range(3)))**2 for e in itertools.product((1, -1), repeat=3))
    print('6. determinant of the 6x6 matrix = D, exactly:', S.simplify(S.expand(D - E)) == 0, '; T3 = 0 gives Onsager:', S.simplify(S.expand(E.subs(T[2], 0) - ((1 + T[0]**2) * (1 + T[1]**2) - 2 * T[0] * (1 - T[1]**2) * c[0] - 2 * T[1] * (1 - T[0]**2) * c[1]))) == 0)

# ---------------------------------------------------------------- 7
def wall():
    def means(n1, n2, J, Ks, Kt, L, f):
        A = np.array(list(itertools.product((1, -1), repeat=n1)), float); B = np.array(list(itertools.product(((1, 0), (-1, 0), (0, 1), (0, -1)), repeat=n2)), float).reshape(-1, n2, 2); s, t = B[..., 0], B[..., 1]
        E = (.5 * np.einsum('ax,xy,ay->a', A, J, A))[:, None] + (np.einsum('bi,ij,bj->b', s, Ks, s) + np.einsum('bi,ij,bj->b', t, Kt, t) + t @ f)[None] + 2 * A @ L @ s.T + (A.sum(1) * .3)[:, None]; w = np.exp(E - E.max()); w /= w.sum(); return w.sum(1) @ A
    worst = -1
    for _ in range(3000):
        n1, n2 = rng.integers(1, 5, 2); sy = lambda n: (lambda m: np.triu(m, 1) + np.triu(m, 1).T)(rng.random((n, n)) * (rng.random((n, n)) < .6) * rng.uniform(.2, 1.5))
        a = (n1, n2, sy(n1), sy(n2), sy(n2), rng.random((n1, n2)) * (rng.random((n1, n2)) < .5), rng.random(n2) * (rng.random(n2) < .5) * 2); f = a[6].copy(); f[rng.integers(n2)] += rng.uniform(.1, 6)
        worst = max(worst, (means(*a[:6], f) - means(*a)).max())
    print('7. a field on some t_i lowers the mean spins of layer 1: 3000 random networks, largest change in the wrong direction %.1e' % worst)
    def couplings(m, h, K):
        n = m * m; S = 1 << n; s = 1 - 2 * ((np.arange(S)[:, None] >> np.arange(n)) & 1); g = s.reshape(S, m, m); lay = (g[:, :, 1:] * g[:, :, :-1]).sum((1, 2)) + (g[:, 1:] * g[:, :-1]).sum((1, 2)) + g[:, 0].sum(1) + g[:, -1].sum(1) + g[:, :, 0].sum(1) + g[:, :, -1].sum(1)
        v = np.exp(K * s.sum(1)); lay = np.exp(K * lay); ep, em = math.exp(K), math.exp(-K)
        for _ in range(h):
            v = v * lay
            for i in range(n): q = v.reshape(-1, 2, 1 << i); v = np.stack([ep * q[:, 0] + em * q[:, 1], em * q[:, 0] + ep * q[:, 1]], 1).reshape(-1)
            v /= v.max()
        f = np.log(v) + np.log(v[::-1])
        for i in range(n): q = f.reshape(-1, 2, 1 << i); f = np.stack([q[:, 0] + q[:, 1], q[:, 0] - q[:, 1]], 1).reshape(-1)
        return f / S
    def kac_ward(Jx, Jy):
        P = len(Jx); ix = lambda y, x, d: 4 * ((y % P) * P + x % P) + d; A = np.zeros((4 * P * P,) * 2, complex); D = [(0, 1), (1, 0), (0, -1), (-1, 0)]
        for y, x, d in itertools.product(range(P), range(P), range(4)):
            Y, X = y + D[d][0], x + D[d][1]; J = [Jx[y, x], Jy[y, x], Jx[y, (x - 1) % P], Jy[(y - 1) % P, x]][d]
            for t in (-1, 0, 1): A[ix(y, x, d), ix(Y, X, (d + t) % 4)] = math.tanh(J) * cmath.exp(1j * math.pi / 4 * t)
        ev = np.linalg.eigvals(A); return ev[abs(ev.imag) < 1e-9].real.max()
    def torus(Jx, Jy):                                                  # (Z++ - Z+- - Z-+ - Z--) / (sum of the four), one period closed to a torus
        P = len(Jx); S = 1 << P; s = 1 - 2 * ((np.arange(S)[:, None] >> np.arange(P)) & 1); Z = {}
        for e1, e2 in itertools.product((1, -1), repeat=2):
            T, lg = np.eye(S), 0.
            for y in range(P):
                row = np.exp(sum(Jx[y, x] * (e1 if x == P - 1 else 1) * s[:, x] * s[:, (x + 1) % P] for x in range(P))); up = np.ones((1, 1))
                for x in range(P - 1, -1, -1): J = Jy[y, x] * (e2 if y == P - 1 else 1); up = np.kron(up, np.array([[math.exp(J), math.exp(-J)], [math.exp(-J), math.exp(J)]]))
                T = T @ (row[:, None] * up); q = T.max(); T /= q; lg += math.log(q)
            Z[e1, e2] = (np.trace(T), lg)
        z = {k: v[0] * math.exp(v[1] - Z[1, 1][1]) for k, v in Z.items()}; return (2 * z[1, 1] - sum(z.values())) / sum(z.values())
    def limit(m, h, rule):
        def f(K):
            J = couplings(m, h, K); Jx = np.full((m + 1, m + 1), K); Jy = Jx.copy(); used = {0}
            for y, x in itertools.product(range(m), repeat=2):
                i = y * m + x
                if x + 1 < m: A = 1 << i | 2 << i; Jx[y, x] += J[A]; used.add(A)
                if y + 1 < m: A = 1 << i | 1 << (i + m); Jy[y, x] += J[A]; used.add(A)
            rest = min((J[A] for A in range(len(J)) if A not in used and bin(A).count('1') % 2 == 0), default=0); return rule(Jx, Jy), rest
        a, b = .438, .4408
        for _ in range(34): c = (a + b) / 2; a, b = (a, c) if f(c)[0] > 0 else (c, b)
        return b, f(b)[1]
    for m, h in ((2, 1), (3, 1), (4, 1), (4, 2)): print('   blocks %dx%dx%d: localized for K > %.7f (torus) and %.7f (Kac-Ward), smallest other coupling %.2e' % (m, m, h, limit(m, h, torus)[0], *limit(m, h, lambda x, y: kac_ward(x, y) - 1)))
    Jx = np.full((6, 6), .43932); Jy = Jx.copy()                            # the 5 x 5 x 2 block at K = 0.43932, couplings from wall.c
    for l in open(os.path.join(HERE, 'wall_bonds.txt')):
        w = l.split()
        if w[0] in 'xy': (Jx if w[0] == 'x' else Jy)[int(w[1]), int(w[2])] += float(w[3])
    print('   blocks 5x5x2 at K = 0.43932: torus %.2e (positive: ordered), Kac-Ward eigenvalue %.7f' % (torus(Jx, Jy), kac_ward(Jx, Jy)))

# ---------------------------------------------------------------- 8, 9
def network(n, extra):
    B = [(i, int(rng.integers(i))) for i in range(1, n)] + [tuple(int(v) for v in rng.choice(n, 2, replace=False)) for _ in range(extra)]; return B, rng.uniform(.05, 1.2, len(B))
def clusters():
    worst = 0
    for _ in range(20):
        n = int(rng.integers(3, 6)); B, K = network(n, int(rng.integers(1, 5))); m = len(B); t = np.tanh(K); p = 1 - np.exp(-2 * K); fk = np.zeros(1 << m); lc = np.zeros(1 << m); even = []
        for w in range(1 << m):
            on = [e for e in range(m) if w >> e & 1]; root = list(range(n)); deg = [0] * n
            def find(a):
                while root[a] != a: a = root[a]
                return a
            for e in on: a, b = B[e]; deg[a] += 1; deg[b] += 1; root[find(a)] = find(b)
            fk[w] = np.prod([p[e] if w >> e & 1 else 1 - p[e] for e in range(m)]) * 2**len({find(a) for a in range(n)})
            if all(d % 2 == 0 for d in deg): even.append(w)
        for eta in even:
            for w in range(1 << m):
                if w & eta == eta: lc[w] += np.prod([t[e] if w >> e & 1 else 1 - t[e] for e in range(m) if not eta >> e & 1]) * np.prod([t[e] for e in range(m) if eta >> e & 1])
        worst = max(worst, np.abs(fk / fk.sum() - lc / lc.sum()).max())
    print('8. loops and coins against random clusters, 20 random networks: largest difference of a probability %.1e' % worst)
def four_spins():
    slack, gain = 1e9, []
    for _ in range(3000):
        n = int(rng.integers(4, 9)); B, K = network(n, int(rng.integers(0, 10))); s = np.array(list(itertools.product((1, -1), repeat=n)))
        def corr(keep):
            E = sum((k * s[:, i] * s[:, j] for (i, j), k in zip(B, K) if i in keep and j in keep), np.zeros(len(s))); w = np.exp(E - E.max()); w /= w.sum(); return lambda *a: float((w * s[:, list(a)].prod(1)).sum())
        b, c, d, x = map(int, rng.choice(n, 4, replace=False)); f = corr(range(n)); g = corr([i for i in range(n) if i not in (c, d)])
        U = f(b, c, d, x) - f(b, c) * f(d, x) - f(b, d) * f(c, x) - f(b, x) * f(c, d); new = -2 * (f(c, d) * f(b, x) - (f(c, d) - f(c, b) * f(b, d)) * g(b, x)); old = -2 * f(b, c) * f(b, d) * f(b, x)
        slack = min(slack, new - U); assert new <= old + 1e-12
        if old - U > 1e-4: gain.append((old - new) / (old - U))
    print('9. inequality for four spins, 3000 random networks: right side minus left side at least %.1e; it closes %.0f%% of the gap that GHS leaves, on average' % (slack, 100 * np.mean(gain)))

if __name__ == '__main__':
    for f in (gauge_force, galois, first_zero, divisibility, fractions, three_couplings, wall, clusters, four_spins): t0 = time.time(); f(); print('   (%.0f s)' % (time.time() - t0), flush=True)
