# Checks for the paper "Different magnets in space with provably equal critical exponents". Python 3 with numpy, about one minute.
#   python3 check.py > check_out.txt        (run it in this folder; it reads disorder_data.txt and disorder_more.txt)
import itertools, math, random
from fractions import Fraction as F
import numpy as np
random.seed(20261228)
KC = 0.221654626                      # measured value for the cubic lattice, used only for the numbers in the tables

def states(n): return list(itertools.product((1, -1), repeat=n))

# An element with two ends: atoms 0 and 1 are the ends, 2.. are inner atoms. bonds = list (i, j, strength), mom = moments of the inner atoms
def element(kind):
    if kind == 'bond':    return (0, [(0, 1, 1)], [])
    if kind == 'chain2':  return (1, [(0, 2, 1), (2, 1, 1)], [1])
    if kind == 'chain3':  return (2, [(0, 2, 1), (2, 3, 1), (3, 1, 1)], [1, 1])
    if kind == 'double2': return (2, [(0, 2, 1), (2, 1, 1), (0, 3, 1), (3, 1, 1)], [1, 1])
    if kind == 'lopsided':return (3, [(0, 2, 1), (2, 1, 1), (0, 3, 1), (0, 4, 1), (3, 4, 1)], [1, 1, 1])
    if kind == 'ladder':  return (4, [(0, 2, 1), (0, 3, 1), (2, 3, 1), (2, 4, 1), (3, 5, 1), (4, 5, 1), (4, 1, 1), (5, 1, 1)], [1, 1, 1, 1])
    if kind == 'tetra':   return (2, [(0, 2, 1), (0, 3, 1), (1, 2, 1), (1, 3, 1), (2, 3, 1), (0, 1, 1)], [1, 1])
KINDS = ['bond', 'chain2', 'chain3', 'double2', 'lopsided', 'ladder', 'tetra']

def random_element():
    m = random.choice([0, 1, 1, 2, 2, 3])
    atoms = m + 2
    bonds = [(i, j, random.choice([0, 1, 1, 2])) for i in range(atoms) for j in range(i)]
    if m == 0: bonds = [(0, 1, 1)]
    return (m, bonds, [random.choice([0, 1, 1]) for _ in range(m)])

def w_exact(el, x, y, s, t):           # weight of the ends s, t;  x = e^K, y = e^h rational
    m, bonds, mom = el; tot = F(0)
    for inner in states(m):
        q = (s, t) + inner
        tot += x ** sum(c * q[i] * q[j] for i, j, c in bonds) * y ** sum(a * b for a, b in zip(mom, inner))
    return tot

# ---------- 1. the field sandwich (Proposition 8) with exact fractions ----------
def theorem1(trials):
    tests = 0; worst = None; equal = 0
    for _ in range(trials):
        n = random.choice([2, 3, 4, 5])
        edges = [(i, random.randrange(i)) for i in range(1, n)]
        for i in range(n):
            for j in range(i):
                if (i, j) not in edges and random.random() < 0.4: edges.append((i, j))
        els = [random_element() for _ in edges]
        x = random.choice([F(9, 8), F(5, 4), F(3, 2), F(2), F(3)]); y = random.choice([F(1), F(11, 10), F(5, 4), F(2), F(4)])
        plus = [random.random() < 0.15 for _ in range(n)]             # some atoms may be held up (walls)
        load = [sum(sum(e[2]) for (a, b), e in zip(edges, els) if v in (a, b)) for v in range(n)]
        full = [{(s, t): w_exact(e, x, y, s, t) for s in (1, -1) for t in (1, -1)} for e in els]
        zero = [{(s, t): w_exact(e, x, F(1), s, t) for s in (1, -1) for t in (1, -1)} for e in els]
        A1, B, A2 = {}, {}, {}
        for s in states(n):
            if any(p and q < 0 for p, q in zip(plus, s)): continue
            u0 = F(1); u1 = F(1)
            for (a, b), f0, f1 in zip(edges, zero, full): u0 *= f0[s[a], s[b]]; u1 *= f1[s[a], s[b]]
            A1[s] = u0 * y ** sum(s); B[s] = u1 * y ** sum(s); A2[s] = u0 * y ** sum(q * (1 + l) for q, l in zip(s, load))
        fs = [lambda s, v=v: F(s[v]) for v in range(n)] + [lambda s: F(int(min(s) > 0)), lambda s: F(int(max(s) > 0)), lambda s: F(int(sum(s) > 0))]
        thr = random.randint(-n, n); wt = [random.randint(0, 3) for _ in range(n)]
        fs.append(lambda s: F(int(sum(a * b for a, b in zip(wt, s)) > thr)))
        for f in fs:
            m = [sum(W[s] * f(s) for s in W) / sum(W.values()) for W in (A1, B, A2)]
            assert m[0] <= m[1] <= m[2], (edges, els, x, y, m)
            tests += 1; equal += (m[0] == m[1] == m[2])
    print(f'1. field sandwich, exact fractions: {tests} inequalities A(h) <= B(h) <= A((1+load)h) on {trials} random magnets, 0 violated ({equal} are equalities: h = 0 or no inner moment)')

# ---------- 2. effective coupling of an element ----------
def logw(el, K, h, s, t):
    m, bonds, mom = el; v = []
    for inner in states(m):
        q = (s, t) + inner
        v.append(K * sum(c * q[i] * q[j] for i, j, c in bonds) + h * sum(a * b for a, b in zip(mom, inner)))
    v = np.array(v); M = v.max(); return M + math.log(np.exp(v - M).sum())
def eff(el, K, h):                      # J, field on end a, field on end b
    pp, pm, mp, mm = (logw(el, K, h, s, t) for s, t in ((1, 1), (1, -1), (-1, 1), (-1, -1)))
    return (pp + mm - pm - mp) / 4, (pp + pm - mp - mm) / 4, (pp + mp - pm - mm) / 4
def Jf(el, K): return eff(el, K, 0)[0]
def dJ(el, K, d=1e-5): return (Jf(el, K + d) - Jf(el, K - d)) / (2 * d)
def dB(el, K, d=1e-4): return [(eff(el, K, d)[i] - eff(el, K, -d)[i]) / (2 * d) for i in (1, 2)]

def lemma1(trials):
    r = [0, 0, 0, 1e9]
    for _ in range(trials):
        el = random_element(); n = sum(el[2])
        if n == 0: continue
        K = random.uniform(0.02, 1.5); h = random.uniform(0.01, 1.5)
        J0 = Jf(el, K); J, b1, b2 = eff(el, K, h); d1, d2 = dB(el, K)
        assert abs(J - J0) <= n * n * h * h / 4 + 1e-12
        assert -1e-12 <= min(b1, b2) and max(b1, b2) <= n * h + 1e-12
        assert max(abs(b1 - d1 * h), abs(b2 - d2 * h)) <= n ** 3 * h ** 3 / 3 + 1e-6
        r[0] = max(r[0], abs(J - J0) / (n * n * h * h / 4)); r[1] = max(r[1], max(b1, b2) / (n * h)); r[2] = max(r[2], max(abs(b1 - d1 * h), abs(b2 - d2 * h)) / (n ** 3 * h ** 3 / 3)); r[3] = min(r[3], J0 - J)
    print(f'2. one element in a field, {trials} random elements: largest use of the bounds  coupling {r[0]:.3f}, field {r[1]:.3f}, cubic term {r[2]:.3f} (1 = bound reached); smallest J(K,0)-J(K,h) = {r[3]:.2e}')

# ---------- 3. local tuning: slopes ----------
def tune(el, target=KC, Kstar=None):     # factor r with J(r K*) = K_c, for K* = K_c
    lo, hi = 1e-6, 200.0
    for _ in range(200):
        mid = (lo + hi) / 2
        if Jf(el, mid) < target: lo = mid
        else: hi = mid
    return (lo + hi) / 2
def table():
    print('3. networks tuned to the measured K_c (K* = K_c): factor r of the strengths, slope a = dJ/dK at K*, field on each end, field factor c = 1 + 3 (sum of the two)')
    out = {}
    for k in KINDS:
        el = element(k); k1 = tune(el); r = k1 / KC; a = r * dJ(el, k1); b = dB(el, k1)
        out[k] = (r, a, b)
        print(f'     {k:9s} inner atoms {el[0]}   r = {r:.5f}   a = {a:.5f}   fields {b[0]:.4f} h, {b[1]:.4f} h   c = {1 + 3 * (b[0] + b[1]):.4f}')
    return out

# ---------- 4. Theorem 1 on small periodic boxes: a different tuned network on every bond ----------
def ising(n, edges, Js, H):             # magnetization of every atom, exact sum
    S = np.array(states(n)); e = S @ np.asarray(H, float)
    for (a, b), J in zip(edges, Js): e = e + J * S[:, a] * S[:, b]
    w = np.exp(e - e.max()); return (w[:, None] * S).sum(0) / w.sum()
def decorated(n, edges, els, K, h):
    J, H = [], np.full(n, float(h))
    for (a, b), e in zip(edges, els):
        j, f, g = eff(e, K, h); J.append(j); H[a] += f; H[b] += g
    return ising(n, edges, J, H)
def cube(l):                             # periodic box l[0] x l[1] x l[2]
    idx = {p: i for i, p in enumerate(itertools.product(*map(range, l)))}
    E = []
    for p, i in idx.items():
        for d in range(3):
            if l[d] == 1: continue
            q = list(p); q[d] = (q[d] + 1) % l[d]; E.append((i, idx[tuple(q)]))
    return len(idx), E
def scaled(el, r): return (el[0], [(i, j, c * r) for i, j, c in el[1]], el[2])
def theorem2(trials, tab):
    n, E = cube((2, 2, 2)); cnt = 0; m1 = 9; m2 = 9
    tuned = {k: scaled(element(k), tab[k][0]) for k in KINDS}
    for _ in range(trials):
        els = [tuned[random.choice(KINDS)] for _ in E]
        load = [sum(sum(e[2]) for (a, b), e in zip(E, els) if v in (a, b)) for v in range(n)]; nb = max(load)
        K = KC * random.uniform(0.3, 1.9); h = 10 ** random.uniform(-3, 0.3)
        Js = [Jf(e, K) for e in els]; m = decorated(n, E, els, K, h)
        lo = ising(n, E, [min(Js)] * len(E), [h] * n)[0]; hi = ising(n, E, [max(Js)] * len(E), [(1 + nb) * h] * n)[0]
        assert lo <= m.min() + 1e-13 and m.max() <= hi + 1e-13
        cnt += n; m1 = min(m1, m.min() / lo); m2 = min(m2, hi / m.max())
    print(f'4. disordered magnets with local tuning, box 2x2x2: {cnt} magnetizations inside the sandwich, 0 outside (closest ratios {m1:.6f} and {m2:.6f})')

# ---------- 5. Theorem 3: one network everywhere ----------
def theorem3(trials):
    cnt = 0; use = 0
    for _ in range(trials):
        l = random.choice([(2, 2, 2), (3, 2, 1), (3, 3, 1), (4, 1, 1), (2, 2, 1)]); n, E = cube(l)
        el = element(random.choice(KINDS[1:])) if random.random() < 0.5 else random_element()
        nn = sum(el[2]); z = 2 * sum(1 for d in l if d > 1)
        if nn == 0: continue
        K = random.uniform(0.05, 1.2); h = 10 ** random.uniform(-4, -0.3)
        d1, d2 = dB(el, K); c = 1 + (z // 2) * (d1 + d2)
        mB = decorated(n, E, [el] * len(E), K, h)[0]; mA = ising(n, E, [Jf(el, K)] * len(E), [c * h] * n)[0]
        th = z * nn ** 2 * h * (0.25 + nn * h / 3)
        assert abs(mB / mA - 1) <= th + 1e-9, (l, el, K, h, mB / mA - 1, th)
        cnt += 1; use = max(use, abs(mB / mA - 1) / th)
    print(f'5. one element everywhere: |M_B/M_A - 1| <= theta(h) in {cnt} finite boxes, 0 violated, largest use of the bound {use:.3f}')

# ---------- 6. a stronger bond against a field (Lemma 9) ----------
def lemma2(trials):
    cnt = 0; close = 9
    for _ in range(trials):
        n = random.choice([3, 4, 5, 6]); E = [(i, j) for i in range(n) for j in range(i) if random.random() < 0.6]
        if not E: continue
        J = [random.uniform(0, 1) for _ in E]; e = [random.uniform(0, 0.5) for _ in E]; H = np.array([random.uniform(-1, 1) for _ in range(n)]); add = np.zeros(n)
        for (a, b), t in zip(E, e): add[a] += t; add[b] += t
        l = ising(n, E, [a + b for a, b in zip(J, e)], H); r = ising(n, E, J, H + add)
        assert (l <= r + 1e-13).all(); cnt += n; close = min(close, (r - l).min())
    print(f'6. a stronger bond is worth at most a field on its ends: {cnt} checks, 0 violated, smallest difference {close:.2e}')

# ---------- 7. star and triangle ----------
def star():
    ok = 0
    for x in (F(5, 4), F(3, 2), F(2), F(7, 3)):                       # x = e^K
        w = {s: sum(x ** (t * sum(s)) for t in (1, -1)) for s in states(3)}
        c2 = (x ** 2 + x ** -2) / 2
        assert w[1, 1, 1] / w[1, 1, -1] == 2 * c2 - 1                    # = e^{4J}
        ok += 1
    print(f'7. star = triangle with e^(4J) = 2 cosh 2K - 1: exact for {ok} values')
    tK = lambda J: math.acosh((math.exp(4 * J) + 1) / 2) / 2
    print('   smallest effective pair coupling of 2000 random cells with three ends:', end=' ')
    lo = 9
    for _ in range(2000):
        m = random.choice([1, 2, 3]); N = m + 3
        b = [(i, j, random.uniform(0, 1.5) * (random.random() < 0.7)) for i in range(N) for j in range(i)]
        def lw(s):
            v = np.array([sum(c * q[i] * q[j] for i, j, c in b) for q in (tuple(s) + t for t in states(m))]); return v.max() + math.log(np.exp(v - v.max()).sum())
        L = {s: lw(s) for s in states(3)}
        lo = min(lo, (L[1, 1, 1] + L[1, 1, -1] - L[1, -1, 1] - L[-1, 1, 1]) / 4, (L[1, 1, 1] + L[1, -1, 1] - L[1, 1, -1] - L[-1, 1, 1]) / 4)
    print(f'{lo:.2e}'); assert lo > -1e-12

# ---------- 8. the critical temperature can be anything ----------
def anywhere():
    # k chains of l bonds side by side: tanh(K*)^l = tanh(K_c/k)
    best = []
    for goal in (0.1, 1.0, math.pi):
        cand = []
        for k in range(1, 20001):
            q = -math.log(math.tanh(KC / k)); l0 = q / -math.log(math.tanh(goal))
            for l in (math.floor(l0), math.ceil(l0)):
                if l >= 1: v = math.atanh(math.exp(-q / l)); cand.append((abs(v - goal), k, l, v))
        d, k, l, v = min(cand); best.append(f'{goal:.6f}: k={k}, l={l}, K*={v:.6f}')
    print('8. critical points of k chains of l bonds in place of every bond, nearest to a wish:  ' + ';  '.join(best))

# ---------- 9. the region that the published inequalities leave (Proposition 11) ----------
def region():
    lo = lambda e: 1 / (2 - e); up = lambda e: (3 - 2 * e) / (4 - 2 * e)               # limits of nu/gamma for given eta
    g = [F(i, 1000) for i in range(501)]
    assert all(lo(e) <= up(e) for e in g) and all(lo(a) < lo(b) and up(a) > up(b) for a, b in zip(g, g[1:]))
    print(f'9. region of (eta, nu/gamma): corners (0, {lo(F(0))}), (0, {up(F(0))}), (1/2, {lo(F(1, 2))}) = (1/2, {up(F(1, 2))}); the sides are monotone')
    d = lambda e: (5 - e) / (1 + e); assert all(d(a) > d(b) for a, b in zip(g, g[1:])); print(f'   smallest delta: {d(F(0))} for eta = 0, {d(F(1, 2))} for eta = 1/2')
    D, E = 0.5181488023, 1.41262528; nu, ga, be, de, et = 1 / (3 - E), (3 - 2 * D) / (3 - E), D / (3 - E), (3 - D) / D, 2 * D - 1
    print(f'   measured: eta = {et:.5f}, nu = {nu:.5f}, gamma = {ga:.5f}, beta = {be:.5f}, delta = {de:.4f}, nu/gamma = {nu / ga:.5f}, 1/(2 - eta) = {lo(et):.5f}, upper limit {up(et):.5f}, smallest delta {d(et):.4f}')

# ---------- 9b. only for the remark on the preprints that nobody has refereed ----------
def triangle():
    lines = [(F(1), F(0), F(1, 2)), (F(-2), F(1), F(0)), (F(-2), F(-1), F(-3))]          # a D + b E >= c for D >= 1/2, E >= 2 D, E <= 3 - 2 D
    V = []
    for (a, b, c), (d, e, f) in itertools.combinations(lines, 2):
        det = a * e - b * d; D = (c * e - b * f) / det; E = (a * f - c * d) / det
        if all(p * D + q * E >= r for p, q, r in lines): V.append((D, E))
    ex = {'nu': lambda D, E: 1 / (3 - E), 'gamma': lambda D, E: (3 - 2 * D) / (3 - E), 'beta': lambda D, E: D / (3 - E), 'delta': lambda D, E: (3 - D) / D, 'eta': lambda D, E: 2 * D - 1}
    print('9b. only for the remark on preprints: corners (D, E) of the triangle:')
    for D, E in V: print('      ', f'({D}, {E}):', ', '.join(f'{k} = {f(D, E)}' for k, f in ex.items()))
    print('   intervals:', ', '.join(f'{k} [{min(f(*v) for v in V)}, {max(f(*v) for v in V)}]' for k, f in ex.items()))

# ---------- 10. Theorem 10: smallest growth of the susceptibility that the inequalities allow ----------
def growth():
    # U = N^a, a >= 1/2;  chi >= max(N^(2-a), N^(2a)) (eta = 0)  or  max(N^(2-a), N^(a + a/(1-eta))) if G <= |x|^(-1-eta)
    r = min(max(2 - a, 2 * a) for a in [F(i, 1200) for i in range(600, 1201)]); assert r == F(4, 3)
    for eta in (F(0), F(1, 10), F(1, 4), F(2, 5), F(1, 2) - F(1, 1000)):
        a = 2 * (1 - eta) / (3 - 2 * eta); assert 2 - a == a + a / (1 - eta) == (4 - 2 * eta) / (3 - 2 * eta) and F(1, 2) <= a <= 1 - eta
    print('10. chi >= c L^(4/3): smallest exponent allowed = 4/3; with eta known (4 - 2 eta)/(3 - 2 eta), which is 3/2 = 2 - eta at eta = 1/2')

# ---------- 11. Theorem 4: the average over a random choice of the elements ----------
def average(trials):
    cnt = 0; wide = 0; wj = 0
    for _ in range(trials):
        n = random.choice([2, 3, 4, 5]); E = [(i, random.randrange(i)) for i in range(1, n)]
        for i in range(n):
            for j in range(i):
                if (i, j) not in E and len(E) < 7 and random.random() < 0.5: E.append((i, j))
        vals = [random.uniform(0, 1.2) for _ in range(random.choice([2, 2, 3]))]; pr = np.random.default_rng(random.randrange(10 ** 9)).dirichlet(np.ones(len(vals)))
        if len(vals) ** len(E) > 800: continue
        h = random.choice([0.0, random.uniform(0, 0.8)])
        S = np.array(states(n)); sets = [s for k in (1, 2) for s in itertools.combinations(range(n), k) if h > 0 or k == 2]
        def corr(J):
            e = h * S.sum(1).astype(float)
            for (a, b), x in zip(E, J): e = e + x * S[:, a] * S[:, b]
            w = np.exp(e - e.max()); w /= w.sum(); return np.array([(w * S[:, list(s)].prod(1)).sum() for s in sets])
        mean = 0
        for ch in itertools.product(range(len(vals)), repeat=len(E)): mean = mean + np.prod([pr[k] for k in ch]) * corr([vals[k] for k in ch])
        Jb = float(np.dot(pr, vals)); Jt = -0.5 * math.log(float(np.dot(pr, np.exp(-2 * np.array(vals))))); w = max(vals) - min(vals)
        assert -1e-13 <= Jb - Jt <= w * w / 4 + 1e-13
        lo, hi = corr([Jt] * len(E)), corr([Jb] * len(E)); assert (lo <= mean + 1e-12).all() and (mean <= hi + 1e-12).all()
        cnt += len(sets); wj = max(wj, (Jb - Jt) / (w * w / 4))
    print(f'11. average over random strengths: {cnt} means lie between the magnets with -ln<e^(-2J)>/2 and <J> on every bond, 0 violated; largest use of the bound w^2/4 for the gap {wj:.3f}')

# ---------- 12. simulation of a magnet with a random mixture ----------
def simulation():
    d = {}
    for name in ('disorder_data.txt', 'disorder_more.txt'):
        for l in open(name):
            r = l.split()
            if r: d.setdefault(float(r[1]), {}).setdefault(int(r[2]), []).append((float(r[6]), float(r[7])))
    print('12. MEASURED: 32^3 atoms, mean of (magnetization per atom)^2; half of the bonds with slope 1 and half with slope 1.75124 against pure magnets')
    print('      tau       slope 1       random mixture              slope 1.75124   slope 1.37562 (the mean)   mixture / mean slope')
    chi2 = 0; cnt = 0
    for t in sorted(d):
        m = d[t]
        if t == 0: print(f'     {t:+.4f}   {m[2][0][0]:.4f}({m[2][0][1] * 1e4:.0f})   all magnets are the same'); continue
        lo, hi = sorted((m[2][0][0], m[3][0][0])); q = m[1][0]
        assert all(lo < x < hi for x, _ in m[0])
        rat = [(x / q[0], x / q[0] * math.hypot(s / x, q[1] / q[0])) for x, s in m[0]]
        x0 = sum(x for x, _ in m[0]) / len(m[0]); s0 = math.sqrt(sum(s * s for _, s in m[0])) / len(m[0]); chi2 += (x0 - q[0]) ** 2 / (s0 ** 2 + q[1] ** 2); cnt += 1
        print(f'     {t:+.4f}   {m[2][0][0]:.5f}({m[2][0][1] * 1e5:.0f})   ' + '  '.join(f'{x:.5f}({s * 1e5:.0f})' for x, s in m[0]).ljust(26) + f'  {m[3][0][0]:.5f}({m[3][0][1] * 1e5:.0f})      {q[0]:.5f}({q[1] * 1e5:.0f})                ' + '  '.join(f'{x:.4f}({s * 1e4:.0f})' for x, s in rat))
    print(f'   mixture against mean slope: chi^2 = {chi2:.1f} for {cnt} temperatures')

theorem1(400); lemma1(20000); tab = table(); theorem2(3000, tab); theorem3(4000); lemma2(4000); star(); anywhere(); region(); triangle(); growth(); average(1500); simulation()
print('all checks passed')
