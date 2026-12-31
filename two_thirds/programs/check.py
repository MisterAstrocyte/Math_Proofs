# Repeats the numbers of the paper "Two thirds". Needs numpy only, about two minutes:  python3 check.py > check_out.txt
# X = sum of the squares of the cluster sizes, Y = sum of the fourth powers, A = E X, chi_x = mean size of the cluster of x,
# R = 3 Var X / (2 E Y). q = 1: percolation, q = 2: the magnet, other q: the random-cluster model with q colours.
import numpy as np, itertools, math, os
from fractions import Fraction as F
rng = np.random.default_rng(2026)
here = os.path.dirname(os.path.abspath(__file__))

def labels(n, edges):
    """cluster label of every atom for every set of open bonds"""
    m = len(edges); L = np.zeros((1 << m, n), int)
    for mask in range(1 << m):
        lab = list(range(n))
        for i, (a, b) in enumerate(edges):
            if mask >> i & 1:
                x, y = lab[a], lab[b]
                if x != y: lab = [x if t == y else t for t in lab]
        L[mask] = lab
    return L, (np.arange(1 << m)[:, None] >> np.arange(m)) & 1

def pairings(l):
    if not l: yield []; return
    for i in range(1, len(l)):
        for r in pairings(l[1:i] + l[i+1:]): yield [(l[0], l[i])] + r

print('1. exact fractions, q = 1 and q = 2, p = 1/3 on every bond')
def exact(n, edges, q, p):
    L, _ = labels(n, edges); m = len(edges)
    W = [F(0)] * 6; chi = [F(0)] * n; ZZ = F(0)
    for mask, r in enumerate(L):
        o = bin(mask).count('1'); s = np.bincount(r, minlength=n); k = int((s > 0).sum())
        w = p**o * (1-p)**(m-o) * F(q)**k; ZZ += w
        X = int((s**2).sum()); Y = int((s**4).sum()); W[0] += w*X; W[1] += w*X*X; W[2] += w*Y
        for v in range(n): chi[v] += w * int(s[r[v]])
    X, XX, Y = (W[i]/ZZ for i in range(3)); chi = [c/ZZ for c in chi]
    return XX - X*X, F(2, 3)*(Y - X), F(2, 3)*(Y - sum(c*(3*c-2) for c in chi))
tri = [(0,1),(1,2),(0,2)]; cube = [(a, a ^ (1 << k)) for a in range(8) for k in range(3) if a < a ^ (1 << k)]
for name, n, e in (('two atoms', 2, [(0,1)]), ('triangle', 3, tri), ('cube 2x2x2', 8, cube)):
    for q in (1, 2):
        v, b1, b2 = exact(n, e, q, F(1, 3)); print(f'   {name:11s} q={q}: Var = {float(v):.6f}  limit (3) = {float(b2):.6f}  weaker limit = {float(b1):.6f}  equal: {v == b2}  holds: {v <= b2 <= b1}')

print('2. random networks (400 for each graph and q): smallest relative slack; every number has to be >= 0 up to rounding')
G = {'two atoms': (2, [(0,1)]), 'triangle': (3, tri), 'K4': (4, list(itertools.combinations(range(4), 2))), 'K5': (5, list(itertools.combinations(range(5), 2))),
     'K23': (5, [(i, j) for i in range(2) for j in range(2, 5)]), 'ring of 5': (5, [(i, (i+1) % 5) for i in range(5)]), 'octahedron-2': (6, [(i, j) for i in range(4) for j in (4, 5)] + [(0,1),(2,3)])}
h = np.linspace(.05, 3, 25)
for name, (n, e) in G.items():
    L, bits = labels(n, e); S = np.array([np.bincount(r, minlength=n) for r in L]); k = (S > 0).sum(1); X = (S**2).sum(1); Y = (S**4).sum(1)
    C = np.cosh(h[:, None, None] * S[None]).prod(2)
    same = (L[:, :, None] == L[:, None, :]); quads = list(itertools.combinations(range(n), 4)) if n > 3 else []
    for q in (1, 2):
        s1 = s2 = s3 = s4 = s5 = 9.
        for t in range(400):
            p = rng.uniform(0, 1, len(e)) ** rng.choice([.3, 1, 3]); w = np.prod(np.where(bits == 1, p, 1-p), 1) * float(q)**k; w /= w.sum()
            A = w @ X; V = w @ X**2 - A*A; B = w @ Y; d = 2*B - 3*V; P = np.einsum('i,ijk->jk', w, same); chi = P.sum(1); tt = chi - 1; b = (P**2).sum(1) - 1
            s1 = min(s1, (d - (2 + 8*tt + 12*tt**2 - 6*b).sum())/d); s2 = min(s2, (d - 2*(chi*(3*chi-2)).sum())/d)
            s3 = min(s3, np.min(h*h*A/2 - np.log(C @ w)) / A); u = np.linspace(.2, 3, 15)
            s4 = min(s4, min(2*np.exp(-x*x/2) - w @ (X >= x*x*A) for x in u))
            for (x, y, z, a) in quads:
                ev = (same[:, x, y] & same[:, z, a]) | (same[:, x, z] & same[:, y, a]) | (same[:, x, a] & same[:, y, z])
                s5 = min(s5, P[x, y]*P[z, a] + P[x, z]*P[y, a] + P[x, a]*P[y, z] - w @ ev)
        print(f'   {name:13s} q={q}: variance with all pairs {s1:9.1e}, inequality (3) {s2:9.1e}, bell curve {s3:9.1e}, tail {s4:9.1e}, four atoms {s5 if quads else 0:9.1e}')

print('2b. other numbers of colours, the same graphs, 200 random networks each: smallest 1 - R and smallest slack of the four-atom inequality')
for q in (.5, 1.5, 3.):
    r1 = r2 = 9.
    for name, (n, e) in G.items():
        L, bits = labels(n, e); S = np.array([np.bincount(r, minlength=n) for r in L]); k = (S > 0).sum(1); X = (S**2).sum(1); Y = (S**4).sum(1)
        same = (L[:, :, None] == L[:, None, :]); quads = list(itertools.combinations(range(n), 4)) if n > 3 else []
        for t in range(200):
            p = rng.uniform(0, 1, len(e)) ** rng.choice([.3, 1, 3]); w = np.prod(np.where(bits == 1, p, 1-p), 1) * float(q)**k; w /= w.sum()
            r1 = min(r1, 1 - 1.5*(w @ X**2 - (w @ X)**2)/(w @ Y)); P = np.einsum('i,ijk->jk', w, same)
            for (x, y, z, a) in quads:
                ev = (same[:, x, y] & same[:, z, a]) | (same[:, x, z] & same[:, y, a]) | (same[:, x, a] & same[:, y, z])
                r2 = min(r2, P[x, y]*P[z, a] + P[x, z]*P[y, a] + P[x, a]*P[y, z] - w @ ev)
    print(f'   q={q}: {r1:.4f}  {r2:.1e}')
print('2c. circle property: 400 random networks for each of five graphs; largest distance | |z| - 1 | of a zero z = exp(2h) of E prod cosh(h n_i)')
for q in (1, 1.5):
    far = 0
    for name in ('K4', 'K5', 'K23', 'ring of 5', 'octahedron-2'):
        n, e = G[name]; L, bits = labels(n, e); S = np.array([np.bincount(r, minlength=n) for r in L]); k = (S > 0).sum(1); Q = np.zeros((len(S), n+1))
        for i, s in enumerate(S):
            c = np.array([1.])
            for m in s[s > 0]: u = np.zeros(m+1); u[0] = u[-1] = .5; c = np.convolve(c, u)
            Q[i] = c
        for t in range(400):
            p = rng.uniform(0, 1, len(e)) ** rng.choice([.3, 1, 3]); w = np.prod(np.where(bits == 1, p, 1-p), 1) * float(q)**k; w /= w.sum()
            far = max(far, np.max(np.abs(np.abs(np.roots(w @ Q)) - 1)))
    print(f'   q={q}: {far:.1e}')

print('3. six atoms in percolation: largest P(even) / (sum over the 15 pairings)')
mx = 0
for n, ed in ((6, G['octahedron-2'][1]), (4, G['K4'][1])):
    L, bits = labels(n, ed)
    for t in range(150):
        p = rng.uniform(0, 1, len(ed)) ** rng.choice([.3, 1, 3]); w = np.prod(np.where(bits == 1, p, 1-p), 1)
        P = np.array([[w @ (L[:, i] == L[:, j]) for j in range(n)] for i in range(n)]); pts = [int(x) for x in rng.integers(0, n, 6)]
        cnt = np.zeros((len(L), n), int)
        for x in pts: cnt[np.arange(len(L)), L[:, x]] += 1
        mx = max(mx, w @ (cnt % 2 == 0).all(1) / sum(math.prod(P[a, b] for a, b in r) for r in pairings(pts)))
print('  ', round(float(mx), 6))

print('4. the magnet with walls + (atom 0 is the wall): largest P(n_wall >= v) / exp(-(v-E)^2/(2 Var S)), smallest value of minus the third cumulant')
e = [(0, i) for i in range(1, 5)] + [(1,2),(2,3),(3,4),(4,1),(1,3)]; L, bits = labels(5, e); k = np.array([len(set(r)) for r in L]); ng = (L == L[:, [0]]).sum(1) - 1
Xo = np.array([sum(v*v for v in np.bincount(r[r != r[0]], minlength=5)) for r in L]); worst = 0; sk = 9
for t in range(3000):
    p = rng.uniform(0, 1, len(e)) ** rng.choice([.3, 1, 3, 8]); w = np.prod(np.where(bits == 1, p, 1-p), 1) * 2.**k; w /= w.sum()
    m = w @ ng; var = w @ (ng-m)**2 + w @ Xo; sk = min(sk, -(w @ (ng-m)**3 + 3*(w @ ((ng-m)*Xo))))
    for v in range(5):
        if v > m: worst = max(worst, (w @ (ng >= v)) / np.exp(-(v-m)**2/(2*var)))
print('  ', round(float(worst), 6), f'{sk:.2e}')

print('5. complete graph with n atoms, q colours, p = lambda/n: 3 Var(X) / (2 E Y), largest value over lambda; only positive terms are added')
lg = np.array([math.lgamma(i+1) for i in range(700)])
def Kn(n, p, q):
    lp = math.log1p(-p); c = np.zeros(n+1); c[1] = 1; lb = lambda N, k: lg[N] - lg[k] - lg[N-k]
    for m in range(2, n+1):
        k = np.arange(1, m); c[m] = np.sum(np.exp(lb(m-2, k-1) + k*(m-1-k)*lp) * (-np.expm1(k*lp)) * c[k] * c[m-k])
    Z = np.zeros(n+1); A = Z.copy(); B = Z.copy(); D = Z.copy(); Z[0] = 1
    for m in range(1, n+1):
        k = np.arange(1, m+1); w = np.exp(lb(m-1, k-1) + k*(m-k)*lp) * c[k] * q; z, a, b, d = Z[m-k], A[m-k], B[m-k], D[m-k]; k = k.astype(float)
        Z[m] = (w*z).sum(); A[m] = (w*(a + k**2*z)).sum(); B[m] = (w*(b + 2*k**2*a + k**4*z)).sum(); D[m] = (w*(d + k**4*z)).sum()
    return A[n]/Z[n], B[n]/Z[n] - (A[n]/Z[n])**2, D[n]/Z[n]
L5, b5 = labels(5, G['K5'][1]); S5 = np.array([np.bincount(r, minlength=5) for r in L5]); w = .3**b5.sum(1) * .7**(10-b5.sum(1)) * 3.**(S5 > 0).sum(1); w /= w.sum()
print('   test of the recursion, n = 5, q = 3:', w @ (S5**2).sum(1), Kn(5, .3, 3.)[0])
for q, lams, ns in ((1, np.linspace(.6, 1, 21), (30, 100, 300, 600)), (2, np.linspace(1.2, 1.9, 29), (30, 100, 300, 600)), (3, np.linspace(2.5, 2.7, 21), (300, 360, 400, 500)), (4, np.linspace(2.9, 3.2, 16), (80, 100, 120, 200))):
    out = []
    for n in ns:
        out.append(max((1.5*v/d, l) for l in lams for a, v, d in [Kn(n, l/n, q)]))
    print(f'   q={q}:', ', '.join(f'n={n}: {r:.4f} at {l:.3f}' for n, (r, l) in zip(ns, out)))
bt = np.array([.5, .8, .9, .95]); print('   limit n -> infinity for q = 2, coupling beta/n: 1-(1-b)/(1+2b) =', dict(zip(bt.tolist(), np.round(1-(1-bt)/(1+2*bt), 4).tolist())), ' at n=600, beta=.8:', round(1.5*Kn(600, 1-math.exp(-1.6/600), 2)[1]/Kn(600, 1-math.exp(-1.6/600), 2)[2], 4))

print('6. periodic cubes at the critical point (simulation, sim.c; errors from 40 blocks)')
d = {}
for f in sorted(os.listdir(here)):
    if not f.startswith('cubes_'): continue
    for l in open(os.path.join(here, f)):
        x = [float(t) for t in l.split()]; d.setdefault((int(x[1]), int(x[0])), []).append(x[2:])
def obs(m): p2, p22, p4, mx, mx2 = m; return np.array([1.5*(p22-p2**2)/p4, p4/p2**2, (3*p22-2*p4)/p2**2, mx2/p2])
for key in sorted(d):
    b = np.array(d[key]); n = len(b); m = b.sum(0); v = obs(m/n); j = np.array([obs((m-x)/(n-1)) for x in b]); er = np.sqrt((n-1)*((j-j.mean(0))**2).mean(0))
    print(f'   {"percolation" if key[0]==1 else "magnet":11s} L={key[1]:2d}: 3Var/2EY = {v[0]:.4f}({er[0]:.4f})  EY/(EX)^2 = {v[1]:.4f}({er[1]:.4f})  <S^4>/<S^2>^2 = {v[2]:.4f}({er[2]:.4f})  E n1^2/EX = {v[3]:.4f}({er[3]:.4f})')

print('7. numbers')
print('   tanh(0.21717) =', math.tanh(.21717), '  1-exp(-2*0.2293910295) =', 1-math.exp(-2*.2293910295), '  2 sin(pi/18) =', 2*math.sin(math.pi/18))
t = math.tanh(.2); print('   (1/t - t)*3 pi/16 at K = 1/5:', (1/t-t)*3*math.pi/16)
print('   limit 2 exp(-u^2/5.74) for u = 4, 6, 8:', [f'{2*math.exp(-u*u/5.74):.2e}' for u in (4, 6, 8)])
