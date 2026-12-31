"""Numerical checks for the paper "The Ising model as a strongly coupled SO(k) gauge theory with a Majorana fermion".

Both sides of every theorem are computed independently on small networks. The gauge side is the definition itself: for every choice of
the gauge matrices the fermion integral is the Pfaffian of the full matrix, and the average over the group is an exact quadrature
(SO(2), SO(3)) or a random sample of Haar matrices with its standard error (SO(4), SO(6)). By gauge invariance the matrices on a spanning
tree are set to one. Needs numpy. Takes some minutes:  python3 check_numbers.py
"""
import itertools, math
import numpy as np

wedge = lambda p, q: p[0] * q[1] - p[1] * q[0]
def pfaffian(A):
    """Pfaffians of a stack of antisymmetric matrices, by elimination with pivoting"""
    A = A.astype(complex); n = A.shape[-1]; r = np.ones(len(A), complex); ix = np.arange(len(A))
    for i in range(0, n - 1, 2):
        p = i + 1 + np.argmax(np.abs(A[:, i, i + 1:]), axis=1)
        row = A[ix, p].copy(); A[ix, p] = A[:, i + 1]; A[:, i + 1] = row
        col = A[ix, :, p].copy(); A[ix, :, p] = A[:, :, i + 1]; A[:, :, i + 1] = col
        r *= np.where(p != i + 1, -1, 1) * A[:, i, i + 1]
        if i + 2 < n:
            a = A[:, i, i + 2:] / A[:, i, i + 1][:, None]; b = A[:, i + 1, i + 2:].copy()
            A[:, i + 2:, i + 2:] += b[:, :, None] * a[:, None, :] - a[:, :, None] * b[:, None, :]
    return r
def spanning_tree(n, bonds):
    root = list(range(n)); T = set()
    def f(x):
        while root[x] != x: x = root[x]
        return x
    for i, (x, y) in enumerate(bonds):
        if f(x) != f(y): root[f(x)] = f(y); T.add(i)
    return T
class Theory:
    """n points, bonds (x, y) with spinors (u, w) at their two ends, k colours, mass 1"""
    def __init__(self, n, bonds, spinors, k, marked=()):
        self.n, self.bonds, self.sp, self.k, self.marked = n, bonds, spinors, k, marked
        T = spanning_tree(n, bonds); self.free = [i for i in range(len(bonds)) if i not in T]
        self.base = np.zeros((2 * n * k,) * 2, complex)
        for a in range(k):
            for x in range(n): self.base[2 * (a * n + x), 2 * (a * n + x) + 1] = 1; self.base[2 * (a * n + x) + 1, 2 * (a * n + x)] = -1
        for i in T: self.put(self.base, bonds[i], spinors[i], np.eye(k))
    def put(self, A, bond, sp, O):
        (x, y), (u, w), n, k = bond, sp, self.n, self.k
        for a in range(k):
            for b in range(k):
                for s in range(2):
                    for t in range(2):
                        i, j, v = 2 * (a * n + x) + s, 2 * (b * n + y) + t, u[s] * O[..., a, b] * w[t]; A[..., i, j] += v; A[..., j, i] -= v
    def integrate(self, matrices):
        """fermion integral for a stack of gauge matrices, shape (samples, free bonds, k, k); marked pairs are inserted as prod_a xi_a eta_a"""
        A = np.repeat(self.base[None], len(matrices), 0)
        for j, i in enumerate(self.free): self.put(A, self.bonds[i], self.sp[i], matrices[:, j])
        if not self.marked: return pfaffian(A)
        # the integral is linear in the source of every colour, so the coefficient of all sources is an alternating sum
        tot = 0
        for on in itertools.product((0, 1), repeat=self.k * len(self.marked)):
            C = A.copy()
            for q, (bond, sp) in enumerate(self.marked): self.put(C, bond, sp, np.diag(on[q * self.k:(q + 1) * self.k]).astype(float))
            tot = tot + (-1) ** (len(on) - sum(on)) * pfaffian(C)
        return tot
    def quadrature(self, group, chunk=3000):
        """mean over a finite set of matrices for every free bond"""
        G = np.array(group); it = itertools.product(range(len(G)), repeat=len(self.free)); tot = cnt = 0
        while True:
            c = list(itertools.islice(it, chunk))
            if not c: return tot / cnt
            z = self.integrate(G[np.array(c, int).reshape(len(c), len(self.free))]); tot += z.sum(); cnt += len(c)
    def haar(self, samples, rng, chunk=2000):
        out = []
        for _ in range(samples // chunk):
            Q, R = np.linalg.qr(rng.normal(size=(chunk, len(self.free), self.k, self.k)))
            Q = Q * np.sign(np.einsum('...ii->...i', R))[..., None, :]; Q[..., 0] *= np.linalg.det(Q)[..., None]; out.append(self.integrate(Q))
        z = np.concatenate(out); return z.mean(), z.std() / math.sqrt(len(z))

def split(t):
    """1 - t.sigma = U W^T"""
    m = np.array([[1 - t[2], -t[0] + 1j * t[1]], [-t[0] - 1j * t[1], 1 + t[2]]]); U = m[:, 0] if abs(m[0, 0]) > 0.3 else m[:, 1]; j = np.argmax(abs(U)); return U, m[j] / U[j]
def hop(t, kappa):
    """spinors of the hopping term  kappa psi^T eps (1 - t.sigma) O psi'"""
    U, W = split(t); return kappa * np.array([U[1], -U[0]]), W
PLANE = [(math.cos(a), math.sin(a), 0) for a in (0, 2 * math.pi / 3, 4 * math.pi / 3)]
TETRA = [np.array(v) / math.sqrt(3) for v in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))]
kappa_plane = lambda T, k: 1j * complex(T) ** (1 / k) / math.sqrt(3)
kappa_tetra = lambda T, k: math.sqrt(3 / 8) * complex(T) ** (1 / k)
def ring_network(V, E, T, k, marked=()):
    """the decorated network: two points for each bond end, ring bonds in the directions 1 and 0, the bonds of the network in direction 2"""
    ends = {v: [] for v in range(V)}; allb = list(E) + list(marked)
    for e, (a, b) in enumerate(allb): ends[a].append((e, 0)); ends[b].append((e, 1))
    ix = {}; pt = lambda h, j: ix.setdefault((h, j), len(ix)); B, S = [], []
    for v in range(V):
        for i, h in enumerate(ends[v]):
            B.append((pt(h, 0), pt(h, 1))); S.append(hop(PLANE[1], kappa_plane(1, k)))
            B.append((pt(ends[v][(i + 1) % len(ends[v])], 0), pt(h, 1))); S.append(hop(PLANE[0], kappa_plane(1, k)))
    for e in range(len(E)): B.append((pt((e, 0), 0), pt((e, 1), 1))); S.append(hop(PLANE[2], kappa_plane(T[e], k)))
    M = [((pt((len(E) + q, 0), 0), pt((len(E) + q, 1), 1)), hop(PLANE[2], kappa_plane(1, k))) for q in range(len(marked))]
    return Theory(len(ix), B, S, k, M)
TETRAHEDRON = (TETRA, kappa_tetra, (2, 1, 3, 0, 1, 2)); FLAT = (PLANE, kappa_plane, (2, 1, 0, 0, 1, 2))
def cubic(L, T, k, choice):
    """the periodic cubic lattice with four points for each atom; T[atom][axis]; choice = directions, strengths, directions of the six bonds of an atom"""
    dirs, kappa, col = choice; V = list(itertools.product(*map(range, L))); ix = {v: i for i, v in enumerate(V)}; B, S = [], []
    step = lambda v, m: tuple((c + (i == m)) % L[i] for i, c in enumerate(v))
    for v in V:
        p = 4 * ix[v]; q = [4 * ix[step(v, m)] for m in range(3)]
        for (x, y), c, t in (((p, p + 1), col[0], 1), ((p + 2, p + 1), col[1], 1), ((p + 2, p + 3), col[2], 1), ((p, q[0] + 1), col[3], T[ix[v]][0]), ((p, q[1] + 3), col[4], T[ix[v]][1]), ((p + 2, q[2] + 3), col[5], T[ix[v]][2])):
            B.append((x, y)); S.append(hop(dirs[c], kappa(t, k)))
    return Theory(4 * len(V), B, S, k)
def sum_over_sets(A, k):
    """the expansion in sets of bonds for an even number k of colours: products of k-th powers of determinants, over all sets with 0 or 2 ends at every point"""
    T = spanning_tree(A.n, A.bonds); near = {x: [] for x in range(A.n)}; base = []
    for i in T: x, y = A.bonds[i]; near[x].append((y, i)); near[y].append((x, i))
    for i, (x, y) in enumerate(A.bonds):
        if i in T: continue
        todo = [(x, None, [])]
        while todo:
            v, last, path = todo.pop()
            if v == y: base.append({i} ^ set(path)); break
            todo += [(w, j, path + [j]) for w, j in near[v] if j != last]
    ends = [[(i, j) for i, b in enumerate(A.bonds) for j in (0, 1) if b[j] == x] for x in range(A.n)]; total = 0
    for c in itertools.product((0, 1), repeat=len(base)):
        S = set(); p = 1
        for q, b in zip(c, base):
            if q: S ^= b
        for l in ends:
            l = [h for h in l if h[0] in S]
            if len(l) == 2: p *= wedge(A.sp[l[0][0]][l[0][1]], A.sp[l[1][0]][l[1][1]]) ** k
        total += p
    return total
def ising(V, E, K, pairs=()):
    """sum over all spins of prod s_x s_y exp(sum K s s')"""
    s = np.array(list(itertools.product((1, -1), repeat=V))); w = np.exp(sum(K[e] * s[:, a] * s[:, b] for e, (a, b) in enumerate(E)))
    for x, y in pairs: w = w * s[:, x] * s[:, y]
    return w.sum()

SO2 = [np.array([[math.cos(t), -math.sin(t)], [math.sin(t), math.cos(t)]]) for t in (0, 2 * math.pi / 3, 4 * math.pi / 3)]       # exact up to degree 2
SO3 = [m for m in (np.eye(3)[list(p)] * np.array(s)[:, None] for p in itertools.permutations(range(3)) for s in itertools.product((1, -1), repeat=3)) if np.linalg.det(m) > 0]  # the 24 rotations of the cube, exact up to degree 3
if __name__ == '__main__':
    rng = np.random.default_rng(20261227); show = lambda z: f'{z.real:.12g}{z.imag:+.1e}i'
    print('Averages: SO(2) with 3 rotations and SO(3) with', len(SO3), 'rotations on each bond are exact. SO(4) and SO(6): random matrices, with the standard error.')

    print('\nTheorem 1, a square with a diagonal: 4 atoms and 5 bonds, the gauge theory has 20 points and 25 bonds')
    E = [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]; K = [0.7, -0.4, 1.1, 0.3, -0.9]; T = np.tanh(K); c = np.prod(np.cosh(K))
    print('  SO(2): gauge theory', show(c * ring_network(4, E, T, 2).quadrature(SO2)), '| Ising', f'{ising(4, E, K):.12g}')
    print('Theorem 2, the same with the spins at two corners that are not joined')
    print('  SO(2): gauge theory', show(c * ring_network(4, E, T, 2, marked=[(1, 3)]).quadrature(SO2)), '| Ising', f'{ising(4, E, K, [(1, 3)]):.12g}')
    print('Theorem 1, two atoms joined by two bonds')
    E = [(0, 1), (0, 1)]; K = [0.5, 0.8]; T = np.tanh(K); c = np.prod(np.cosh(K)); z, d = ring_network(2, E, T, 4).haar(200000, rng)
    print(f'  SO(4), random matrices: gauge theory {c * z.real:.3f} +- {c * d:.3f} | Ising {ising(2, E, K):.5f}')

    print('\nTheorem 3, the honeycomb lattice with 8 atoms and 12 bonds on a torus, one point for each atom')
    A = lambda x, y: 2 * (2 * (x % 2) + y % 2); E = []; col = []
    for x in range(2):
        for y in range(2): E += [(A(x, y), A(x, y) + 1), (A(x, y), A(x - 1, y) + 1), (A(x, y), A(x, y - 1) + 1)]; col += [0, 1, 2]
    K = rng.uniform(-0.5, 0.9, 12); T = np.tanh(K); c = np.prod(np.cosh(K))
    H = Theory(8, E, [hop(PLANE[q], kappa_plane(t, 2)) for q, t in zip(col, T)], 2)
    print('  SO(2): gauge theory', show(2 ** 8 * c * H.quadrature(SO2)), '| Ising', f'{ising(8, E, K):.12g}')

    print('\nTheorem 4, periodic cubic lattice with 2 x 1 x 2 atoms: the gauge theory has 16 points and 24 bonds')
    L = (2, 1, 2); K = rng.uniform(0.1, 0.6, (4, 3)); T = np.tanh(K); V = list(itertools.product(*map(range, L))); ix = {v: i for i, v in enumerate(V)}; c = np.prod(np.cosh(K))
    E = [(ix[v], ix[tuple((c + (i == m)) % L[i] for i, c in enumerate(v))]) for v in V for m in range(3)]
    print('  Ising', f'{ising(4, E, K.flatten()):.12g}')
    print('  (a) three directions in a plane, SO(2): gauge theory', show(16 * c * cubic(L, T, 2, FLAT).quadrature(SO2)))
    for k in (4, 6): print(f'  (a) three directions in a plane, SO({k}), sum over sets of bonds:', show(16 * c * sum_over_sets(cubic(L, T, k, FLAT), k)))
    for k in (6, 12): print(f'  (b) tetrahedron, SO({k}), sum over sets of bonds:', show(16 * c * sum_over_sets(cubic(L, T, k, TETRAHEDRON), k)))
    print('  control: tetrahedron with a wrong number of colours, SO(2): gauge theory', show(16 * c * cubic(L, T, 2, TETRAHEDRON).quadrature(SO2)))
    for k in (4, 8): print(f'  control: tetrahedron with a wrong number of colours, SO({k}), sum over sets of bonds:', show(16 * c * sum_over_sets(cubic(L, T, k, TETRAHEDRON), k)))
    T = np.tanh([[0.35, 0.5, 0.2]]); c = np.prod(np.cosh([0.35, 0.5, 0.2])); z, d = cubic((1, 1, 1), T, 6, TETRAHEDRON).haar(200000, rng)
    print(f'  (b) one atom with periodic bonds, SO(6), random matrices: gauge theory {2 * c * z.real:.3f} +- {2 * c * d:.3f} | Ising {2 * c * np.prod(1 + T):.5f}')
    signs = [np.diag(s) for s in itertools.product((1., -1.), repeat=6) if np.prod(s) > 0]
    print('  (b) the same with the 32 diagonal sign matrices in place of SO(6):', show(2 * c * cubic((1, 1, 1), T, 6, TETRAHEDRON).quadrature(signs)), f'| Ising {2 * c * np.prod(1 + T):.12g}')

    print('\nTheorem 5, a ring of four points with the four directions of the tetrahedron')
    T = np.tanh([0.4, 0.7, 0.9, 0.6]); E = [(0, 1), (2, 1), (2, 3), (0, 3)]; om = -0.5 + 0.75 ** 0.5 * 1j
    ring = lambda k: Theory(4, E, [hop(TETRA[q], kappa_tetra(t, k)) for q, t in zip((0, 3, 1, 2), T)], k)
    print(f'  SO(2): gauge theory {ring(2).quadrature(SO2):.10g} | formula 1 + omega T T T T = {1 + om * np.prod(T):.10g} | Ising 1 + T T T T = {1 + np.prod(T):.10g}')
    for k in (4, 6): print(f'  SO({k}), sum over sets of bonds: {sum_over_sets(ring(k), k):.10g}')

    print('\nTheorem 6(a), odd number of colours, random complex spinors')
    for nm, n, B in (('two points with three bonds', 2, [(0, 1)] * 3), ('four points with six bonds', 4, [(0, 1), (0, 1), (2, 1), (2, 3), (2, 3), (0, 3)])):
        r = np.random.default_rng(5); u = [tuple(r.normal(size=2) + 1j * r.normal(size=2) for _ in range(2)) for _ in B]; v = [[None, None] for _ in B]
        for x in range(n):
            l = [(i, j) for i, b in enumerate(B) for j in (0, 1) if b[j] == x]; w = lambda i, j: wedge(u[l[i][0]][l[i][1]], u[l[j][0]][l[j][1]]) ** 3
            for (i, j), s in zip(l, ((1, 0), (0, w(0, 1)), (-w(1, 2) / w(0, 1), w(0, 2)))): v[i][j] = s
        z3, z1 = Theory(n, B, u, 3).quadrature(SO3), Theory(n, B, [tuple(q) for q in v], 1).quadrature([np.eye(1)])
        print(f'  {nm}, SO(3): gauge theory {z3:.10g} | one free fermion {z1:.10g}')
