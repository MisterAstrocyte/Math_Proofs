"""Numerical checks for the paper "Lee and Yang's theorem for a strongly coupled SO(k) gauge theory with one Majorana fermion".

The gauge side is computed from its definition with the program check_numbers.py of the first paper: for every choice of the gauge matrices the fermion
integral is a Pfaffian, and the average over the group is an exact quadrature for SO(2) and a random sample for SO(4). For larger k the exact expansion in
sets of bonds is used. The other side is the magnet in a complex field. Needs numpy and check_numbers.py in the same folder. About five minutes:
python3 check_lee_yang.py
"""
import cmath, itertools, math
import numpy as np
import check_numbers as cn

def gauge(V, E, K, k, kappa):
    """the gauge theory of the network with V atoms, bonds E and couplings K, with one more atom (number V) joined to every atom with hopping kappa"""
    E2 = list(E) + [(v, V) for v in range(V)]; A = cn.ring_network(V + 1, E2, [math.tanh(x) for x in K] + [1.] * V, k); S = list(A.sp)
    for i in range(V): S[len(S) - V + i] = cn.hop(cn.PLANE[2], kappa)
    return cn.Theory(A.n, A.bonds, S, k)
def magnet(V, E, K, t):
    """2 sum_s prod (1 + tanh K s s') prod (1 + t s)"""
    s = np.array(list(itertools.product((1, -1), repeat=V))); w = np.prod(1 + t * s, axis=1)
    for (a, b), x in zip(E, K): w = w * (1 + math.tanh(x) * s[:, a] * s[:, b])
    return 2 * w.sum()
def zeros(V, E, K):
    """zeros of the magnet in t = tanh H: roots in z = (1-t)/(1+t), which lie on the unit circle"""
    s = np.array(list(itertools.product((1, -1), repeat=V))); w = np.ones(len(s))
    for (a, b), x in zip(E, K): w = w * (1 + math.tanh(x) * s[:, a] * s[:, b])
    c = np.zeros(V + 1); np.add.at(c, (s == -1).sum(1), w); z = np.roots(c[::-1]); return z, [(1 - x) / (1 + x) for x in z if abs(1 + x) > 1e-9]
def hopping(t, k, j=0):
    """one of the k values of kappa with (-3 kappa^2)^(k/2) = t"""
    return cmath.sqrt(-cmath.exp((cmath.log(t) + 2j * math.pi * j) * 2 / k) / 3)
show = lambda z: '%.10f%+.10fi' % (complex(z).real, complex(z).imag)
if __name__ == '__main__':
    rng = np.random.default_rng(20261227)
    for name, V, E, K, ks in (('two atoms, one bond', 2, [(0, 1)], [.6], (2, 4, 6, 8)), ('triangle', 3, [(0, 1), (1, 2), (2, 0)], [.45, .8, .3], (2, 4))):
        for k in ks:
            kap = .3 + .25j; t = (-3 * kap ** 2) ** (k // 2); A = gauge(V, E, K, k, kap); print(f'{name}, k = {k}, {A.n} points, {len(A.bonds)} bonds, kappa = 0.3+0.25i')
            print('   magnet         ', show(magnet(V, E, K, t))); print('   sets of bonds  ', show(cn.sum_over_sets(A, k)))
            if k == 2: print('   all rotations  ', show(A.quadrature(cn.SO2)))
            if k == 4 and V == 2: m, e = A.haar(60000, rng); print(f'   60000 random matrices of SO(4): {m.real:.3f}{m.imag:+.3f}i, error of the mean {e:.3f}')
            t0 = min((x for x in zeros(V, E, K)[1] if x.imag > 0), key=abs); kz = hopping(t0, k); B = gauge(V, E, K, k, kz); q = B.quadrature(cn.SO2) if k == 2 else cn.sum_over_sets(B, k)
            print(f'   first zero: tanh H = {t0.imag:.8f} i, kappa = {show(kz)}, angle / (pi/2k) = {cmath.phase(kz) / (math.pi / 2 / k):+.10f}, gauge theory there: {abs(q):.1e}')
    P = list(itertools.product((0, 1), repeat=3)); E = [(P.index(a), P.index(b)) for a in P for b in P if a < b and sum(x != y for x, y in zip(a, b)) == 1]; z, t = zeros(8, E, [math.atanh(.3)] * 12)
    print('cube of eight atoms, tanh K = 0.3: distance of the zeros from the unit circle at most %.1e' % max(abs(abs(x) - 1) for x in z)); print('   zeros at tanh H = +- i *', ['%.6f' % x.imag for x in sorted(t, key=lambda x: x.imag) if x.imag > 0])
    for k in (2, 4, 6): print(f'   k = {k}: |kappa| =', ['%.6f' % (x.imag ** (1 / k) / math.sqrt(3)) for x in sorted(t, key=lambda x: x.imag) if x.imag > 0], 'on', 2 * k, 'rays')
