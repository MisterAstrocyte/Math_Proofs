"""The field sigma itself in sigma x epsilon, for a whole slab of delta = Ds - De at once.
mixtab.sigma builds the layers anew for every box; here they are built once as series in delta around the centre dc of the slab (orders 0..Q-1),
and once more with delta a ball over the whole slab, which gives the Lagrange rest of order Q."""
import math
from mixtab import Layers, cellD, nmx
from flint import arb, fmpq
class SigCache:
    def __init__(s, T, ES2=30, Q=12):
        s.T = T; s.ES2 = ES2; s.Q = Q; s.L0 = Layers(ES2, arb(T.dc), Q); s.LB = Layers(ES2, arb(T.dc) + arb(0, arb(T.dh).abs_upper()), Q + 1); s.nm = nmx(fmpq(1, 2), ES2); s.mem = {}
    def get(s, x0, d0, hx, hd, ORD):
        """f0[p][k], p, k <= ORD: Taylor coefficients of x^p t^k at (x0, d0); f1[p][k], p, k <= ORD+1: the same over all x in x0 +- hx and all delta of the slab.
        Each entry is the pair (sum, difference) of the two parities, as in mixtab.sigma"""
        T = s.T; n = T.n; Q = s.Q; assert abs(d0 - T.dc) + hd <= T.dh
        A = cellD(s.L0, T.Li, 0, arb(x0), ORD + 1, s.nm); B = cellD(s.LB, T.Li, 0, arb(x0) + arb(0, arb(hx).abs_upper()), ORD + 2, s.nm); t = arb(d0 - T.dc); pw = [arb(1)]
        for _ in range(Q): pw.append(pw[-1] * t)
        def shift(k, e):                                            # coefficient of t^k at d0: exact orders, then the Lagrange rest at some delta of the slab
            M = A[k][e]
            for q in range(k + 1, Q): M = M + A[q][e] * (pw[q - k] * math.comb(q, k))
            R = B[Q][e] * (pw[Q - k] * math.comb(Q, k)); return M, R
        S = [[shift(k, e) for e in (0, 1)] for k in range(ORD + 1)]
        f0 = [[None] * (ORD + 1) for _ in range(ORD + 1)]
        for k in range(ORD + 1):
            (m0, r0), (m1, r1) = S[k]
            for p in range(ORD + 1): a = [m0[p, i] + r0[p, i] for i in range(n)]; b = [m1[p, i] + r1[p, i] for i in range(n)]; f0[p][k] = ([u + v for u, v in zip(a, b)], [u - v for u, v in zip(a, b)])
        f1 = [[([B[k][0][p, i] + B[k][1][p, i] for i in range(n)], [B[k][0][p, i] - B[k][1][p, i] for i in range(n)]) for k in range(ORD + 2)] for p in range(ORD + 2)]
        return f0, f1
    def point(s, ds, de):
        """ordinary numbers for the search: S-coefficients at one place (as MFind.sig)"""
        n = s.T.n
        if ds not in s.mem:
            c = cellD(s.L0, s.T.Li, 0, arb(ds), 1, s.nm); s.mem[ds] = [[[c[q][e][0, i].mid() for i in range(n)] for e in (0, 1)] for q in range(s.Q)]
        c = s.mem[ds]; t = arb(ds) - arb(de) - arb(s.T.dc); v = [[arb(0)] * n, [arb(0)] * n]
        for q in range(s.Q - 1, -1, -1): v = [[x * t + y for x, y in zip(v[e], c[q][e])] for e in (0, 1)]
        return [(x + y).mid() for x, y in zip(*v)], [(x - y).mid() for x, y in zip(*v)]
