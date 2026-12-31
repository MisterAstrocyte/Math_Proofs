"""The strict check of mixcertp with the positivity of the polynomials done by poscheck.cpp (doubles with a proved error bound).
Everything before that step (expansions of the functional, tables) stays in ball arithmetic; the balls are turned into doubles, their radii and the
rounding go into one error number per polynomial."""
import os, ctypes, math, time
import numpy as np
import mixcertp
from mixcertp import MCheck, Par, recentre, fmpq, arb, arb_mat, arb_poly, MON, NM, R_, ORD, B11
from parcheck import VCheck
_here = os.path.dirname(os.path.abspath(__file__))
if not os.path.exists(os.path.join(_here, 'poscheck.so')):         # compiled once: g++ with ordinary rounding (no -ffast-math, no contraction into fused operations)
    import subprocess; subprocess.run(['g++', '-O3', '-march=native', '-ffp-contract=off', '-shared', '-fPIC', '-o', os.path.join(_here, 'poscheck.so'), os.path.join(_here, 'poscheck.cpp')], check=True)
_L = ctypes.CDLL(os.path.join(_here, 'poscheck.so'))
_d, _i = ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_int)
_L.poscheck.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_int, _i, ctypes.c_double, _d, _d, ctypes.c_long, _d]; _L.poscheck.restype = ctypes.c_int
_L.lowest.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_int, _i, ctypes.c_double, _d, _d, ctypes.c_int, ctypes.c_int, _d]; _L.lowest.restype = None
EX2 = np.array([(0, i, j) for i, j in MON[:-1]], dtype=np.int32)
def up(h):
    """the next number with 20 binary digits: halving it stays exact"""
    m, e = math.frexp(h); return math.ldexp(math.ceil(m * 2 ** 20), e - 20)
def dbl(rows, h):
    """rows[j][q], q < NM, arb coefficients of x^j times the q-th monomial (the last one is the ball of higher orders): doubles and a bound of the difference for |x| <= h"""
    m = np.empty((len(rows), NM - 1)); e = 0.0; t = 1.0
    for j, r in enumerate(rows):
        s = 0.0
        for q in range(NM - 1): x = r[q]; f = float(x); m[j, q] = f; s += float(x.rad()) + 1.2e-16 * abs(f)
        e += t * (s + float(r[R_].abs_upper())); t *= h
    return m, e * (1 + 1e-9) + 1e-300
ONE = up(1.0 + 1e-12)
class FastCheck(VCheck):
    work = 400000
    def __init__(s, T, prec=200): super().__init__(T, prec); s.maxw = 0
    def pos(s, mids, errs, h, ex, tag, where=lambda x, v: x):
        """one polynomial or three (a matrix); a failure is noted with the place of the lowest value"""
        c = np.ascontiguousarray(np.stack(mids)); n, d, nm = c.shape; er = np.array(errs); out = np.zeros(6); p = lambda a: a.ctypes.data_as(_d)
        ok = _L.poscheck(n, d - 1, nm, ex.ctypes.data_as(_i), h, p(c), p(er), s.work, p(out)); assert ok >= 0; s.maxw = max(s.maxw, out[5]); s.cnt += int(out[5])
        if ok: return True
        lo = np.zeros(6); _L.lowest(n, d - 1, nm, ex.ctypes.data_as(_i), h, p(c), p(er), 61, 5, p(lo))
        x, v, u, w = lo[1:5] if lo[0] < 1e-9 or out[0] == 2 else out[1:5]
        s.fail = (tag, where(x, v), (float(u), float(w)), int(out[0]), float(lo[0])); s.fails.append(s.fail); return False
    def check(s, al, x0, y0, hx, hy, stop=True, sl=fmpq(0), eps=True):
        T = s.T; n = s.n; K1 = T.K + 1; s.cnt = 0; s.maxw = 0; s.fail = None; s.fails = []; s.tm = []; t0 = time.time(); tick = lambda k: s.tm.append((k, round(time.time() - t0, 1)))
        d0 = x0 - y0; hd = abs(1 - sl) * hx + hy; assert sl >= 0 and abs(d0 - T.dc) + hd <= T.dh and T.T0 is None
        M11, M22, M12, Od, Al = s.vecs(al, x0, y0, hx, hy, sl); col = lambda V: arb_mat([[V[q][i] for q in range(NM)] for i in range(n)]); tick('functional')
        c = [M11[q][0] + M22[q][0] + 2 * M12[q][0] for q in range(NM)]
        z, e = dbl([c], ONE)
        if not s.pos([z], [e], ONE, EX2, ('identity', 0, 0)): return False
        A = [s.Ce * col(V) for V in (M11, M22, M12)]; rows = lambda V, o: [[V[o + j, q] for q in range(NM)] for j in range(K1)]
        for i, (l, a, b, _) in enumerate(T.even):
            h = up(float((b - a) / 2) * (1 + 1e-12)); z = [dbl(rows(V, i * K1), h) for V in A]
            if not s.pos([q[0] for q in z], [q[1] for q in z], h, EX2, ('even', l, float((a + b) / 2))) and stop: return False
        tick('even')
        t = [arb(d0 - T.dc), arb((1 - sl) * hx), -arb(hy)] + [arb(0)] * (NM - 3); V = None; pw = [arb(1)] + [arb(0)] * (NM - 1)
        for q in range(T.KD + 1):                  # the functional times t^q first, then the tables: far fewer products
            u, v = col(s.vmulp(Od, pw)), col(s.vmulp(Al, pw)); r = s.Co[q][0] * u + s.Co[q][1] * v; V = r if V is None else V + r; pw = s.pmul(pw, t)
        for i, (l, a, b, _) in enumerate(T.odd):
            h = up(float((b - a) / 2) * (1 + 1e-12)); o = i * K1; m, e = dbl(rows(V, o), h)
            if not s.pos([m], [e], h, EX2, ('odd', l, float((a + b) / 2))) and stop: return False
        tick('odd'); s.tail(M11, M22, M12, Od, Al, stop); tick('tail')
        if s.fails: return False
        if eps and not s.eps(al, x0, y0, hx, hy, sl): s.fail = ('eps', 0, (0, 0)); tick('eps'); return False
        tick('eps'); return True
    def tail(s, M11, M22, M12, Od, Al, stop):
        """as tailcheck: layers E >= ES, all spins j <= E-1"""
        T = s.T; n = s.n; keys = list(T.tail); A = max(a for a, _ in keys); TT = max(t for _, t in keys); G = arb_mat([[T.tail[k][i] for i in range(n)] for k in keys]); ix = {k: i for i, k in enumerate(keys)}
        co = lambda V: G * arb_mat([[V[q][i] for q in range(NM)] for i in range(n)])
        ev = [co(V) for V in (M11, M22, M12)]; o1 = co(Od); o2 = co(Al); od = [o1 + o2, o1 - o2]; ES = T.ES; E1 = 2 * ES
        def layer(Cs, j, lo, tag):
            """ES <= E <= 2 ES at spin j in four pieces"""
            J = arb(2 * j + 1) ** 2 / 4; pw = [J ** t for t in range(TT + 1)]; P = []
            for C in Cs:
                p = [[arb(0)] * NM for _ in range(A + 1)]
                for (a, t), i in ix.items():
                    for q in range(NM): p[a - 2 * t][q] += C[i, q] * pw[t]
                P.append([arb_poly([p[a][q] for a in range(A + 1)]) for q in range(NM)])
            m = (lo + E1) / 2; h = (E1 - lo) / 2
            for g in range(4):
                sh = arb_poly([arb(m) + arb(h) * (2 * g - 3) / 4, arb(h) / 4]); z = []
                for p in P: w = [x(sh) for x in p]; z.append(dbl([[x[k] for x in w] for k in range(A + 1)], ONE))
                if not s.pos([q[0] for q in z], [q[1] for q in z], ONE, EX2, (tag, j, (m, h)), lambda x, v, g=g: (2 * g - 3) / 4 + x / 4) and stop: return False
            return True
        for j in range(0, E1):
            a = max(float(ES), j + 0.999999)
            if a >= E1: a = E1 - 1e-9
            if j % 2 == 0 and not layer(ev, j, a, 'teven') and stop: return
            if not layer([od[j % 2]], j, a, 'todd') and stop: return
            if j >= s.ES2 - 1:
                lo = max(float(s.ES2), j + 0.499999)
                if E1 - lo > 0 and not layer([od[j % 2]], j, lo, 'todd') and stop: return
        ex = np.array([(t, i, j) for t in range(TT + 1) for i, j in MON[:-1]], dtype=np.int32); N4 = 4
        def piece(C, g, r):
            """e = (2g+1)/8 + x/8, rho = (2r+1)/8 + v/8 ; doubles for all monomials v^t u^i w^j"""
            e0, r0, H = arb(2 * g + 1) / 8, arb(2 * r + 1) / 8, arb(1) / 8
            Te = arb_mat([[e0 ** (k - m) * H ** m * math.comb(k, m) if k >= m else arb(0) for k in range(A + 1)] for m in range(A + 1)]); Tr = arb_mat([[r0 ** (t - v) * H ** v * math.comb(t, v) if t >= v else arb(0) for v in range(TT + 1)] for t in range(TT + 1)])
            mid = np.empty((A + 1, (TT + 1) * (NM - 1))); er = 0.0
            for q in range(NM):
                M = Te * arb_mat([[C.get((A - k, t), Z0)[q] if (A - k, t) in C else arb(0) for t in range(TT + 1)] for k in range(A + 1)]) * Tr
                for k in range(A + 1):
                    for t in range(TT + 1):
                        x = M[k, t]
                        if q == R_: er += float(x.abs_upper())
                        else: f = float(x); mid[k, t * (NM - 1) + q] = f; er += float(x.rad()) + 1.2e-16 * abs(f)
            return mid, er * (1 + 1e-9) + 1e-300
        Z0 = [arb(0)] * NM; sc = lambda C: {(a, t): [C[i, q] * arb(E1) ** (a - A) for q in range(NM)] for (a, t), i in ix.items()}
        E2 = [sc(C) for C in ev]; O2 = [sc(C) for C in od]
        for kind, Cs in (('e', E2), (0, O2[:1]), (1, O2[1:])):
            for g in range(4):
                for r in range(4):
                    z = [piece(C, g, r) for C in Cs]
                    if not s.pos([q[0] for q in z], [q[1] for q in z], 1.0, ex, ('tail', kind), lambda x, v, g=g, r=r: ((2 * g + 1) / 8 + x / 8, (2 * r + 1) / 8 + v / 8)) and stop: return
