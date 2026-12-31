"""Without assumption (A4): spin 2 is allowed at every dimension from 3 on, and nothing is assumed about the couplings of T.
The first stage with <ssss> alone (21 equations), assumptions (A1) and (A3) only; and the five equations of sigma and epsilon
(105 equations), assumptions (A1) to (A3), for 0.505 <= Ds <= 0.5405.
usage: python3 nogap.py sigma [first] [last]     verify the certificates with sigma alone in ball arithmetic
       python3 nogap.py cover                    exact test that certificates and open boxes cover the start region,
                                                  and the bounds on De that the open boxes leave
       python3 nogap.py mixed [first] [last] [step]  verify the certificates with sigma and epsilon in ball arithmetic
       python3 nogap.py mixedcover               exact test of what both sets of certificates together exclude
       python3 nogap.py mixed180 [first] [last] [step]  verify the slanted certificates with 180 equations (Lambda = 15) in ball arithmetic
       python3 nogap.py cover180                 exact test that they cover what mixedcover leaves, except the open boxes, and the island that remains"""
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'certificates', '')
R = (505000, 860000, 500000, 3000000)                        # the start region, units of 1e-6
def sigma(first=0, last=None):
    from cert import Checker, build, W, fmpq, arb, ctx
    L, ES, K, bits = 11, 40, 12, 220                         # as in sigma.py 21
    if not os.path.exists(W + f'cells_{L}_{ES}.pkl'): build(L, ES, K, bits)
    C = Checker(L, ES, bits); C.cmax = 60000; Z = json.load(open(D + 'sigma_21_nogap.json'))['certificates'][first:last]; bad = []; t0 = time.time()
    for i, z in enumerate(Z):
        lo, hi, e0, e1 = z['box']; ctx.prec = 600; al = [arb(int(m)) * arb(2) ** e for m, e in z['alpha']]; ctx.prec = bits; assert all(x.rad() == 0 for x in al)
        ok = C.check(al, fmpq(lo + hi, 2 * 10 ** 6), fmpq(hi - lo, 2 * 10 ** 6), (fmpq(e0, 10 ** 6), fmpq(e1, 10 ** 6)), gap0=3.0, gap2=3.0)   # spin 2 from 3 on
        if not ok: bad.append((z['box'], str(C.fail)))
        print(i + 1, 'of', len(Z), z['box'], 'proved' if ok else 'NOT PROVED', '%.0f s' % (time.time() - t0), flush=True)
    print('21 equations without the gap:', len(Z), 'certificates,', len(bad), 'not proved', bad[:3])
def cover():
    J = json.load(open(D + 'sigma_21_nogap.json')); boxes = [c['box'] for c in J['certificates']]; left = J['open']
    X = sorted({R[0], R[1]} | {b[i] for b in boxes + left for i in (0, 1) if R[0] < b[i] < R[1]}); miss = []; top = []
    for a, c in zip(X, X[1:]):
        y = R[2]
        for u, v in sorted((b[2], b[3]) for b in boxes + left if b[0] <= a and b[1] >= c):
            if u > y: break
            y = max(y, v)
        if y < R[3]: miss.append((a, c, y))
        O = [(b[2], b[3]) for b in left if b[0] <= a and b[1] >= c]
        top.append((a, c, min(o[0] for o in O) if O else None, max(o[1] for o in O) if O else None))
    print('certificates:', len(boxes), ' open boxes:', len(left), ' gaps in the covering:', len(miss)); assert not miss
    print('De lies between %.6f and %.6f' % (min(t[2] for t in top if t[2]) / 1e6, max(t[3] for t in top if t[3]) / 1e6))
    for a, c, lo, hi in top:
        if a < 545000 or a % 25000 == 0: print('  %.6f <= Ds <= %.6f:  %s' % (a / 1e6, c / 1e6, 'nothing open' if lo is None else '%.6f <= De <= %.6f' % (lo / 1e6, hi / 1e6)))
def mixed(first=0, last=None, step=1, places=40):
    """as mixed.py 105, but spin 2 from 3 on, no condition for T, and cells for epsilon from 0.9 to 3"""
    import contain as C0
    fmpq, arb, ctx = C0.fmpq, C0.arb, C0.ctx; SLAB = fmpq(1, 20); L, ES, K, KD, prec = 11, 24, 16, 9, 260
    def eps_cells(T, lo, hi, w, step):
        L0 = C0.Layers(T.ES, None, 1); n = T.n; out = []; a = lo
        while a < hi:
            b = a + w; c = (a + b) / 2; h = (b - a) / 2; m = C0.nmx(a, T.ES)
            A = C0.cellD(L0, T.Li, 0, arb(c), T.K, m, False); B = C0.cellD(L0, T.Li, 0, arb(c) + arb(0, arb(h).abs_upper()), T.K + 1, m, False)
            out.append((0, a, b, [[A[0][0][i, j] for j in range(n)] for i in range(T.K)] + [[B[0][0][T.K, j] for j in range(n)]])); a += step
        return out
    class Parts(C0.MCheck):
        """the condition for epsilon together with sigma on the whole box, or on its quarters, each with its own expansion"""
        def eps(s, al, x0, y0, hx, hy, sl=fmpq(0), depth=0):
            try:
                if C0.MCheck.eps(s, al, x0, y0, hx, hy, sl): return True
            except IndexError: pass                          # this part lies in no single cell of epsilon: cut it
            return depth < 2 and all(s.eps(al, x0 + a * hx / 2, y0 + b * hy / 2, hx / 2, hy / 2, sl, depth + 1) for a in (-1, 1) for b in (-1, 1))
    J = json.load(open(D + 'mixed_105_nogap.json'))['certificates']; dl = lambda z: (z['box'][0] + z['box'][1] - z['box'][2] - z['box'][3]) / 2e6
    Z = sorted(J, key=dl)[first:last:step]; T = None; bad = []; out = 0; t0 = time.time()
    for i, z in enumerate(Z):
        q = z['box']; u = fmpq(1, 2 * 10 ** 6); x0, y0, hx, hy = (q[0] + q[1]) * u, (q[2] + q[3]) * u, (q[1] - q[0]) * u, (q[3] - q[2]) * u; hd = hx + hy
        if T is None or abs(x0 - y0 - T.dc) + hd > T.dh:
            T = C0.Tables(L, ES, K, x0 - y0 - hd + SLAB + fmpq(1, 10 ** 6), SLAB + fmpq(1, 10 ** 5), KD, prec, gap2=None)
            T.eps = T.eps + eps_cells(T, fmpq(9, 10), fmpq(1), fmpq(1, 10), fmpq(1, 20)) + eps_cells(T, fmpq(1), fmpq(17, 10), fmpq(1, 5), fmpq(1, 10)) + eps_cells(T, fmpq(17, 10), fmpq(3), fmpq(1, 5), fmpq(1, 10))
            C = Parts(T, prec); out += C0.contain(T, places, i + 1)
        ctx.prec = 700; al = [[arb(int(m)) * arb(2) ** e for m, e in v] for v in z['alpha']]; ctx.prec = prec; assert all(x.rad() == 0 for v in al for x in v)
        for C.ES2 in (30, 48):
            ok = C.check(al, x0, y0, hx, hy, stop=True)
            if ok: break
        if not ok: bad.append((q, str(C.fail)))
        print(i + 1, 'of', len(Z), q, 'proved' if ok else 'NOT PROVED', '%.0f s' % (time.time() - t0), flush=True)
    print('105 equations without the gap:', len(Z), 'certificates,', len(bad), 'not proved,', out, 'table numbers outside their balls', bad[:3])
def mixedcover(X0=505000, X1=540500):
    """columns in Ds: what the certificates without the gap do not exclude (sigma alone, sigma and epsilon, and those of stage 4 that do not use the gap)"""
    J = json.load(open(D + 'sigma_21_nogap.json')); P = [c['box'] for c in J['certificates']] + [c['box'] for c in json.load(open(D + 'mixed_105_nogap.json'))['certificates']]
    P += [c['box'] for c in json.load(open(D + 'mixed_105.json'))['certificates'] if c['gap'] is None and c['slope'] == 0]   # verified by mixed.py
    X = sorted({X0, X1} | {b[i] for b in P for i in (0, 1) if X0 < b[i] < X1}); rows = []
    for a, c in zip(X, X[1:]):
        y = R[2]; G = []
        for u, v in sorted((b[2], b[3]) for b in P if b[0] <= a and b[1] >= c):
            if u > y: G.append((y, u))
            y = max(y, v)
        if y < R[3]: G.append((y, R[3]))
        if rows and rows[-1][1] == a and rows[-1][2] == G: rows[-1][1] = c
        else: rows.append([a, c, G])
    for a, c, G in rows: print('  %.6f <= Ds <= %.6f:  ' % (a / 1e6, c / 1e6) + ('nothing left' if not G else ', '.join('%.6f <= De <= %.6f' % (u / 1e6, v / 1e6) for u, v in G)))
    return rows

SET180 = dict(L=15, ES=28, K=20, KD=6, prec=300); X0 = 518000
def geo(q, m):
    """centre and half widths of a slanted box: Ds = x0 + hx u, De = y0 + m hx u + hy w, u, w in [-1, 1]"""
    import contain as C0
    fmpq = C0.fmpq; xc = fmpq(q[0] + q[1], 2); yc = fmpq(q[2] + q[3], 2) + m * (xc - X0); u = fmpq(1, 10 ** 6)
    return xc * u, yc * u, fmpq(q[1] - q[0], 2) * u, fmpq(q[3] - q[2], 2) * u
def mixed180(first=0, last=None, step=1, places=40):
    """as mixed.py 180, but spin 2 from 3 on, no condition for T, cells for epsilon from 0.9 to 3, the condition for epsilon with sigma checked
    on the whole box or on its quarters, and functionals that may depend linearly on the place in the box (mixcertp.Par).
    The positivity of the polynomials is decided by poscheck.cpp (doubles with a proved bound for every rounding, see the comments there);
    everything before that step, tables and expansions of the functional, is ball arithmetic. Every table is compared with direct sums first."""
    import contain as C0, fastcheck, sigcache
    from mixcertp import Par
    fmpq, arb, ctx = C0.fmpq, C0.arb, C0.ctx; SLAB = fmpq(1, 60); S = SET180
    def eps_cells(T, lo, hi, w, step):
        L0 = C0.Layers(T.ES, None, 1); n = T.n; out = []; a = lo
        while a < hi:
            b = a + w; c = (a + b) / 2; h = (b - a) / 2; m = C0.nmx(a, T.ES)
            A = C0.cellD(L0, T.Li, 0, arb(c), T.K, m, False); B = C0.cellD(L0, T.Li, 0, arb(c) + arb(0, arb(h).abs_upper()), T.K + 1, m, False)
            out.append((0, a, b, [[A[0][0][i, j] for j in range(n)] for i in range(T.K)] + [[B[0][0][T.K, j] for j in range(n)]])); a += step
        return out
    J = json.load(open(D + 'mixed_180_nogap.json'))['certificates']; dl = lambda z: float(geo(z['box'], z['slope'])[0] - geo(z['box'], z['slope'])[1])
    Z = sorted(J, key=dl)[first:last:step]; T = None; bad = []; out = 0; t0 = time.time()
    for i, z in enumerate(Z):
        x0, y0, hx, hy = geo(z['box'], z['slope']); sl = fmpq(z['slope']); hd = abs(1 - sl) * hx + hy
        if T is None or abs(x0 - y0 - T.dc) + hd > T.dh:
            T = C0.Tables(S['L'], S['ES'], S['K'], x0 - y0 - hd + SLAB + fmpq(1, 10 ** 6), SLAB + fmpq(1, 10 ** 5), S['KD'], S['prec'], gap2=None)
            T.eps = T.eps + eps_cells(T, fmpq(9, 10), fmpq(1), fmpq(1, 10), fmpq(1, 20)) + eps_cells(T, fmpq(1), fmpq(17, 10), fmpq(1, 5), fmpq(1, 10)) + eps_cells(T, fmpq(17, 10), fmpq(3), fmpq(1, 5), fmpq(1, 10))
            C = fastcheck.FastCheck(T, S['prec']); C.sc = sigcache.SigCache(T, ES2=30, Q=15); wide = None; out += C0.contain(T, places, i + 1)
        ctx.prec = 700; al = Par([(tuple(e), [[arb(int(m)) * arb(2) ** x for m, x in v] for v in a]) for e, a in z['alpha']]); ctx.prec = S['prec']
        assert all(x.rad() == 0 for _, a in al.parts for v in a for x in v)
        ok = C.check(al, x0, y0, hx, hy, stop=True, sl=sl)
        if not ok and C.fail and C.fail[0] == 'eps':                 # sigma's own layers summed exactly up to 48 instead of 30
            if wide is None: wide = sigcache.SigCache(T, ES2=48, Q=15)
            C.sc, keep = wide, C.sc; ok = C.check(al, x0, y0, hx, hy, stop=True, sl=sl); C.sc = keep
        if not ok: bad.append((z['box'], z['slope'], str(C.fail)))
        print(i + 1, 'of', len(Z), z['box'], 'slope', z['slope'], 'proved' if ok else 'NOT PROVED', '%.0f s' % (time.time() - t0), flush=True)
    print('180 equations without the gap:', len(Z), 'certificates,', len(bad), 'not proved,', out, 'table numbers outside their balls', bad[:3])
def cover180():
    """Exact test in whole numbers. Target: what mixedcover leaves for 0.517 <= Ds <= 0.5405. Each section of Ds uses one slope m; in the
    coordinate y = De - m (Ds - 0.518) its boxes are upright. In a column a <= Ds <= c where every box either spans the column or misses it,
    a target interval lo <= De <= hi sweeps y from lo - m (c - X0) to hi - m (a - X0) (m >= 0); the column is covered when every swept
    interval lies in the union of the certificates and open boxes that span it. Prints the bounds that the open boxes leave."""
    J = json.load(open(D + 'mixed_180_nogap.json')); rows = mixedcover(517000, 540500)
    cert = [(c['box'], c['slope']) for c in J['certificates']]; op = [(c['box'], c['slope']) for c in J['open']]; sec = J['sections']
    bad = []; isl = []
    for a0, c0, G in rows:
        for s in sec:
            A, C = max(a0, s['from']), min(c0, s['to'])
            if A >= C or not G: continue
            m = s['slope']; X = sorted({A, C} | {b[i] for b, sl in cert + op if sl == m for i in (0, 1) if A < b[i] < C})
            for a, c in zip(X, X[1:]):
                U = sorted((b[2], b[3], k) for k, L in ((0, cert), (1, op)) for b, sl in L if sl == m and b[0] <= a and b[1] >= c)
                for lo, hi in G:
                    y0, y1 = lo - m * (c - X0), hi - m * (a - X0); y = y0
                    for u, v, k in U:
                        if v <= y: continue
                        if u > y: break
                        y = max(y, v)
                        if y >= y1: break
                    if y < y1: bad.append((a, c, lo, hi, y))
                    isl += [(a, c, max(u, y0) + m * (a - X0), min(v, y1) + m * (c - X0)) for u, v, k in U if k and v > y0 and u < y1]
    print('certificates:', len(cert), ' open boxes:', len(op), ' gaps in the covering:', len(bad), bad[:3]); assert not bad
    if isl:
        print('everything else is excluded; the open boxes lie in %.6f <= Ds <= %.6f, %.6f <= De <= %.6f'
              % (min(q[0] for q in isl) / 1e6, max(q[1] for q in isl) / 1e6, min(q[2] for q in isl) / 1e6, max(q[3] for q in isl) / 1e6))
    return isl
if __name__ == '__main__':
    w = sys.argv[1]; a = [int(x) for x in sys.argv[2:]]
    {'sigma': sigma, 'cover': cover, 'mixed': mixed, 'mixedcover': mixedcover, 'mixed180': mixed180, 'cover180': cover180}[w](*a)
