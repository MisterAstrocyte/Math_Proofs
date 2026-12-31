"""Exact test, whole numbers and fractions only: the certified boxes and the open boxes of each stage cover the start region
0.505 <= Ds <= 0.86, 0.5 <= De <= 3, and what is left after stage 5 lies inside the bounds of the theorem.  usage: python3 cover.py"""
import json, os
from fractions import Fraction as Q
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'certificates', ''); J = lambda f: json.load(open(D + f)); X0 = 518000; R = (505000, 860000, 500000, 3000000)
def gaps(region, boxes):
    X = sorted({region[0], region[1]} | {b[i] for b in boxes for i in (0, 1) if region[0] < b[i] < region[1]}); miss = []
    for a, c in zip(X, X[1:]):
        y = region[2]
        for u, v in sorted((b[2], b[3]) for b in boxes if b[0] <= a and b[1] >= c):
            if u > y: break
            y = max(y, v)
        if y < region[3]: miss.append((a, c, y))
    return miss
def cells(boxes):
    """the part of the start region that upright boxes leave uncovered, as a list of rectangles"""
    X = sorted({R[0], R[1]} | {b[i] for b in boxes for i in (0, 1)}); out = []
    for a, c in zip(X, X[1:]):
        y = R[2]
        for u, v in sorted((b[2], b[3]) for b in boxes if b[0] <= a and b[1] >= c):
            if u > y: out.append((a, c, y, u))
            y = max(y, v)
        if y < R[3]: out.append((a, c, y, R[3]))
    return out
def clip(P, r):
    for ax, lim, sg in ((0, r[0], 1), (0, r[1], -1), (1, r[2], 1), (1, r[3], -1)):
        O = []; n = len(P)
        for i in range(n):
            a, b = P[i], P[(i + 1) % n]; fa, fb = sg * (a[ax] - lim), sg * (b[ax] - lim)
            if fa >= 0: O.append(a)
            if (fa > 0 and fb < 0) or (fa < 0 and fb > 0): t = fa / (fa - fb); O.append((a[0] + t * (b[0] - a[0]), a[1] + t * (b[1] - a[1])))
        P = O
        if not P: return []
    return P
S = [J('sigma_%d.json' % n) for n in (21, 36, 55)]; up = []
for s in S:
    up += [c['box'] for c in s['certificates']]; print(s['equations'], 'equations:', len(s['certificates']), 'boxes; gaps', len(gaps(R, up + s['open'])))
    assert not gaps(R, up + s['open'])
M = [J('mixed_105.json'), J('mixed_180.json')]; cert = [c for m in M for c in m['certificates']]; up += [c['box'] for c in cert if c['slope'] == 0]; C = cells(up)
slant = {m: [c['box'] for c in cert if c['slope'] == m] for m in (11, 13)}; left = {m: [c['box'] for c in M[1]['open'] if c['slope'] == m] for m in (11, 13)}
bad = 0                                     # one unit of 1e-6 in Ds after the other, in the slanted coordinate y = De - m (Ds - X0)
for a, c, lo, hi in C:
    for x in range(a, c):
        m = 13 if x < 517700 else 11; y0, y1 = lo - m * (x + 1 - X0), hi - m * (x - X0); y = y0
        for u, v in sorted((q[2], q[3]) for q in slant[m] + left[m] if q[0] <= x and q[1] >= x + 1):
            if u > y: break
            y = max(y, v)
        bad += y < y1
print('cells left by upright boxes:', len(C), '; steps not covered:', bad); assert bad == 0
P = []                                      # open slanted boxes, without what is certified, cut to the cells
for m in left:
    X = sorted({v for q in slant[m] + left[m] for v in q[:2]})
    for a, c in zip(X, X[1:]):
        for u, v in [(q[2], q[3]) for q in left[m] if q[0] <= a and q[1] >= c]:
            y = u; Z = []
            for p, q in sorted((q[2], q[3]) for q in slant[m] if q[0] <= a and q[1] >= c):
                if q <= y or p >= v: continue
                if p > y: Z.append((y, p))
                y = max(y, q)
            if y < v: Z.append((y, v))
            for y, z in Z:
                poly = [(Q(s), Q(t) + m * (Q(s) - X0)) for s, t in ((a, y), (c, y), (c, z), (a, z))]
                for r in C:
                    k = clip(poly, r)
                    if len(k) > 2 and sum(k[i][0] * k[(i + 1) % len(k)][1] - k[(i + 1) % len(k)][0] * k[i][1] for i in range(len(k))): P.append(k)
b = [min(p[0] for k in P for p in k), max(p[0] for k in P for p in k), min(p[1] for k in P for p in k), max(p[1] for k in P for p in k)]
print('what is left lies in', [float(x) / 1e6 for x in b]); assert b[0] >= 517834 and b[1] <= 518593 and b[2] >= 1408653 and b[3] <= 1416376; print('theorem confirmed')
