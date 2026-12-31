#!/usr/bin/env python3
"""The phi^4 atoms with the density exp(-(x s^2 + s^4)) at their critical points (measured, not proved).
Usage: python3 phi_family.py OUT.json        needs mpmath; about five minutes.
The doubling is done exactly for 64 moments, in whole numbers in units of 2^-300; the critical point is found by bisection."""
import json, math, sys
import mpmath as mp
mp.mp.dps = 80
N, B = 64, 300; ONE = 1 << B; KAP = mp.mpf(2) ** (mp.mpf(-5) / 3)
fx = lambda x: int(mp.floor(x * ONE))
KP = [fx(KAP ** q) for q in range(2 * N)]
D = [math.factorial(2 * q) // math.factorial(q) for q in range(2 * N + 1)]
C = [[math.comb(q, m) for m in range(N)] for q in range(2 * N)]
def double(f):                                  # f[l] = <(phi^2/2)^l> / l!
    g = [(f[i] << 200) // D[i] for i in range(N)]; a = [0] * (2 * N - 1)
    for i, gi in enumerate(g):
        for j in range(N): a[i + j] += gi * g[j]
    a = [(((a[q] * D[q]) >> 400) * KP[q]) >> (2 * B) for q in range(2 * N - 1)]
    r = [sum(C[q][m] * a[q] for q in range(m, 2 * N - 1)) for m in range(N)]
    return [(x << B) // r[0] for x in r]
def start(m): return [fx(m[l] / m[0] / (mp.mpf(2) ** l * mp.factorial(l))) for l in range(N)]
def ising(b): return start([mp.mpf(b) ** l for l in range(N)])
def phi4(x):                                    # the moments by the rule of the middle points (very exact for such functions)
    x = mp.mpf(x); R = mp.sqrt((-x + mp.sqrt(x * x + 4 * 600)) / 2); n = 1200; h = R / n
    s = [((i + mp.mpf(1) / 2) * h) ** 2 for i in range(n)]; w = [mp.exp(-x * y - y * y) for y in s]; m = []
    for _ in range(N): m.append(mp.fsum(w)); w = [a * b for a, b in zip(w, s)]
    return lambda b: start([mp.mpf(b) ** l * m[l] for l in range(N)])
def side(f, n=400):                             # +1: cold, -1: warm
    for _ in range(n):
        f = double(f); v = f[1] / ONE * 2
        if v > 1.1: return 1
        if v < .4: return -1
    return 0
def critical(law):
    m = mp.mpf(2 * law(1)[1]) / ONE; lo, hi = mp.mpf('0.58') / m, mp.mpf('1.185') / m
    for _ in range(85):
        b = (lo + hi) / 2
        if side(law(b)) > 0: hi = b
        else: lo = b
    b = (lo + hi) / 2; f = law(b); v = [2 * f[1] / ONE]
    for _ in range(70): f = double(f); v.append(2 * f[1] / ONE)
    return b, m, v
out = {}
for name, law in [('ising', ising)] + [(x, phi4(x)) for x in (-20, -8, -5, -3, -2, -1, 0, 1, 3, 10, 30, 100, 300, 1000)]:
    b, m, v = critical(law); W = 0.7174
    n = next(k for k in range(len(v)) if all(abs(y - W) < .02 for y in v[k:66]))
    out[str(name)] = dict(beta=mp.nstr(b, 12), beta_m=float(b * m), first=n, v=v)
    print(name, mp.nstr(b, 12), round(float(b * m), 5), n, [round(v[k], 4) for k in (0, 10, 30, 50, 60, 66)], flush=True)
    if len(sys.argv) > 1: json.dump(out, open(sys.argv[1], 'w'))
