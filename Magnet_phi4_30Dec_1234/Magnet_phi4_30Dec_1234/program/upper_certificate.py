#!/usr/bin/env python3
"""The upper magnet U: the weight of the spin s is (1 + s^2/21)^16 exp(-(1.51 s^2 + 10^-50 s^4)).  Whole numbers in units of 2^-256, rounded to
the safe side; 60 moments are kept, the rest is bounded.  Two inverse temperatures b1 < b2 (units 10^-20) are followed for STEPS
doublings; then the entry condition of the region of number 8 is tested."""
import json, os, sys
from fractions import Fraction as F
from math import factorial as f, comb
sys.set_int_max_str_digits(0) if hasattr(sys, 'set_int_max_str_digits') else None
K = 60
def root3(n):
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        y = (2 * x + n // (x * x)) // 3
        if y >= x: return x
        x = y
def powers(M, k, e, n, ONE):
    r = [ONE]
    for _ in range(n - 1): r.append(r[-1] * k // M + e)
    return r
q = F(3149802625, 10 ** 10) * F(68, 25)
class Tab:                          # the tables for K moments
    def __init__(t, K, M, ONE):
        kN = root3(ONE ** 3 // 32); assert kN ** 3 * 32 <= ONE ** 3 < (kN + 1) ** 3 * 32
        t.ONE = ONE; t.K = K; t.MM = M; t.MO = M * M * ONE * ONE; t.D = [f(2 * i) // f(i) for i in range(2 * K)]
        t.Klo, t.Khi = powers(ONE, kN, 0, 2 * K, ONE), powers(ONE, kN + 1, 1, 2 * K, ONE)
        t.W, t.V = powers(25, 43, 1, 2 * K, ONE), powers(43, 25, 1, K, ONE); t.C = []
        for k in range(K):
            x = q ** (k + K) * F(f(2 * k + 2 * K) * f(k) * f(K), f(2 * k) * f(2 * K) * f(k + K)) * ONE / F(43, 25) ** K
            t.C.append(-((-x.numerator) // x.denominator))
big, usual = Tab(120, 2 ** 1800, 2 ** 512), Tab(60, 2 ** 700, 2 ** 256); W = usual.W; FIRST = 6; ONE = 2 ** 256
def shift(l):
    r = []
    for a in reversed(l): r = [x + y for x, y in zip([a] + r, r + [0])]
    return r
def quad(e, Kt, g, D, K, MM, MO):
    G = [a * MM // d + e for a, d in zip(g, D)]; c = [0] * (2 * K - 1)
    for i, a in enumerate(G):
        for j, b in enumerate(G): c[i + j] += a * b
    return shift([x * d * k // MO + e for x, d, k in zip(c, D, Kt)])
def double(s, t=usual):
    lo, hi, T = s; K, C, V, W, ONE = t.K, t.C, t.V, t.W, t.ONE
    cl, ch = quad(0, t.Klo, lo, t.D, K, t.MM, t.MO), quad(1, t.Khi, hi, t.D, K, t.MM, t.MO)
    E = (2 * (sum(a * b for a, b in zip(hi, C)) // ONE + 1) * T + T * T) // ONE + 1
    l0, h0 = cl[0], ch[0] + E
    return ([ONE] + [c * ONE // h0 for c in cl[1:K]], [ONE] + [(c + (E * v // ONE + 1)) * ONE // l0 + 1 for c, v in zip(ch[1:K], V[1:])],
            (sum(a * b for a, b in zip(ch[K:], W[K:])) // ONE + 1 + E) * ONE // l0 + 1)
odd = [1]
for l in range(1, 200): odd.append(odd[-1] * (2 * l - 1))
EE = 10 ** 40                       # the moments of exp(-(1.51 s^2 + 10^-50 s^4)) are those of the Gaussian up to the factor 1 - 1 / EE
g = [sum(comb(16, j) * 21 ** (16 - j) * odd[l + j] * 100 ** (l + j) * 302 ** (16 - j) for j in range(17)) for l in range(120)]
def first(b):                       # bounds for the sequence of the atom at the inverse temperature b / 10^20 <= 1
    O2 = big.ONE; assert b <= 10 ** 20
    lo = [O2 * (b ** l * g[l]) * (EE - 1) // ((2 * 10 ** 20) ** l * f(l) * 302 ** l * g[0] * EE) for l in range(120)]
    hi = [O2 * (b ** l * g[l]) * EE // ((2 * 10 ** 20) ** l * f(l) * 302 ** l * g[0] * (EE - 1)) + 1 for l in range(120)]
    return lo, hi, O2 // 10 ** 15 + 1
def start(b):
    s = first(b)
    for _ in range(FIRST): s = double(s, big)
    lo, hi, T = s                   # from here on 60 moments
    u = big.ONE // ONE
    return [x // u for x in lo[:60]], [x // u + 1 for x in hi[:60]], (sum(a * b for a, b in zip(hi[60:], big.W[60:120])) // big.ONE + 1 + T) // u + 1
def run(b, steps):
    s = start(b)
    for _ in range(steps - FIRST): s = double(s)
    lo, hi, T = s; u = 2 ** 64
    return [x // u for x in lo[:37]], [x // u + 1 for x in hi[:37]], (sum(a * b for a, b in zip(hi[37:], W[37:K])) // ONE + 1 + T) // u + 1
d = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'region_data.json')))
bb = [int(x) for x in d['limit']]; ell = [int(x) for x in d['functional']]; bb += [0] * (37 - len(bb))
O6 = 2 ** 192; W6 = [O6]
for _ in range(36): W6.append(W6[-1] * 43 // 25 + 1)
wt = [100, 396, 170, 128, 172, 179, 154, 118] + [100] * 29
dot = lambda a, b: sum(x * y for x, y in zip(a, b)); L0 = dot(ell, bb)
Lx = lambda l: F(dot(ell, l) - L0, O6 ** 2)
def rest(s1, s2): return F(sum(wt[m] * W6[m] * max(s2[1][m] - bb[m], bb[m] - s1[0][m]) for m in range(37)) + 396 * s2[2] * O6, 100 * O6 ** 2)

B1, B2, STEPS = 99918686500535697408, 99918686500535762944, 62
if __name__ == '__main__':
    s1, s2 = run(B1, STEPS), run(B2, STEPS)
    print('growing coordinate at b1 between %.4e and %.4e' % (Lx(s1[0]), Lx(s1[1])))
    print('growing coordinate at b2 between %.4e and %.4e' % (Lx(s2[0]), Lx(s2[1])))
    print('distance in all other directions at most %.4e' % rest(s1, s2))
    assert Lx(s1[1]) <= F(-8, 10 ** 7) and Lx(s1[0]) >= F(-18, 10 ** 7) and Lx(s2[0]) >= F(8, 10 ** 7) and Lx(s2[1]) <= F(18, 10 ** 7) and rest(s1, s2) <= F(352, 10 ** 6)
    print('entry condition: satisfied')
