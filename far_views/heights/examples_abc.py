# Numbers for Examples A and B of the appendix: S(r) = (1/r) int exp(-m r) dnu(m), integrated in l = log2(1/m).
# Agent "heights", 31 December 2026.  Ordinary numbers.
import json, math, os
import numpy as np
OUT = os.path.dirname(os.path.abspath(__file__)); ln2 = math.log(2); a = 0.04
def g(x, logw, lo, hi, n=200001):          # log of r S(r) at r = 2^x
    l = np.linspace(max(lo, x - 12), hi, n)
    e = logw(l) - np.exp(np.minimum((x - l)*ln2, 50.0)); m = e.max()
    return m + np.log(np.trapezoid(np.exp(e - m), l))
def wA(l):
    y = -a*l*ln2
    for i in range(2, 9): y = np.where((l >= 2**i) & (l <= 2**i + i), -1e9, y)
    return y
def al(t): return (2 + np.sin(t))/10
def wB(l):
    lam = np.maximum(l*ln2, 1e-9); return -lam*al(np.log(np.maximum(lam, 1.0)))
res = {"A": {}, "B": {}}
print("Example A: r S(r) at r = u L_i divided by its value at L_i, u = 1/8, 1/2, 1, 2, 8")
for i in (4, 5, 6, 7, 8):
    x = 2**i + i/2; b = [g(x + t, wA, 0, x + 700) for t in (-3, -1, 0, 1, 3)]
    res["A"][i] = [round(float(math.exp(q - b[2])), 4) for q in b]; print(i, res["A"][i])
mx = max(math.exp(g(x, wA, 0, x + 700) + a*x*ln2)*ln2 for x in np.linspace(0, 300, 601))/math.gamma(a)
res["A"]["max of r^(1+a) S(r) / Gamma(a)"] = mx; print("max of r^(1+a) S(r) / Gamma(a):", round(mx, 6))
print("Example B: r = 2^x, minus the slope of r S(r), beta(log log r)")
for x in (30., 100., 1000., 10000., 100000.):
    s = -(g(x + 1, wB, 2, x + 900) - g(x - 1, wB, 2, x + 900))/(2*ln2); t = math.log(x*ln2)
    res["B"][x] = [round(float(s), 4), round(float(al(t) + math.cos(t)/10), 4)]; print(x, res["B"][x])
json.dump(res, open(os.path.join(OUT, "examples_abc.json"), "w"), indent=1)
