# Tests in ordinary numbers for the theorem at the edge and for the drifting exponent (Section 2, "From typical distances to all distances").  31 December 2026.
# V(r) = r^3 * int_0^oo S(t) t^2 k(t/r) dt ,  k = integral of (h*h) over the sphere, h = product of tents, d = 3
import json, math, os
import numpy as np
from numpy import sin, cos, log
OUT = os.path.dirname(os.path.abspath(__file__))
def b(t):
    t = np.abs(t); return np.where(t <= 1, 2/3 - t**2 + t**3/2, np.where(t <= 2, (2 - t)**3/6, 0.0))
xg, wg = np.polynomial.legendre.leggauss(120)
ph = (np.arange(240) + .5)*2*np.pi/240
C = xg[:, None]; Sn = np.sqrt(1 - C**2)
def k(rho):
    return float(np.sum(wg[:, None]*b(rho*C)*b(rho*Sn*np.cos(ph))*b(rho*Sn*np.sin(ph)))*2*np.pi/240)
rho = np.linspace(0, 2*math.sqrt(3), 700); K = np.array([k(r) for r in rho])
print("k(0)=", K[0], "exact", 4*np.pi*(2/3)**3, " int k rho^2 =", np.trapezoid(K*rho**2, rho), "exact 1")
ln2 = math.log(2)
# S(t) = exp(-E(log2 t))
def V_list(E, kmax, kmin=0):
    rm = (rho[1:] + rho[:-1])/2; dr = np.diff(rho); Km = (K[1:] + K[:-1])/2
    out = []
    for kk in range(kmin, kmax + 1):
        lt = kk + np.log2(rm); e = E(lt); e0 = E(np.array([float(kk)]))[0]
        out.append(6*kk - e0/ln2 + np.log2(np.sum(np.exp(-(e - e0))*rm**2*Km*dr)))
    return np.array(out)
res = {}
def show(name, E, kmax):
    lv = V_list(E, kmax); v = np.diff(lv); S = np.concatenate([[0], np.cumsum(v - 5)])
    supw = max((S[j] - np.min(S[:j+1])) for j in range(len(S)))
    print(f"{name:34s} mean slope {(lv[-1]-lv[0])/kmax:.4f}  last slope {v[-1]:.4f}  largest rise of V/L^5 (log2) {supw:.4f}  total fall {S[-1]:.3f}")
    res[name] = dict(mean=float((lv[-1]-lv[0])/kmax), last=float(v[-1]), rise=float(supw), fall=float(S[-1]))
    return lv, v
show("1/r (free field)", lambda l: l*ln2, 200)
show("r^-1.036", lambda l: 1.036*l*ln2, 200)
Elog = lambda l: l*ln2 + np.log(np.logaddexp(np.log(4.0), l*ln2))
lvlog, vlog = show("1/(r log(4+r))", Elog, 400)
I = 1/np.trapezoid(rho*K, rho)   # 1 / int int h(u)h(v)/|u-v|
for kk in (20, 100, 400):
    norm = lvlog[kk]*ln2
    row = [math.exp(6*kk*ln2 - Elog(np.array([kk + math.log2(u)]))[0] - norm)*u/I for u in (0.1, 1, 10)]
    print("  view from 2^%d: S(u)*|u|/A*  at |u|=0.1,1,10:" % kk, ["%.4f" % x for x in row]); res["log view 2^%d" % kk] = row
print("A* =", I); res["A_star"] = float(I)
def Edrift(l):      # local exponent 1.2 + 0.15 sin(log(1+log2 r))
    t = np.maximum(l, 0.0)
    return ln2*np.where(l < 0, 1.2*l, 1.2*t + 0.15*((1+t)/2*(sin(log(1+t)) - cos(log(1+t))) + 0.5))
lv, v = show("drifting exponent", Edrift, 3000)
print("  slopes at k=100,300,1000,2500:", [round(float(v[j]), 3) for j in (100, 300, 1000, 2500)])
def Erare(l):       # exponent 1.04, but 1.0 on [2^i, 2^i+i]
    e = 1.04*l
    for i in range(3, 12): e = e - 0.04*np.clip(l - 2**i, 0, i)
    return e*ln2
lv, v = show("rare windows of free field", Erare, 2047 + 12)
S = np.concatenate([[0], np.cumsum(v - 4.96)])
print("  log2 V(L)/log2 L at the end:", round(float(lv[-1]/2059), 4), " rise above slope 4.96 in window i:", [round(float(S[2**i+i] - S[2**i]), 3) for i in range(3, 12)])
# Lemma R (Lemma 25 of the paper): F(t) = 2 pi int_t^oo exp(-(r^2-t^2)/(4R^2)) S(r) r dr must be completely monotone if S is mirror positive.
# Second difference F(t0)-2F(t1)+F(t2) >= 0 is necessary.  For S = r^-a it must fail for a < 1 (unitarity bound) when R is large.
z, wz = np.polynomial.legendre.leggauss(4000)
def F(t, a, R):
    y = 14*R*((z + 1)/2)**2; w = 14*R*wz*(z + 1)/2     # r^2 = t^2 + y^2
    return 2*np.pi*np.sum(w*y*np.exp(-y**2/(4*R*R))*(t*t + y*y)**(-a/2))
print("Lemma R, second difference at t = 1, 2, 3 divided by F(2), R = 40:")
for a in (0.5, 0.9, 1.0, 1.036, 1.5):
    d2 = (F(1, a, 40.) - 2*F(2, a, 40.) + F(3, a, 40.))/F(2, a, 40.)
    lim = [(F(t, a, 4000.) - F(t + 1e-3, a, 4000.))/1e-3/(2*np.pi*(t + 5e-4)**(1 - a)) for t in (1., 3.)]
    print(f"  S = r^-{a}: {d2:+.3e}   (-F'(t))/(2 pi t S(t)) at t=1,3 for R=4000: {lim[0]:.4f} {lim[1]:.4f}")
    res["lemma R a=%g" % a] = [float(d2)] + [float(x) for x in lim]
json.dump(res, open(OUT + "/edge_tests.json", "w"), indent=1)
