# Section 8 of "Is there no exact number of the critical Ising magnet?": an independent test of the direct coupling g = a u^2/2 of the energies.
# Two critical planes are rolled up to cylinders with L atoms around and joined atom by atom with a small coupling u.
# The states "energy in plane 1" and "energy in plane 2" have the same dimension.  In the second order in u they are mixed.
# We compute this mixing exactly for L = 4 ... Lmax from the transfer matrix of ONE plane (all its eigenvectors).
# Expected for large L:   c L^(7/2) + c' L^(3/2) + c'' L^(-1/2) + ...  (from u; c is known exactly)
#                         - a/pi + O(1/L^2)                          (from the direct coupling g = a u^2/2, a from logarithm.py)
# Start in this folder: python3 cylinder.py 14      (3 minutes, 4 GB; "python3 cylinder.py 12" takes 3 seconds)
import sys, math, json
import numpy as np
import mpmath as mp
mp.mp.dps = 40
K = 0.5*math.log(1+math.sqrt(2)); Lmax = int(sys.argv[1]) if len(sys.argv) > 1 else 14
A = mp.mpf("0.49728314604242"); B2 = mp.mpf("0.70338016")         # a, and the amplitude of the critical correlation of the plane

def mixing(L):
    n = 2**(L-1); s = np.arange(n)                        # states with the last spin up; the others follow by the turn of all spins
    spin = 1-2*((s[:, None] >> np.arange(L)) & 1).astype(np.int8)           # n x L
    E = (spin*np.roll(spin, -1, axis=1)).sum(1).astype(float); w = np.exp(0.5*K*(E-L))
    ov = (spin.astype(np.float32) @ spin.T.astype(np.float32)).astype(float)         # sum_x s_x s'_x
    T = np.exp(K*(ov-L)); T *= w[:, None]; T *= w
    R = np.exp(K*(-ov-L)); R *= w[:, None]; R *= w; del ov
    le, ve = np.linalg.eigh(T+R); ground, energy = ve[:, -1].copy(), ve[:, -2].copy(); l0, l1 = le[-1], le[-2]; del ve
    T -= R; del R
    lo, vo = np.linalg.eigh(T); del T
    sp = spin.astype(float); q = lo/math.sqrt(l0*l1)                         # q_n q_m = (Lambda_n Lambda_m)/(Lambda_0 Lambda_e)
    Mg, Me = vo.T @ (ground[:, None]*sp), vo.T @ (energy[:, None]*sp); del vo          # <n| s_x |0>, <n| s_x |e>
    X, Y = Mg*Me[:, :1], Me*Mg[:, :1]; tot = 0.0
    for i in range(0, n, 256):
        p = q[i:i+256, None]*q[None, :]; tot += np.sum((X[i:i+256] @ Y.T)*(1+p)/(1-p))
    return [L/(2*math.pi)*math.log(l0/x) for x in (lo[-1], l1)], -L/(2*math.pi)*0.5*L*tot

gam = lambda x: mp.gamma(x)/mp.gamma(1-x)
c = -B2**2/8*(2*mp.pi)**(-mp.mpf(5)/2)*mp.pi*gam(-mp.mpf(3)/8)**2*gam(mp.mpf(7)/4)
Ls, y = [], []
for L in range(4, Lmax+1):
    d, v = mixing(L); Ls.append(L); y.append(v)
    print("L = %2d: dimensions of spin and energy %.6f %.6f, mixing %.10f, divided by c L^(7/2): %.6f" % (L, d[0], d[1], v, v/float(c*mp.mpf(L)**3.5)), flush=True)
json.dump(dict(L=Ls, mixing=y), open("cylinder.json", "w"))

def fit(J1, J2, known, drop=0):
    ex = [mp.mpf(7)/2-2*j for j in range(1 if known else 0, J1)]+[-2*mp.mpf(j) for j in range(J2)]
    use = Ls[len(Ls)-len(ex)-drop:len(Ls)-drop]; M = mp.matrix(len(ex), len(ex)); b = mp.matrix(len(ex), 1)
    for i, L in enumerate(use):
        b[i] = mp.mpf(y[Ls.index(L)])-(c*mp.mpf(L)**(mp.mpf(7)/2) if known else 0)
        for j, e in enumerate(ex): M[i, j] = mp.mpf(L)**e
    x = mp.lu_solve(M, b); return float(x[0]), float(x[J1-(1 if known else 0)])
print("the leading factor c: exact %.8f, from fits %s" % (float(c), ", ".join("%.8f" % fit(J1, J2, False)[0] for J1, J2 in ((3, 2), (3, 3), (4, 3)))))
print("the constant, from exact fits through the largest sizes, c known (number of powers of the two kinds; largest size, and one less):")
for J1, J2 in ((2, 1), (3, 1), (3, 2), (4, 2), (4, 3), (5, 3), (5, 4)):
    if J1-1+J2+1 <= len(Ls): print("   %d+%d: %.6f  %.6f" % (J1, J2, fit(J1, J2, True)[1], fit(J1, J2, True, 1)[1]))
print("expected constant -a/pi = %.6f" % float(-A/mp.pi))
