# Second check for the paper "Is there no exact number of the critical Ising magnet?": the third step of the infrared estimate, int |Q^|^2 E^(-1/2) dp/(2 pi)^2 <= L^3, and the mirror bounds (a) on a small square with free walls
import os, math, itertools
os.environ["OMP_NUM_THREADS"]="1"; os.environ["OPENBLAS_NUM_THREADS"]="1"
import numpy as np
from scipy.special import ive
from scipy.integrate import quad
def A(L, r):                       # sum_{i,j<=L} p_r(i-j), p_r(n) = exp(-2r) I_n(2r)
    n = np.arange(1, L); return L*ive(0, 2*r) + 2*np.sum((L-n)*ive(n, 2*r))
for L in (1, 2, 3, 5, 8, 16, 32, 64):
    f = lambda y: 2*A(L, y*y)**2   # r = y^2, r^(-1/2) dr = 2 dy
    v = quad(f, 0, L, limit=400)[0] + quad(f, L, 50*L, limit=400)[0]
    tail = 2*(L*L/(2*math.sqrt(math.pi)))**2/(50*L)      # p_r(n) <= about 1/(2 sqrt(pi r)) for large r
    v = (v+tail)/math.sqrt(math.pi)
    print(f"L={L:<3} integral / L^3 = {v/L**3:.4f}   (must be <= 1)")
# exact enumeration on a 4 x 4 square: mirror inequality for the diagonal and for a vertical line
n = 4; sites = [(i, j) for i in range(n) for j in range(n)]; idx = {s: a for a, s in enumerate(sites)}
bonds = [(idx[s], idx[(s[0]+1, s[1])]) for s in sites if s[0]+1 < n] + [(idx[s], idx[(s[0], s[1]+1)]) for s in sites if s[1]+1 < n]
S = (((np.arange(2**15)[:, None] >> np.arange(16)) & 1)*2-1).astype(np.int8)
en = sum((S[:, a]*S[:, b]).astype(np.int32) for a, b in bonds)
worst = 1
for K in (0.1, 0.3, 0.44, 0.8):
    w = np.exp(K*(en-en.max())); w /= w.sum()
    G = (S.T*w) @ S.astype(float)
    for R in (lambda s: (s[1], s[0]), lambda s: (n-1-s[0], s[1])):
        side = (lambda s: s[0]-s[1]) if R((0, 1)) == (1, 0) else (lambda s: s[0]-(n-1)/2)
        for x in sites:
            for y in sites:
                if side(x)*side(y) >= 0: worst = min(worst, G[idx[x], idx[y]]-G[idx[x], idx[R(y)]])
print("mirror inequality <s_x s_y> >= <s_x s_Ry> on the 4 x 4 square, all pairs, four couplings, two mirrors:", "holds up to 1e-12" if worst > -1e-12 else "FAILS by %g" % worst)
# fractions in [4/7, 2/3]
from fractions import Fraction as F
print("fractions p/q in [4/7,2/3] with q <= 12:", *sorted({F(p, q) for q in range(1, 13) for p in range(1, q+1) if F(4, 7) <= F(p, q) <= F(2, 3)}, key=lambda f: f.denominator))
