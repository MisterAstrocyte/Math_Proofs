# Evaluation of the two tests in the paper "A polynomial-time algorithm for the critical temperature of the three-dimensional Ising model" (Viet Dang, Dresden)
# needs numpy and scipy.   usage: python3 evaluate.py            evaluates data/warm.txt and data/cold.txt
#                                 python3 evaluate.py collect    first writes these two files from data/w_*.bin and data/c_*.bin
import sys, glob, os, numpy as np
from scipy.special import ive
from scipy.integrate import quad

folder = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data')
if sys.argv[1:] == ['collect']:
    for name, letter, n, head in (('warm', 'w', 3, 'Y, V, largest weight of a cluster; one line for each magnet'),
                                  ('cold', 'c', 17, 'means of S_i S_j for the cubes of side 8, 16, 24, 32 (4 x 4 numbers), mean of the bonds in the cube of side 8; one line for each magnet')):
        files = sorted(glob.glob(folder + '/' + letter + '_*.bin'), key=lambda f: int(os.path.basename(f)[2:-4]))
        np.savetxt(folder + '/' + name + '.txt', np.concatenate([np.fromfile(f).reshape(-1, n) for f in files]), fmt='%.10g', header=head)

S = 1e8
def integral(f, n):                               # of f over s from 0 to infinity, where f(s) = n (4 pi s)^(-3/2) for large s
    g = lambda v: f(np.exp(v)) * np.exp(v)
    x = np.linspace(-32, np.log(S), 60)
    return sum(quad(g, p, q, epsabs=0, epsrel=1e-11, limit=200)[0] for p, q in zip(x[:-1], x[1:])) + 2 * n * (4 * np.pi) ** -1.5 / S ** 0.5
# Green function of the lattice: C(x) = integral of p_s(x1) p_s(x2) p_s(x3) with p_s(n) = exp(-2s) I_n(2s)
C0 = integral(lambda s: ive(0, 2 * s) ** 3, 1)
C1 = integral(lambda s: ive(1, 2 * s) * ive(0, 2 * s) ** 2, 1)
def pairs(La, Lb):                                # sum of C(x - y) for x, y in two cubes with the same centre
    m = {}
    for i in range(La):
        for j in range(Lb):
            d = abs(i + (Lb - La) // 2 - j); m[d] = m.get(d, 0) + 1
    d = np.array(list(m)); c = np.array(list(m.values()), float)
    return integral(lambda s: float((c * ive(d, 2 * s)).sum()) ** 3, (La * Lb) ** 3)
print('C(0) = %.12f, and C(0) - C(e1) differs from 1/6 by %.1e' % (C0, abs(C0 - C1 - 1 / 6)))

# ---- cold side: K = 0.2223, cube with 64^3 sites, u = 1_16 + 1_24
t = np.tanh(0.2223); c0 = t + 1 / t
J = pairs(16, 16) + 2 * pairs(16, 24) + pairs(24, 24)
D = np.loadtxt(folder + '/cold.txt')
q = D[:, :16].reshape(-1, 4, 4); X = (q[:, 1, 1] + 2 * q[:, 1, 2] + q[:, 2, 2]) / J + 2 * D[:, 16]
P = np.cumsum(np.log10(1 + 0.1 * (X - c0)))
print('cold side: J = %.1f, t + 1/t = %.6f, %d magnets, mean of X = %.3f +- %.3f, smallest %.2f, largest %.2f' % (J, c0, len(X), X.mean(), X.std(ddof=1) / len(X) ** .5, X.min(), X.max()))
print('           product = 10^%.2f, so K_c < 0.2223 with an error probability of at most %.1e' % (P[-1], 10 ** -P.max()))

# ---- warm side: K0 = 0.2203, K1 = 0.2204, ball |x|^2 <= 925, starts |z|^2 <= 49
t0, t1 = np.tanh(0.2203), np.tanh(0.2204); al = C0 + C1
g = ((t0 + 1 / t0) * al - 1) / (1 + 2 * al); rho = (1 - t0) / (1 - t0 * g); y6 = 6 * (1 / (1 + t0) - 1 / (1 + t1))
print('warm side: gbar = %.6f, rhobar = %.6f, rhobar t0 = %.9f, 6y = %.9e' % (g, rho, rho * t0, y6))
Y, V, W = np.loadtxt(folder + '/warm.txt').T; n = len(Y)
a, s, L = 280.0, 0.0232, np.log(1e7)
vbar = V.mean() / (1 - 1.5 * s - L / (n * s)); tau = 2 * vbar / a * np.exp(-a * a / (2 * vbar))
P = np.log10(1 + (1 - tau - np.minimum(Y, a)) / a).sum()
print('           %d magnets, mean of Y = %.4f +- %.4f, largest %.1f' % (n, Y.mean(), Y.std(ddof=1) / n ** .5, Y.max()))
print('           mean of V = %.1f, vbar = %.1f, tau = %.5f, largest weight of a cluster %.1f' % (V.mean(), vbar, tau, W.max()))
print('           product = 10^%.2f, so K_c > 0.2204 with an error probability of at most %.1e' % (P, 10 ** -P + 1e-7))
