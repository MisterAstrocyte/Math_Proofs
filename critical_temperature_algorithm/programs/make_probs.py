# probabilities of the heat bath with 128 binary digits: a site with z neighbours, k of them up, becomes up with probability 1/(1+exp(-2K(2k-z)))
# usage: python3 make_probs.py K file      (needs mpmath);  also prints floor(2^64 (1-exp(-2K))) for warm_exact
import sys
from mpmath import mp, mpf, exp, floor
mp.prec = 400
K = mpf(sys.argv[1])
with open(sys.argv[2], 'w') as f:
    for z in range(7):
        for k in range(z + 1):
            p = 1 / (1 + exp(-2 * K * (2 * k - z)))
            f.write('%d %d %s\n' % (z, k, format(int(floor(p * mpf(2) ** 128)), '0128b')))
print(int(floor(mpf(2) ** 64 * (1 - exp(-2 * K)))))
