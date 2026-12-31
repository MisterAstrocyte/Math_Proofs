"""Exact proof of det A(k) = ((1-t^2)^12 D(k))^2 for the most symmetric term: both sides are compared at 49*9^3 places modulo five primes.  usage: python3 identity.py (needs gcc)"""
import subprocess, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from math import prod
from mucube import *
M = Mu((2, 2, 2)); u0, base, qb, duals, q = homology(M); sq = [f for k in 'SAB' for f in M.sq[k]]
val = lambda u, S: M.q0(sorted(S)) ^ (sum(u >> e & 1 for e in S) & 1)
# the forms that vanish on all 24 squares; take the one whose Pfaffian vanishes at k=0
for lam in range(1 << (2 * M.g)):
    u = u0
    for k in range(2 * M.g):
        if lam >> k & 1: u ^= duals[k]
    if any(val(u, S) for S in sq): continue
    p = 2 ** 31 - 1; t = 12345; F = pf(matrix(M, u, t, p), p); Q0 = pow(1 + t * t, 8, p) * pow(1 - 10 * t * t + t ** 4, 2, p) % p
    if F == Q0: break
else: raise SystemExit('no such form')
n = 2 * M.nE; sg = [[0] * n for _ in range(n)]; pw = [[0] * n for _ in range(n)]; c = [(-1 if u >> (a // 2) & 1 else 1, 1) if a % 2 == 0 else (1, 0) for a in range(n)]
for hs in M.at:
    for i in range(6):
        for j in range(i + 1, 6): a, b = hs[i], hs[j]; sg[a][b] = c[a][0] * c[b][0]; sg[b][a] = -sg[a][b]; pw[a][b] = pw[b][a] = c[a][1] + c[b][1]
J = [(2 * e, 2 * e + 1, d if v[d] == 1 else -1) for e, (v, d) in enumerate(M.E)]; assert all(sum(1 for x in r if x) == 5 for r in sg) and all(sg[a][b] == 0 for a, b, _ in J)
open(W + 'identity.txt', 'w').write('\n'.join(' '.join(f'{sg[i][j]} {pw[i][j]}' for j in range(n)) for i in range(n)) + '\n' + '\n'.join(f'{a} {b} {d}' for a, b, d in J) + '\n')
subprocess.run(['gcc', '-O3', '-o', W + 'identity', W + 'identity.c'], check=True)
P = [2147483647, 2147483629, 2147483587, 2147483579, 2147483563]; assert all(all(m % q for q in range(3, 46342, 2)) for m in P)
for p in P: print(subprocess.run([W + 'identity', W + 'identity.txt', str(p)], capture_output=True, text=True, check=True).stdout.strip(), flush=True)
assert prod(P) > 2 * (6 ** 48 + 22656 ** 2); print('the product of the primes exceeds twice the largest possible coefficient: the identity is proved')
