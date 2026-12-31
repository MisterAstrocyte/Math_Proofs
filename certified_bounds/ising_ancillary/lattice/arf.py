"""The signed sum of all Pfaffians against the sum over all spin states, modulo 2^31-1.  usage: python3 arf.py 2 2 4   (2 4 4 takes several minutes; needs gcc)"""
import sys, subprocess, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mucube import W
subprocess.run(['gcc', '-O3', '-o', W + 'arfsum', W + 'arfsum.c'], check=True)
from arfcheck import *
L = tuple(int(x) for x in sys.argv[1:4]) or (2, 2, 2); M = Mu(L)
for t in (3, 123456789):
    s, odd, m, n = arf_sum(M, t); e = spin_sum(L, t); print(L, 'sites', M.N, 'genus', M.g, 'terms', n, 'with sign -', odd, 't =', t, 'signed sum', s, 'spin sum', e, 'EQUAL' if s == e else 'DIFFERENT', flush=True)
