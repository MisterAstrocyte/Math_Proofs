"""Test of the lemma that exactly eight quadratic forms vanish on all elementary squares.
The proof rests on one rule for the squares outside the surface.  Such a square is the cross section of a tube: of the cube with one
odd coordinate if it separates cubes with 0 and 1 odd coordinates (kind A), of the cube with two if it separates cubes with 2 and 3 (kind B).
Rule: squares of the same kind do not cross; squares of different kinds cross as often as their two tubes have common faces.
Here the crossing numbers are computed without the rule, from the cyclic order of the six bonds around every atom, and compared.
usage: python3 eight.py [a b c ...]      sides of a box, all even; without numbers: ten boxes"""
import sys, os, itertools, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mucube import Mu
def tubes(M):
    """for every square outside the surface: (kind, tube, list of bonds); same order as in Mu"""
    o = []
    for v in M.V:
        for d in range(3):
            a, b = [q for q in range(3) if q != d]; c1, c0 = v, M.sh(v, d, -1); n = {sum(x % 2 for x in c): c for c in (c1, c0)}
            if set(n) == {1, 2}: continue
            q = [M.ei[(v, a)], M.ei[(M.sh(v, a, 1), b)], M.ei[(M.sh(v, b, 1), a)], M.ei[(v, b)]]
            o.append(('A', n[1], q) if set(n) == {0, 1} else ('B', n[2], q))
    return o
def common(M, c, e):
    """number of faces that the two cubes share"""
    return sum(M.sh(c, d, s) == e for d in range(3) for s in (1, -1))
def odd(q):
    s = set()
    for e in q: s ^= {e}
    return s
def test(L):
    t0 = time.time(); M = Mu(L); S = tubes(M); B = [odd(q) for _, _, q in S]; v = [M.q0(b) if b else 0 for b in B]; n = len(S); bad = 0; cross = {}
    for i, j in itertools.combinations(range(n), 2):
        w = B[i] ^ B[j]; x = (M.q0(w) if w else 0) ^ v[i] ^ v[j]                          # crossing number modulo 2
        r = common(M, S[i][1], S[j][1]) % 2 if S[i][0] != S[j][0] else 0
        bad += x != r
        if x: cross.setdefault(i, []).append(j); cross.setdefault(j, []).append(i)
    # relations: squares that bound together with squares of the surface. Elimination over F2 with the crossing form carried along
    def pairing(x, y): return sum(1 for i in x for j in cross.get(i, ()) if j in y) % 2
    piv = {}; rank = 0; rel = 0; bent = 0
    for f in M.sq['S']:
        w = 0
        for e in f: w ^= 1 << e
        while w and w.bit_length() in piv: w ^= piv[w.bit_length()][0]
        if w: piv[w.bit_length()] = (w, frozenset(), 0)
    for i, b in enumerate(B):
        w = 0; x = {i}; q = 0                                                              # q = value of the form on the formal sum x, zero on every single square
        for e in b: w ^= 1 << e
        while w and w.bit_length() in piv:
            u, y, qy = piv[w.bit_length()]; w ^= u; q ^= qy ^ pairing(x, y); x = x ^ y
        if w: piv[w.bit_length()] = (w, frozenset(x), q); rank += 1
        else: rel += 1; bent += q
    g = M.g; count = 0 if bent else 2 ** (2 * g - rank)
    print('x'.join(map(str, L)), 'atoms', M.N, 'g', g, '| pairs', n * (n - 1) // 2, 'against the rule', bad, '| rank', rank, '= 2g -', 2 * g - rank, '| relations', rel, 'violated', bent, '| forms', count, '| %.0f s' % (time.time() - t0), flush=True)
    return bad == 0 and count == 8
if __name__ == '__main__':
    a = [int(x) for x in sys.argv[1:]]
    Ls = [tuple(a[i:i + 3]) for i in range(0, len(a), 3)] or [(2, 2, 2), (2, 2, 4), (2, 4, 4), (4, 4, 4), (2, 2, 6), (2, 4, 6), (4, 4, 6), (2, 6, 8), (4, 6, 6), (6, 6, 6)]
    print('all as in the lemma:', all([test(L) for L in Ls]))
