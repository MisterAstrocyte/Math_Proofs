#!/usr/bin/env python3
"""check.py -- exact checks for RESULT.md (library agent, 28 Dec 2026).

Even-subgraph polynomial EG(G; w) = sum over edge sets A in which every vertex has even degree
of prod_{e in A} w_e.  For the Ising magnet Z = 2^N prod_e cosh K_e * EG(G; tanh K).

What is checked (all exact, rational arithmetic, no floating point):
  1. the triangle gadget: signature [15/16, 3/8, 3/8, 0] on (c_in, a, c_out);
  2. the chain graph Gamma_m: EG = p^(2m^2) * perm(I + Lambda Y) as polynomials, m = 1, 2, 3,
     with tuned constants (Lambda = I) and with untuned constants (general Lambda);
  3. the projection: PERM_m(X) = EG(Gamma_2m + one corrector cycle; 0/1/constants/variables), m = 1, 2;
  4. the embedding of Gamma_m (m = 1, 2) and of the full projection graph for m = 1 into the
     two-layer box L x L x 2: vertex-disjoint paths, unit grid steps, series reduction gives back the
     same weighted graph, and EG of the box subgraph equals the target polynomial;
  5. high-temperature expansion on a 2x2x2 box (sanity check of EG = Z / (2^N prod cosh));
  6. sizes L(m) of the boxes.
Only the Python standard library is used.  Run: python3 check.py > check_out.txt
"""
from fractions import Fraction as Fr
from itertools import permutations, combinations, product
import random, sys, time

T0 = time.time()

# ---------------------------------------------------------------- polynomials
# a polynomial is a dict {monomial: Fraction}; a monomial is a sorted tuple of variable indices.
def pconst(c):
    c = Fr(c)
    return {(): c} if c != 0 else {}

def pvar(i):
    return {(i,): Fr(1)}

def padd(a, b):
    r = dict(a)
    for k, v in b.items():
        s = r.get(k, 0) + v
        if s == 0:
            r.pop(k, None)
        else:
            r[k] = s
    return r

def pmul(a, b):
    if len(b) == 1 and () in b:
        c = b[()]
        return {k: v * c for k, v in a.items()}
    if len(a) == 1 and () in a:
        c = a[()]
        return {k: v * c for k, v in b.items()}
    r = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            k = tuple(sorted(k1 + k2))
            s = r.get(k, 0) + v1 * v2
            if s == 0:
                r.pop(k, None)
            else:
                r[k] = s
    return r

def pscale(a, c):
    c = Fr(c)
    return {k: v * c for k, v in a.items()} if c != 0 else {}

# ---------------------------------------------------------------- even-subgraph polynomial
def EG(nv, edges):
    """edges: list of (u, v, weight) with weight a polynomial dict; u != v.
    Frontier dynamic programming over the edges in the given order; state = set of
    vertices with odd degree so far (bit mask).  Exact."""
    last = {}
    for idx, (u, v, w) in enumerate(edges):
        last[u] = idx
        last[v] = idx
    states = {0: pconst(1)}
    for idx, (u, v, w) in enumerate(edges):
        new = {}
        flip = (1 << u) ^ (1 << v)
        for s, poly in states.items():
            # edge absent
            new[s] = padd(new.get(s, {}), poly)
            # edge present
            if w:
                t = s ^ flip
                new[t] = padd(new.get(t, {}), pmul(poly, w))
        # vertices that are finished must have even degree
        done = [x for x in (u, v) if last[x] == idx]
        if done:
            mask = 0
            for x in done:
                mask |= 1 << x
            new = {s: p for s, p in new.items() if not (s & mask) and p}
            # (bits of finished vertices are 0 in all kept states)
        else:
            new = {s: p for s, p in new.items() if p}
        states = new
    return states.get(0, {})

def EG_brute(nv, edges):
    """brute force over all edge subsets, constants only (for small sanity checks)."""
    tot = Fr(0)
    m = len(edges)
    for mask in range(1 << m):
        deg = [0] * nv
        w = Fr(1)
        for i in range(m):
            if mask >> i & 1:
                u, v, c = edges[i]
                deg[u] ^= 1
                deg[v] ^= 1
                w *= c
        if not any(deg):
            tot += w
    return tot

# ---------------------------------------------------------------- 1. triangle gadget
print("=== 1. triangle gadget (corners v1, v2, v3; legs c_in at v1, a at v2, c_out at v3) ===")
def triangle_signature(a1, a2, b):
    # internal edges v1v3 (a1), v2v3 (a2), v1v2 (b); legs as pendant edges to outside vertices
    sig = {}
    for legs in product((0, 1), repeat=3):
        tot = Fr(0)
        for B in product((0, 1), repeat=3):
            e13, e23, e12 = B
            d1 = e13 + e12 + legs[0]
            d2 = e23 + e12 + legs[1]
            d3 = e13 + e23 + legs[2]
            if d1 % 2 == 0 and d2 % 2 == 0 and d3 % 2 == 0:
                tot += (a1 if e13 else 1) * (a2 if e23 else 1) * (b if e12 else 1)
        sig[legs] = tot
    return sig

A1, A2, BETA = Fr(1, 2), Fr(1, 2), Fr(-1, 4)
sig = triangle_signature(A1, A2, BETA)
for k in sorted(sig):
    print("  f%s = %s" % ("".join(map(str, k)), sig[k]))
P_, Q_, R_ = sig[(0, 0, 0)], sig[(0, 1, 1)], sig[(1, 0, 1)]
assert sig[(1, 1, 0)] == 0 and all(sig[k] == 0 for k in sig if sum(k) % 2)
assert (P_, Q_, R_) == (Fr(15, 16), Fr(3, 8), Fr(3, 8))
# general identity: with b = -a1 a2 the value f(110) vanishes; f = (1-a1^2 a2^2, a2(1-a1^2), a1(1-a2^2))
random.seed(1)
for _ in range(20):
    a1 = Fr(random.randint(-9, 9), random.randint(1, 9)); a2 = Fr(random.randint(-9, 9), random.randint(1, 9))
    s = triangle_signature(a1, a2, -a1 * a2)
    assert s[(1, 1, 0)] == 0 and s[(0, 0, 0)] == 1 - a1 * a1 * a2 * a2
    assert s[(0, 1, 1)] == a2 * (1 - a1 * a1) and s[(1, 0, 1)] == a1 * (1 - a2 * a2)
print("  general: beta = -a1*a2 kills f110 (20 random rational pairs): OK")
GAMMA = P_ / R_            # carry weight
ZETA = (P_ / Q_) ** 2      # join weight
print("  p = %s, q = %s, r = %s, carry weight gamma = p/r = %s, join weight zeta = p^2/q^2 = %s"
      % (P_, Q_, R_, GAMMA, ZETA))

# ---------------------------------------------------------------- 2. chain graph Gamma_m
def build_gamma(m, arcw, a1=A1, a2=A2, b=BETA, gamma=GAMMA, zeta=ZETA, order="out_first"):
    """vertices: triangles T(t,i,k), t in {0:out,1:in}, i,k in 0..m-1, corners 1,2,3.
    arcw(i,j): polynomial weight of the arc edge i->j (or {} for absent).
    Returns (nv, edges, names)."""
    idx = {}
    def V(t, i, k, c):
        key = (t, i, k, c)
        if key not in idx:
            idx[key] = len(idx)
        return idx[key]
    edges = []
    ts = (0, 1)
    for t in ts:
        for i in range(m):
            for k in range(m):
                v1, v2, v3 = V(t, i, k, 1), V(t, i, k, 2), V(t, i, k, 3)
                edges.append((v1, v3, pconst(a1), ("tri13", t, i, k)))
                edges.append((v2, v3, pconst(a2), ("tri23", t, i, k)))
                edges.append((v1, v2, pconst(b), ("tri12", t, i, k)))
                if k > 0:
                    edges.append((V(t, i, k - 1, 3), v1, pconst(gamma), ("carry", t, i, k)))
    for i in range(m):
        edges.append((V(1, i, m - 1, 3), V(0, i, m - 1, 3), pconst(zeta), ("join", i)))
    for i in range(m):
        for j in range(m):
            w = arcw(i, j)
            if w:
                # arc i->j : leg a of OUT_i at position j  --  leg a of IN_j at position i
                edges.append((V(0, i, j, 2), V(1, j, i, 2), w, ("arc", i, j)))
    # order edges: all OUT chains, then arcs, then IN chains, then joins (small frontier)
    def keyf(e):
        tag = e[3]
        if tag[0] == "arc":
            return (1, tag[1], tag[2])
        if tag[0] == "join":
            return (3, tag[1], 0)
        t = tag[1]
        return (0 if t == 0 else 2, tag[2], tag[3], tag[0])
    edges.sort(key=keyf)
    return len(idx), edges, idx

def perm_I_plus_LY(m, lam, var):
    """sum over subsets S and permutations of S of prod lam_i y_{i,pi(i)} (y variables var(i,j))."""
    tot = {}
    for r in range(m + 1):
        for S in combinations(range(m), r):
            for img in permutations(S):
                term = pconst(1)
                for i, j in zip(S, img):
                    term = pmul(term, pscale(var(i, j), lam[i]))
                tot = padd(tot, term)
    return tot

def eg_of(nv, edges):
    return EG(nv, [(u, v, w) for (u, v, w, tag) in edges])

print("\n=== 2. chain graph Gamma_m:  EG(Gamma_m) = p^(2m^2) perm(I + Lambda Y) ===")
for m in (1, 2, 3):
    var = lambda i, j, m=m: pvar(i * m + j)
    nv, edges, _ = build_gamma(m, var)
    t = time.time()
    lhs = eg_of(nv, edges)
    rhs = pscale(perm_I_plus_LY(m, [1] * m, var), P_ ** (2 * m * m))
    ok = (lhs == rhs)
    print("  m=%d: %d vertices, %d edges, max degree %d, tuned constants: %s  (%.1fs, %d monomials)"
          % (m, nv, len(edges), max(sum(1 for e in edges if x in e[:2]) for x in range(nv)),
             "OK" if ok else "FAIL", time.time() - t, len(lhs)))
    assert ok
# untuned constants: gamma = zeta = 1 -> Lambda = diag(q^2 zeta/p^2 * rho^(2(m-1-i))), rho = r gamma/p
for m in (2, 3):
    var = lambda i, j, m=m: pvar(i * m + j)
    g, z = Fr(1), Fr(1)
    nv, edges, _ = build_gamma(m, var, gamma=g, zeta=z)
    lhs = eg_of(nv, edges)
    rho = R_ * g / P_
    lam = [Q_ * Q_ * z / P_ ** 2 * rho ** (2 * (m - 1 - i)) for i in range(m)]
    # arc i->j sits at position j of OUT_i and position i of IN_j; the formula below is
    # sum_S p^(2m(m-|S|)) prod_{i in S} [q^2 zeta p^(2m-2) rho^(m-1-pi(i)) rho^(m-1-pi^-1(i))] perm term
    rhs = pscale(perm_I_plus_LY(m, lam, var), P_ ** (2 * m * m))
    print("  m=%d, untuned gamma=zeta=1: EG = p^(2m^2) perm(I + Lambda Y), Lambda = %s: %s"
          % (m, [str(x) for x in lam], "OK" if lhs == rhs else "FAIL"))
    assert lhs == rhs

# general constants: every triangle t its own (a1_t, a2_t, b_t = -a1_t a2_t), every carry and join its own weight
print("  general lemma: arbitrary nonzero constants per triangle/carry/join -> EG = (prod U) perm(I + C o Y)")
def build_gamma_general(m, arcw, rnd):
    idx = {}
    def V(t, i, k, c):
        key = (t, i, k, c)
        if key not in idx:
            idx[key] = len(idx)
        return idx[key]
    edges, tri, car, jn = [], {}, {}, {}
    def rf():
        while True:
            x = Fr(rnd.randint(-9, 9), rnd.randint(2, 11))
            if x not in (0, 1, -1):
                return x
    for t in (0, 1):
        for i in range(m):
            for k in range(m):
                a1, a2 = rf(), rf()
                while a1 * a2 in (1, -1):
                    a2 = rf()
                b = -a1 * a2
                tri[(t, i, k)] = (1 - a1 * a1 * a2 * a2, a2 * (1 - a1 * a1), a1 * (1 - a2 * a2))
                v1, v2, v3 = V(t, i, k, 1), V(t, i, k, 2), V(t, i, k, 3)
                edges += [(v1, v3, pconst(a1), ("tri13", t, i, k)), (v2, v3, pconst(a2), ("tri23", t, i, k)),
                          (v1, v2, pconst(b), ("tri12", t, i, k))]
                if k > 0:
                    g = rf(); car[(t, i, k)] = g
                    edges.append((V(t, i, k - 1, 3), v1, pconst(g), ("carry", t, i, k)))
    for i in range(m):
        z = rf(); jn[i] = z
        edges.append((V(1, i, m - 1, 3), V(0, i, m - 1, 3), pconst(z), ("join", i)))
    for i in range(m):
        for j in range(m):
            edges.append((V(0, i, j, 2), V(1, j, i, 2), arcw(i, j), ("arc", i, j)))
    def keyf(e):
        tag = e[3]
        if tag[0] == "arc": return (1, tag[1], tag[2])
        if tag[0] == "join": return (3, tag[1], 0)
        return (0 if tag[1] == 0 else 2, tag[2], tag[3], tag[0])
    edges.sort(key=keyf)
    return len(idx), edges, tri, car, jn

def predicted(m, tri, car, jn, var):
    def U(t, i):
        r = Fr(1)
        for k in range(m): r *= tri[(t, i, k)][0]
        return r
    def Sel(t, i, k):
        r = tri[(t, i, k)][1]
        for j in range(k): r *= tri[(t, i, j)][0]
        for j in range(k + 1, m): r *= tri[(t, i, j)][2] * car[(t, i, j)]
        return r
    tot_pref = Fr(1)
    for i in range(m): tot_pref *= U(0, i) * U(1, i)
    tot = {}
    for r_ in range(m + 1):
        for S in combinations(range(m), r_):
            for img in permutations(S):
                term = pconst(1)
                for i, j in zip(S, img):
                    cij = Sel(0, i, j) * Sel(1, j, i) * jn[i] / (U(0, i) * U(1, i))
                    term = pmul(term, pscale(var(i, j), cij))
                tot = padd(tot, term)
    return pscale(tot, tot_pref)

rnd = random.Random(2026)
for m in (2, 3):
    for trial in range(3):
        var = lambda i, j, m=m: pvar(i * m + j)
        nv, edges, tri, car, jn = build_gamma_general(m, var, rnd)
        lhs = eg_of(nv, edges)
        assert lhs == predicted(m, tri, car, jn, var)
    print("    m=%d: 3 random choices of all constants: OK" % m)

# ---------------------------------------------------------------- 3. projection of the permanent
print("\n=== 3. PERM_m(X) as an exact projection of EG(Gamma_2m + corrector cycle) ===")
def perm_poly(m, var):
    tot = {}
    for s in permutations(range(m)):
        term = pconst(1)
        for i in range(m):
            term = pmul(term, var(i, s[i]))
        tot = padd(tot, term)
    return tot

def projection_graph(m):
    """Gamma_{2m} with arc weights from B - I, B = [[0, X], [D, 0]], D = identity; plus a
    4-cycle with weights (c,1,1,1) where 1 + c = p^(-2 (2m)^2).  Returns (nv, edges, lam)."""
    M = 2 * m
    def arcw(i, j):
        if i == j:
            return pconst(-1)
        if i < m and j >= m:
            return pvar(i * m + (j - m))          # x_{i, j-m}
        if i >= m and j < m:
            return pconst(1) if (i - m) == j else {}
        return {}
    nv, edges, _ = build_gamma(M, arcw)
    lam = P_ ** (2 * M * M)
    c = 1 / lam - 1
    a, b2, c2, d = nv, nv + 1, nv + 2, nv + 3
    edges = edges + [(a, b2, pconst(c), ("corr", 0)), (b2, c2, pconst(1), ("corr", 1)),
                     (c2, d, pconst(1), ("corr", 2)), (d, a, pconst(1), ("corr", 3))]
    return nv + 4, edges, c

for m in (1, 2, 3):
    var = lambda i, j, m=m: pvar(i * m + j)
    nv, edges, c = projection_graph(m)
    t = time.time()
    lhs = eg_of(nv, edges)
    rhs = perm_poly(m, var)
    ok = lhs == rhs
    print("  m=%d: graph Gamma_%d + cycle: %d vertices, %d edges; corrector constant 1+c = (16/15)^%d;"
          " EG == PERM_%d exactly: %s (%.1fs)" % (m, 2 * m, nv, len(edges), 2 * (2 * m) ** 2, m,
                                                  "OK" if ok else "FAIL", time.time() - t))
    assert ok
consts = sorted({str(e[2][()]) for e in projection_graph(2)[1] if len(e[2]) == 1 and () in e[2]}, key=lambda c: (len(c), c))
print("  constants used (m=2):", ", ".join(c if len(c) < 20 else c[:8] + "...(the corrector)" for c in consts))

# ---------------------------------------------------------------- 4. embedding into L x L x 2
print("\n=== 4. topological embedding into the two-layer box L x L x 2 ===")
def embed_two_layer(nv, edges):
    """nv graph vertices (max degree 3), edges (u,v,w,tag).  Vertex t sits at (4t+1,0,0);
    its ports start at (4t,0,0) [col 4t], (4t+1,1,0) [col 4t+1], (4t+2,0,0) [col 4t+2].
    Edge number e uses row Y_e = 3 + e in layer 0 (horizontal) and the port columns in
    layer 1 (vertical).  Returns list of paths (list of grid points) and box size L."""
    used_ports = [0] * nv
    paths = []
    for e, (u, v, w, tag) in enumerate(edges):
        Y = 3 + e
        pts = []
        ends = []
        for x in (u, v):
            p = used_ports[x]; used_ports[x] += 1
            assert p < 3, "degree > 3"
            col = 4 * x + p
            y0 = 1 if p == 1 else 0
            ends.append((x, col, y0))
        (u_, cu, yu), (v_, cv, yv) = ends
        pts.append((4 * u + 1, 0, 0))
        pts.append((cu, yu, 0))
        for y in range(yu, Y + 1):
            pts.append((cu, y, 1))
        step = 1 if cv > cu else -1
        for xx in range(cu, cv + step, step):
            pts.append((xx, Y, 0))
        for y in range(Y, yv - 1, -1):
            pts.append((cv, y, 1))
        pts.append((cv, yv, 0))
        pts.append((4 * v + 1, 0, 0))
        paths.append(pts)
    L = max(4 * nv, 3 + len(edges))
    return paths, L

def check_embedding(nv, edges, paths, L):
    node = {(4 * t + 1, 0, 0): t for t in range(nv)}
    owner = {}
    box_edges = []
    for e, pts in enumerate(paths):
        u, v = edges[e][0], edges[e][1]
        assert node[pts[0]] == u and node[pts[-1]] == v
        for a, b in zip(pts, pts[1:]):
            d = sum(abs(a[i] - b[i]) for i in range(3))
            assert d == 1, "not a unit step"
            for c in a + b:
                pass
        for p in pts:
            assert 0 <= p[0] < L and 0 <= p[1] < L and p[2] in (0, 1)
        for p in pts[1:-1]:
            assert p not in node, "path runs through a branch vertex"
            assert p not in owner, "paths not vertex-disjoint"
            owner[p] = e
        assert len(set(pts)) == len(pts)
        w = edges[e][2]
        for k, (a, b) in enumerate(zip(pts, pts[1:])):
            box_edges.append((a, b, w if k == 0 else pconst(1)))
    return box_edges

def series_reduce(box_edges, branch):
    """contract all degree-2 non-branch vertices; returns multiset of (frozenset{u,v}, weight)."""
    adj = {}
    for a, b, w in box_edges:
        adj.setdefault(a, []).append((b, w))
        adj.setdefault(b, []).append((a, w))
    res = []
    seen = set()
    for s in branch:
        for (nb, w) in adj[s]:
            prev, cur, wt = s, nb, w
            key0 = (s, nb)
            if key0 in seen:
                continue
            while cur not in branch:
                assert len(adj[cur]) == 2
                (n1, w1), (n2, w2) = adj[cur]
                nxt, wn = (n2, w2) if n1 == prev else (n1, w1)
                wt = pmul(wt, wn)
                prev, cur = cur, nxt
            seen.add((cur, prev))
            res.append((frozenset((s, cur)), tuple(sorted(wt.items()))))
    return sorted(res, key=str)

for m in (1, 2):
    var = lambda i, j, m=m: pvar(i * m + j)
    nv, edges, _ = build_gamma(m, var)
    paths, L = embed_two_layer(nv, edges)
    box_edges = check_embedding(nv, edges, paths, L)
    branch = {(4 * t + 1, 0, 0) for t in range(nv)}
    red = series_reduce(box_edges, branch)
    tgt = sorted([(frozenset(((4 * u + 1, 0, 0), (4 * v + 1, 0, 0))), tuple(sorted(w.items())))
                  for (u, v, w, tag) in edges], key=str)
    ok = red == tgt
    used = {p for pts in paths for p in pts}
    print("  Gamma_%d: L = %d, box L x L x 2 has %d sites; %d sites and %d bonds used; disjoint paths, "
          "series reduction returns Gamma_%d: %s" % (m, L, 2 * L * L, len(used), len(box_edges), m,
                                                     "OK" if ok else "FAIL"))
    assert ok
    if m in (1, 2):
        # EG of the box subgraph itself (all its bonds; all other box bonds are 0)
        ids = {p: k for k, p in enumerate(sorted(used))}
        # order bonds path by path, as in the order of Gamma's edges (small frontier)
        be = [(ids[a], ids[b], w) for (a, b, w) in box_edges]
        val = EG(len(ids), be)
        ref = eg_of(nv, edges)
        print("    EG(box subgraph, %d sites) == EG(Gamma_%d) as polynomials: %s" % (len(ids), m, "OK" if val == ref else "FAIL"))
        assert val == ref

# full chain: PERM_m from the box, m = 1, 2
for m in (1, 2):
    nv, edges, c = projection_graph(m)
    paths, L = embed_two_layer(nv, edges)
    box_edges = check_embedding(nv, edges, paths, L)
    used = {p for pts in paths for p in pts}
    ids = {p: k for k, p in enumerate(sorted(used))}
    val = EG(len(ids), [(ids[a], ids[b], w) for (a, b, w) in box_edges])
    tgt = perm_poly(m, lambda i, j, m=m: pvar(i * m + j))
    print("  PERM_%d from the box L x L x 2, L = %d (%d sites used, all other bonds 0): EG(box, projected) == PERM_%d: %s"
          % (m, L, len(ids), m, "OK" if val == tgt else "FAIL"))
    assert val == tgt
# the corrector cycle is drawn as one graph 4-cycle; it becomes a cycle of the grid automatically.

# physical version: every bond that is not a variable lies strictly inside (-1, 1); the variables enter
# affinely, v = (x_ij - [i=j]) * const, so x = identity matrix is sent to a physical point.
print("\n=== 4b. physical version on the box: all constant bonds in (-1,1), arcs affine in x ===")
def physical_box(m, w=Fr(1, 2)):
    var = lambda i, j: pvar(i * m + j)
    nv, edges, _ = build_gamma(m, var)              # only the structure and the order are used
    paths, L = embed_two_layer(nv, edges)
    lens = [len(p) - 1 for p in paths]
    tri_len = max(l for e, l in zip(edges, lens) if e[3][0].startswith("tri"))
    delta = w ** tri_len                             # effective triangle constants (delta, delta, -delta^2)
    p, q, r = 1 - delta ** 4, delta * (1 - delta ** 2), delta * (1 - delta ** 2)
    eff = {}                                         # effective weight of carries and joins: w^len
    for e, l in zip(edges, lens):
        if e[3][0] in ("carry", "join"):
            eff[e[3]] = w ** l
    def U(t, i): return p ** m
    def Sel(t, i, k):
        g = Fr(1)
        for j in range(k + 1, m): g *= r * eff[("carry", t, i, j)]
        return p ** k * q * g
    first = []
    for e, l in zip(edges, lens):
        tag = e[3]
        if tag[0] in ("tri13", "tri23"):
            first.append(pconst(delta / w ** (l - 1)))
        elif tag[0] == "tri12":
            first.append(pconst(-delta * delta / w ** (l - 1)))
        elif tag[0] in ("carry", "join"):
            first.append(pconst(w))
        else:
            i, j = tag[1], tag[2]
            cij = Sel(0, i, j) * Sel(1, j, i) * eff[("join", i)] / (U(0, i) * U(1, i))
            aff = padd(pvar(i * m + j), pconst(-1 if i == j else 0))
            first.append(pscale(aff, 1 / (cij * w ** (l - 1))))
    # box bonds: first bond of each path carries 'first', the others carry w
    node = {(4 * t + 1, 0, 0): t for t in range(nv)}
    bonds, consts = [], []
    for e, pts in enumerate(paths):
        for k, (a, b) in enumerate(zip(pts, pts[1:])):
            wt = first[e] if k == 0 else pconst(w)
            bonds.append((a, b, wt))
            if all(len(mon) == 0 for mon in wt):
                consts.append(wt.get((), Fr(0)))
            else:   # affine bond: value at x = I
                consts.append(wt.get((), Fr(0)) + sum(c for mon, c in wt.items() if len(mon) == 1 and mon[0] in [i * m + i for i in range(m)]))
    used = {pp for pts in paths for pp in pts}
    ids = {pp: k for k, pp in enumerate(sorted(used))}
    val = EG(len(ids), [(ids[a], ids[b], wt) for (a, b, wt) in bonds])
    pref = Fr(1)
    for i in range(m): pref *= U(0, i) * U(1, i)
    tgt = pscale(perm_poly(m, var), pref)
    return val == tgt, max(abs(c) for c in consts), L, len(ids)
for m in (1, 2):
    ok, mx, L, ns = physical_box(m)
    print("  m=%d, L=%d (%d sites): EG(box; v(x)) = const * PERM_%d(x): %s;  max |v| at x = I: %.3g (< 1: %s)"
          % (m, L, ns, m, "OK" if ok else "FAIL", float(mx), mx < 1))
    assert ok and mx < 1

# ---------------------------------------------------------------- 5. high-temperature expansion sanity check
print("\n=== 5. sanity: Z = 2^N prod cosh(K) EG(tanh K) on the 2x2x2 box, random rational tanh K ===")
pts = list(product((0, 1), repeat=3)); pid = {p: k for k, p in enumerate(pts)}
bonds = [(pid[a], pid[b]) for a in pts for b in pts if pid[a] < pid[b] and sum(abs(a[i] - b[i]) for i in range(3)) == 1]
random.seed(7)
v = [Fr(random.randint(-9, 9), 10) for _ in bonds]
# spin sum of prod (1 + v s s') equals 2^N EG
spin = Fr(0)
for s in product((1, -1), repeat=8):
    w = Fr(1)
    for (a, b), x in zip(bonds, v):
        w *= 1 + x * s[a] * s[b]
    spin += w
eg = EG_brute(8, [(a, b, x) for (a, b), x in zip(bonds, v)])
print("  sum_s prod(1 + v s s') = %s = 2^8 * EG: %s" % (spin, "OK" if spin == 256 * eg else "FAIL"))
assert spin == 256 * eg

# ---------------------------------------------------------------- 6. sizes
print("\n=== 6. box sizes ===")
print("  Gamma_m has 6m^2 vertices and 9m^2 - m edges; the layout needs L = 24 m^2 (two layers).")
print("  projection version (Gamma_2m + cycle) needs L = 4*(6(2m)^2 + 4) = 96 m^2 + 16.")
for m in (1, 2, 3, 10, 100):
    print("    m = %4d:  affine version L = %8d,  projection version L = %8d,  spins 2L^2 = %d"
          % (m, 24 * m * m, 96 * m * m + 16, 2 * (24 * m * m) ** 2))
nv, edges, _ = build_gamma(3, lambda i, j: pvar(i * 3 + j))
paths, L = embed_two_layer(nv, edges)
assert L == 24 * 9 and nv == 6 * 9 and len(edges) == 9 * 9 - 3
nv, edges, c = projection_graph(1)
paths, L = embed_two_layer(nv, edges)
assert L == 96 + 16
print("  (layout sizes for m = 3 and for the projection graph with m = 1 confirmed by construction)")
print("\nall checks passed in %.1f s" % (time.time() - T0))
