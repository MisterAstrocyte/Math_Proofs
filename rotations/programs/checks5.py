# Test of the two quoted inequalities (Q2) Newman and (Q3) Griffiths, Kelly, Sherman on small random ferromagnets. Ordinary numbers.
import os
os.environ["OMP_NUM_THREADS"] = "1"; os.environ["OPENBLAS_NUM_THREADS"] = "1"
import itertools, json
import numpy as np
here = os.path.dirname(os.path.abspath(__file__))
rng = np.random.default_rng(2); n = 8
S = np.array(list(itertools.product((1, -1), repeat=n)), float)          # all 256 configurations
low = [1e9] * 4
for tr in range(1500):
    J = np.triu(rng.exponential(1, (n, n)) * (rng.random((n, n)) < rng.uniform(.2, 1)), 1) * rng.choice([.05, .2, .5, 1.5])
    e = np.einsum('ai,ij,aj->a', S, J, S); p = np.exp(e - e.max()); p /= p.sum()
    c = lambda A: float((p * np.prod(S[:, list(A)], axis=1)).sum()) if A else 1.0
    for k, (u, l) in ((4, (0, 1)), (6, (2, 3))):
        A = list(rng.choice(n, k, replace=False)); s = c(A)
        t = [c([A[0], A[j]]) * c([A[i] for i in range(1, k) if i != j]) for j in range(1, k)]
        low[u] = min(low[u], sum(t) - s); low[l] = min(low[l], s - max(t))
out = {'Newman first step minus S4 (min)': low[0], 'S4 minus best product (min)': low[1],
       'Newman first step minus S6 (min)': low[2], 'S6 minus best product (min)': low[3], 'systems': 1500, 'spins': n}
print(json.dumps(out, indent=1)); json.dump(out, open(os.path.join(here, 'checks5.json'), 'w'), indent=1)
