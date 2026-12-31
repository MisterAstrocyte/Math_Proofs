"""Stages 1 to 3: verify every certificate for <ssss>.
usage: python3 sigma.py 21|36|55 [first] [last]
Builds the tables of the low layers first (minutes to an hour) and keeps them in cells_*.pkl beside this file."""
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cert import *
SET = {21: (11, 40, 12, 220), 36: (15, 50, 13, 220), 55: (19, 60, 14, 220)}       # equations: derivative order, E*, Taylor order, bits
def main(N, first=0, last=None):
    L, ES, K, bits = SET[N]; t0 = time.time()
    if not os.path.exists(W + f'cells_{L}_{ES}.pkl'): build(L, ES, K, bits)
    C = Checker(L, ES, bits); C.cmax = 60000; Z = json.load(open(W + f'../certificates/sigma_{N}.json'))['certificates'][first:last]; bad = []
    for i, z in enumerate(Z):
        lo, hi, e0, e1 = z['box']; ctx.prec = 600; al = [arb(int(m)) * arb(2) ** e for m, e in z['alpha']]; ctx.prec = bits; assert all(x.rad() == 0 for x in al)
        ok = C.check(al, fmpq(lo + hi, 2 * 10 ** 6), fmpq(hi - lo, 2 * 10 ** 6), (fmpq(e0, 10 ** 6), fmpq(e1, 10 ** 6)))
        if not ok: bad.append((z['box'], str(C.fail)))
        print(i + 1, 'of', len(Z), z['box'], 'proved' if ok else 'NOT PROVED', '%.0f s' % (time.time() - t0), flush=True)
    print(N, 'equations:', len(Z), 'certificates,', len(bad), 'not proved', bad[:3])
if __name__ == '__main__': main(*[int(x) for x in sys.argv[1:]])
