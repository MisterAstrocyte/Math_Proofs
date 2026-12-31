"""Stages 4 and 5: verify every certificate for the five crossing equations of sigma and epsilon.
usage: python3 mixed.py 105|180 [first] [last]
A box is Ds = x0 + hx u, De = y0 + slope hx u + hy w with u,w in [-1,1]; its corners are given in units of 1e-6, the second pair along the slope: De = y + slope (Ds - 0.518).
Before use, every table is compared with direct sums at random places (contain)."""
import sys, json, time, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from contain import *
SET = {105: dict(L=11, ES=24, K=16, KD=6, prec=260), 180: dict(L=15, ES=28, K=20, KD=6, prec=300)}
X0 = 518000; SLAB = fmpq(1, 80)
def geo(q, m):
    xc = fmpq(q[0] + q[1], 2); yc = fmpq(q[2] + q[3], 2) + m * (xc - X0); u = fmpq(1, 10 ** 6)
    return xc * u, yc * u, fmpq(q[1] - q[0], 2) * u, fmpq(q[3] - q[2], 2) * u
def main(N, first=0, last=None, places=40):
    S = SET[N]; t0 = time.time(); Z = json.load(open(W + f'../certificates/mixed_{N}.json'))['certificates']; dl = lambda z: float(geo(z['box'], z['slope'])[0] - geo(z['box'], z['slope'])[1])
    Z = sorted(Z, key=lambda z: (z['gap'] is not None, dl(z)))[first:last]; T = None; old = 0; bad = []; out = 0
    for i, z in enumerate(Z):
        x0, y0, hx, hy = geo(z['box'], z['slope']); sl = fmpq(z['slope']); hd = abs(1 - sl) * hx + hy; gap = None if z['gap'] is None else fmpq(11, 2)
        if T is None or gap != old or abs(x0 - y0 - T.dc) + hd > T.dh:
            T = Tables(S['L'], S['ES'], S['K'], x0 - y0 - hd + SLAB + fmpq(1, 10 ** 6), SLAB + fmpq(1, 10 ** 5), S['KD'], S['prec'], gap2=gap); old = gap; C = MCheck(T, S['prec']); out += contain(T, places, i + 1)
        ctx.prec = 700; al = [[arb(int(m)) * arb(2) ** e for m, e in v] for v in z['alpha']]; ctx.prec = S['prec']; assert all(x.rad() == 0 for v in al for x in v)
        for C.ES2 in (30, 48):                      # layers of sigma itself that are added up one by one
            ok = C.check(al, x0, y0, hx, hy, stop=True, sl=sl)
            if ok: break
        if not ok: bad.append((z['box'], z['slope'], str(C.fail)))
        print(i + 1, 'of', len(Z), z['box'], 'slope', z['slope'], 'proved' if ok else 'NOT PROVED', '%.0f s' % (time.time() - t0), flush=True)
    print(N, 'equations:', len(Z), 'certificates,', len(bad), 'not proved,', out, 'table numbers outside their balls', bad[:3])
if __name__ == '__main__': main(*[int(x) for x in sys.argv[1:]])
