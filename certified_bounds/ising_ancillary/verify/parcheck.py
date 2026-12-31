"""Strict check with the condition for epsilon and sigma on the whole box, then on its quarters; the functional may depend linearly on the place (Par)."""
import mixcertp
from mixcertp import MCheck, Par, recentre, fmpq, arb
class VCheck(MCheck):
    def eps(s, al, x0, y0, hx, hy, sl=fmpq(0), depth=0):
        try:
            if MCheck.eps(s, al, x0, y0, hx, hy, sl): return True
        except IndexError: pass                     # this part lies in no single cell of epsilon: cut it
        if depth == 2: return False
        return all(s.eps(recentre(al, a / 2, b / 2, 0.5, 0.5), x0 + a * hx / 2, y0 + sl * a * hx / 2 + b * hy / 2, hx / 2, hy / 2, sl, depth + 1) for a in (-1, 1) for b in (-1, 1))
