A CLOSED FENCE FOR THE MAGNETIZATION OF THE ISING MAGNET IN SPACE
Viet Dang, Dresden, 28 December 2026

fence_paper_2026-12-28_1515.pdf   the paper, 12 pages
fence_paper_2026-12-28_1515.tex   its LaTeX source; it needs figures/fig_fence.pdf
figures/       the figure
lean/          the proof for Lean 4 (Exits.lean and WarmTest.lean) with its own README.txt
programs/      check.py   repeats the tests and the numbers of the paper: python3 check.py (needs numpy, less than a minute)
               check_out.txt   its output
               bar.c      correlations in a free block a x b x c, with a transfer matrix
               tile.c     the upper fence from cubes with fields on their surface
               cube.c     all correlations in a free cube
               per.c      decay rate of a periodic bar
               lower.py, hot.py, hot2.py, psi.py   parts of check.py: the lower fence, the decay rates, the exits of small sets
                          (lower.py and hot2.py can also be started alone; to choose new weights lower.py needs scipy)
               data/      the results of the C programs
earlier/       the paper of the same author that this one uses

WHAT IS PROVED
1. For every coupling K above the critical one, K_c, the spontaneous magnetization M of the magnet on the cubic lattice satisfies
   sech^2(6K) <= 1 - M^2 <= exp(-2a (K - K_c)),   a = (1 - t g) / (t (1 - t)),   t = tanh K_c,   g = correlation of two neighbours at K_c.
   Without any measured number 2a >= 10.52. No rate above 12 is possible. The same formula holds in every dimension from two on.
   It also bounds the correlation of two spins from below, at every distance.
2. Two more limits from exact calculations in small blocks. They close in on M when the blocks grow, at every temperature.
3. Above the critical temperature the rate at which the correlations die out lies between two closed formulas, and between two
   numbers from small matrices that lie closer together.
Lean has checked the central new step of 1: every finite set of atoms has at least a "exits" from the critical temperature on.

WHAT IS CALCULATED
The tables: M between 0.746 and 0.908 at K = 0.30, between 0.984 and 0.995 at K = 0.50. Double precision with an estimate of the
rounding error, not interval arithmetic.

WHAT WAS KNOWN BEFORE
The differential inequality behind 1 and the bound 1 - M^2 <= (K_c/K)^2 are by Duminil-Copin and Tassion (2016). The infrared bound is
by Froehlich, Simon and Spencer (1976). Upper limits from mean fields are classical. The inequality for covers behind 3 is known. The
paper says exactly what is new.

WHAT IS NOT PROVED
There is still no formula for M or for the correlations. The lower limit is far from the measured curve close to the critical
temperature. Some rows of the first table use a bound for K_c from a preprint that nobody has refereed yet; the paper says which, and
gives a formula without it. No human expert has checked the paper yet.

Made with Claude, an AI model by Anthropic.
