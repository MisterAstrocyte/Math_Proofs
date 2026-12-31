LIMITS FOR THE UNIVERSAL AMPLITUDE RATIOS OF THE ISING MAGNET: THE SOLVABLE MAGNETS STAND AT THE ENDS
Viet Dang, Dresden, 27 December 2026

windows_paper_2026-12-27_2125.pdf   the paper, 15 pages
windows_paper_2026-12-27_2125.tex   its LaTeX source; it needs figures/fig_windows.pdf
figures/       the figure
lean/          the proof for Lean 4 (Windows.lean, Walls.lean, Covering.lean) with its own README.txt
programs/      check.py   repeats the numbers of the paper: python3 check.py (needs numpy, less than one minute)
               film.c     simulation of films, 512 copies at once; its results: e_*.txt
               hist.c     simulation of cubes at the critical point; its results: h*.txt
               dos4.c     exact number of states of the cube with 64 atoms for every energy; its results: dos4.txt
earlier/       the two papers that this one uses (references "The law of the walls ..." and "The finite-size correction ...")

WHAT IS PROVED
1. A film closed to a ring, once with normal and once with reversed closing bonds: the ratio of its two critical amplitudes
   lies between 3/4 and 4/3 in three dimensions. Free bosons reach the lower end, all flat magnets the upper one.
2. If the zeros of the partition function near the critical point lie on the cold side, the specific heat is at least as
   strong on the cold side as on the hot side. In the plane both are equal.
3. Two inequalities between the amplitudes on the cold side. The mean-field magnet reaches both.
4. The coupling of four spins is at most a number that depends only on the correlation of two spins. The magnet on a line
   reaches it.
5. In a long cold magnet all ratios of the cumulants are known exactly; they contain the Catalan numbers.

WHAT WAS KNOWN BEFORE
The lower limit in 1 (Shuyang Xu, 24 December 2026). In 2 the formula for zeros on one line (Itzykson, Pearson, Zuber
1983). The inequalities behind 3 (Rushbrooke 1963, Griffiths 1965) and 4 (Lebowitz 1974, Ginibre 1970, Aizenman 1982).

WHAT IS NOT PROVED
No value of an amplitude ratio in three dimensions, and no formula for one. The candidate that was tested, 7 zeta(3)/(8 pi)
for the price of a wall in a critical film, is close but wrong. That the zeros lie on the cold side in three dimensions is
supported by exact and simulated zeros, but not proved. No human expert has checked the paper yet.

Made with Claude, an AI model by Anthropic.
