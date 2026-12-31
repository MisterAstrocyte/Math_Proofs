THE FREE ENERGY OF THE ISING MAGNET IN SPACE: PROVED WINDOWS AT EVERY TEMPERATURE, AND ZEROS THAT REACH THE CRITICAL POINT
Viet Dang, Dresden, 28 December 2026

energy_paper_2026-12-28_1527.pdf   the paper, 11 pages
energy_paper_2026-12-28_1527.tex   its LaTeX source; it needs figures/fig_windows.pdf
figures/       the figure
lean/          the proof for Lean 4 (FreeEnergy.lean and Covering.lean) with its own README.txt
programs/      table.txt      the full table: limits for the free energy at 46 values of K
               check.py       repeats the checks and the numbers of the paper: python3 check.py (needs numpy and gcc, about one
                              minute); it reads grid.txt and writes table.txt
               check_out.txt  its output
               grid.txt       all calculated limits, with the changed couplings of the lower limits
               make_table.py  makes the lines of grid.txt (about 30 minutes for all; needs scipy)
               tubes.py       which tubes are used
               tube.c, tube2.c   the largest eigenvalue of a tube with limits that hold in spite of rounding
earlier/       the paper of the same author that this one uses (the solvable neighbour)

WHAT IS PROVED
1. The free energy per atom f(K) of the magnet on the cubic lattice is ln 2 + 3 ln cosh K + ln(1 + q tanh^2 K), where q is the
   sum of three correlations at the edge of a half-filled lattice. Every finite piece gives a lower and an upper limit for f. For
   cubic pieces of size n they differ by at most 6K/n, at every temperature, the critical one included.
2. A table of limits for f, calculated with proof. At the critical point 0.7775361 <= f <= 0.7807892. For every K the limits
   differ by less than 0.004.
3. For every r > 0 there are finite pieces of the lattice whose partition function has a complex zero closer than r to the critical
   point. The pieces are slabs, alone or joined in pairs by two chains. This uses a theorem of Bodineau on slabs.

WHAT WAS KNOWN BEFORE
The free energy as a quantity of one atom given the past (Meirovitch 1977, Schlijper and Smit 1989, Gamarnik and Katz 2009). That
no zeros means decay of correlations (Gamarnik, Regts). The paper says exactly what is new.

WHAT IS NOT PROVED
There is no closed formula for f. The theorem on the zeros is not about full cubes, and it does not say that f is singular at the
critical point. The values from the series in the table are not proved. No human expert has checked the paper yet.

Made with Claude, an AI model by Anthropic.
