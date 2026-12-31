THE WALL IN AN ISING MAGNET WITH STRONG VERTICAL BONDS BECOMES AS WIDE AS ONE LIKES
Viet Dang, Dresden, 28 December 2026

wall_paper_2026-12-28_2014.pdf   the paper, 12 pages
wall_paper_2026-12-28_2014.tex   its LaTeX source; it needs figures/fig_tension.pdf
figures/       the figure
lean/          the proof for Lean 4 (Rough.lean) with its own README.txt
programs/      check.py       tests the inequalities on small magnets and computes the numbers of the tables and of the figure:
                              python3 check.py (needs numpy, about ten seconds)
               check_out.txt  what it printed
               limits.txt     the numbers of the figure
               counterexample.py      exact counterexamples for bonds of different strengths, and tests for the cubic lattice (ten seconds)
               counterexample_out.txt what it printed
               search.py, search_out.txt   the search that found them
earlier/       the companion paper of the same day, "A closed fence for the magnetization of the Ising magnet in space",
               whose Theorem 1 this paper uses for the surface tension

WHAT IS PROVED
1. A wall between up and down in a box with |B| columns and 2H layers is a height model (the solid-on-solid model) up to an
   error of at most |B| H^2 exp(-4 Kz) in every probability. Kz is the strength of the vertical bonds. Lean has checked this.
2. Fix weak bonds inside the layers, K <= (ln 2)/8. In the infinite magnet the mean spin of the z-th layer above the wall is at
   most C z / sqrt(Kz), while the magnet far from the wall becomes completely ordered. So the wall becomes as wide as one likes
   when Kz grows. The proof uses theorems of Lammers and Ott, and of Lammers, about the solid-on-solid model.
3. Lower and upper limits for the surface tension of the usual cubic magnet at every temperature below the critical one.
4. Two smaller results: a sequence of magnets whose columns have a Gaussian free field as their limit, and an exact splitting
   of a column with bubbles.

WHAT IS A CONJECTURE
In the cubic lattice, with equal bonds inside the layers, stronger vertical bonds never lower the mean spins above the wall.
It passed all exact tests on small magnets. If it is true, a rough phase of the magnet in space exists.
CORRECTION: the first version of this paper (15:17) stated this for bonds of any strengths. That is false: counterexample.py
shows a magnet with 16 spins where a mean spin falls.

WHAT WAS KNOWN BEFORE
The wall is flat for K > 0.4407 (van Beijeren 1975). The height model is the limit of infinitely strong vertical bonds. The
paper says exactly what is new.

WHAT IS NOT PROVED
That the wall is rough for some fixed finite bonds. No human expert has checked the paper yet.

Made with Claude, an AI model by Anthropic.
