THE PATHS OF THE ISING MAGNET UNDER ZOOMING OUT: A PLANE WITH A FENCE, TWO EXACT PATHS AND A MEASURED ONE
Viet Dang, Dresden, 28 December 2026

paths_paper_2026-12-28_1531.pdf   the paper, 11 pages
paths_paper_2026-12-28_1531.tex   its LaTeX source; it needs figures/fig_paths.pdf
figures/       the figure
lean/          the proof for Lean 4 (Flow.lean and the five files it needs) with its own README.txt
programs/      check.py   repeats the numbers of the paper: python3 check.py (needs numpy, about one minute); writes check.json
               flow.c     simulation of cubes at one temperature
               cubes_08.txt ... cubes_32.txt   its results: one line for each block of sweeps, for the sides 8 to 32 at 21
                          temperatures each
               check.json the numbers of the paper as check.py wrote them
earlier/       the two papers of the same author that this one uses

WHAT IS PROVED
1. The shape of the distribution of the total magnetization of a box is described by two numbers a and c, from its fourth
   and sixth moment. Every finite ferromagnet at every temperature stays inside a fence in the plane of a and c:
   a^2 < c, a <= 1/3, c >= (6 a^2 + 9 a - 1)/20, and for large magnets c <= a^(3/2)/sqrt(2). Lean has checked the exact
   form for finite magnets. Behind it is a new formula for the sum of the cubes over the zeros of the partition function.
2. Long cold boxes in three and more dimensions move along an exact path when they grow, from the two peaks of a cold cube
   to the bell curve. A box that is b times longer has b times the parameter mu of the path. It is the path of a magnet on
   a line.
3. Every path reaches the bell curve along a parabola c = (3 - 0.3 r6) a^2, with r6 from the equation of state, and
   r6 < 20/3 at every temperature above the critical one. At the cold end there are two directions, with the slopes 3/5
   and 9/14.

WHAT IS MEASURED
The path of the cube in three dimensions, with simulations of 8^3 to 32^3 atoms: one curve for all sizes, between the two
exact paths. Its critical point, its direction there and the factor for one doubling of the side.

WHAT WAS KNOWN BEFORE
To follow the distribution of a block goes back to Binder and Bruce (1981). The cumulants as sums of powers over the zeros
are Newman's formula (1975). The limit of the complete graph is by Ellis and Newman (1978). That block rules can have no
energy function in three dimensions at low temperature was proved by van Enter, Fernandez and Sokal (1993). The paper says
exactly what is new.

WHAT IS NOT PROVED
The path of the cube at the critical temperature: it is measured, not derived. The hot end of the measured path is not
tested sharply. No human expert has checked the paper yet.

Made with Claude, an AI model by Anthropic.
