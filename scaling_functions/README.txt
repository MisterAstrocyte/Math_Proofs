THE SCALING FUNCTIONS OF THE ISING MAGNET: ONE FAMILY AT EVERY TEMPERATURE EXCEPT THE CRITICAL ONE, AND A WINDOW AT THE
CRITICAL ONE
Viet Dang, Dresden, 27 December 2026

scaling_paper_2026-12-27_2251.pdf   the paper, 12 pages
scaling_paper_2026-12-27_2251.tex   its LaTeX source; it needs figures/fig_scaling.pdf
figures/       the figure
lean/          the proof for Lean 4 (Scaling.lean, CircleTheorem.lean, Windows.lean, Walls.lean, Covering.lean) with its
               own README.txt
programs/      check.py   repeats the numbers of the paper: python3 check.py (needs numpy, less than one minute)
               tube.c     exact levels of endless tubes in a field; its results: tubes.txt
               cube.c     simulation of cubes; its results: c_*.txt and d_*.txt at the critical point, t_12.txt at 19
                          temperatures
earlier/       the three papers that this one uses (references "The law of the walls ...", "The finite-size correction ..."
               and "Limits for the universal amplitude ratios ...")

WHAT IS PROVED
1. How a large magnet answers to a field is described by one function f(t). For three and more dimensions and for every
   temperature except the critical one this function is derived, for all periodic boxes that are at least as long as they
   are wide: the bell curve exp(t^2/2) on the hot side, and on the cold side
   cosh sqrt(mu^2 + mu coth(mu) t^2) / cosh(mu), where mu is half the length times the distance of the two highest levels.
   A cube has mu = 0 and f = cosh t.
2. The two highest levels in a field, with an error bound. They give the magnetization and the correlation length of an
   endless tube in a field, and the zeros of the partition function near the origin.
3. For every finite ferromagnet at every temperature the second and the fourth moment of the magnetization enclose the
   whole function from both sides. Lean has checked this completely. With the sixth moment the window becomes narrower;
   this step is proved on paper only. At the critical point the moments are measured numbers.

WHAT WAS KNOWN BEFORE
The functions in 1 were predicted by Privman and Fisher (1983) and proved at low temperatures by Borgs, Kotecky and Imbrie
(1990, 1992). For long rings in three dimensions Q. Ma proved them at every temperature below the critical one (preprint of
20 December 2026). The upper limit exp(t^2/2) in 3 is by Newman (1975). The paper says exactly what is new.

WHAT IS NOT PROVED
A formula for the function at the critical temperature. The window there uses measured numbers. That the critical magnet does
not belong to the family in 1 is a result of measurements. No human expert has checked the paper yet.

Made with Claude, an AI model by Anthropic.
