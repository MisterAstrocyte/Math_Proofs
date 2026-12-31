WHERE THE LEE-YANG ZEROS OF THE ISING MAGNET IN SPACE LIE: EXACT SUMS, PROVED WINDOWS, AND EVERY ZERO AT LOW TEMPERATURE
Viet Dang, Dresden, 28 December 2026

zeros_paper_2026-12-28_1510.pdf   the paper, 12 pages
zeros_paper_2026-12-28_1510.tex   its LaTeX source; it needs figures/fig_zeros.pdf
figures/       the figure
lean/          the proof for Lean 4 (Weights.lean and CircleTheorem.lean) with its own README.txt
programs/      check.py       repeats the numbers of the paper: python3 check.py (needs numpy, about one minute)
               moments.py     the windows and the limits for the gap from the polynomials c_n
               lowT.py        the constants of the theorem for low temperatures
               check_out.txt  the output of check.py
               figure.py      draws the figure (needs numpy and matplotlib)
               box.c          counts sets of atoms in boxes with free ends
               minimal.cpp    counts the smallest connected sets that touch all sides of a box
               contours.cpp   counts the walls with up to 24 plaquettes
               cube4.c        weights of the periodic cube with 4 x 4 x 4 atoms by the number of spins down
               data/          the results of these programs; c_n.json has the polynomials c_1 to c_13 (power of x: coefficient)

WHAT IS PROVED  (K = coupling divided by the temperature, x = exp(-4K), N atoms, shortest side L)
1. Every temperature. For n < L the mean of cos(n theta) over all zeros of a periodic box is a polynomial in x with whole
   coefficients, the same for all these boxes and for the infinite magnet. From the first 13 polynomials follow limits, from
   below and above, for the share of the zeros in every arc. Two boxes differ in this share by at most 2 rho / L, where rho is
   an explicit smoothed density. In a field the free energies of two boxes differ by at most (2/L) z^L/(1-z), z = exp(-2h).
2. Above the critical temperature. Limits for the gap without zeros. Infinitely many of the polynomials are positive and
   infinitely many are negative, so their largest zeros do not stay below any number smaller than the critical coupling.
3. Low temperature, K >= 0.7415 (less than 0.3 of the critical temperature). Every single zero of every periodic box with sides
   of at least 4 atoms lies at the solution of an explicit equation, up to an explicit error that becomes exponentially small
   with the side.
Lean has checked the main step of part 3: turning the spins around a finite network from up to down never makes the modulus of
its partition function larger, for all complex fields with |z| <= 1.

WHAT WAS KNOWN BEFORE
The circle theorem (Lee and Yang 1952), the polynomials (Sykes and others 1973, 1980), inequalities from the positive measure
(Bessis, Drouffe, Moussa 1976), the lower limit for the gap (Peters and Regts 2020), the behaviour of the largest zeros of the
polynomials as an observation (Gaunt 1978), and the form of the equation in part 3 for low enough temperatures (Biskup, Borgs,
Chayes, Kleinwaks, Kotecky 2000 and 2004). The paper says exactly what is new.

WHAT IS NOT PROVED
A formula for the density of the zeros at every temperature. Between the critical coupling 0.2217 and 0.7415 only part 1 holds.
The tables of the windows are computed in double precision and not in interval arithmetic. No human expert has checked the
paper yet.

Made with Claude, an AI model by Anthropic.
