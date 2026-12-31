FROM d TO d+1 DIMENSIONS: WHEN WEAKLY JOINED ISING LAYERS ORDER
Viet Dang, Dresden, 28 December 2026

layers_paper_2026-12-28_1526.pdf   the paper, 11 pages
layers_paper_2026-12-28_1526.tex   its LaTeX source; it needs figures/fig_layers.pdf
figures/       the figure
lean/          the proof for Lean 4 (Layers.lean) with its own README.txt
programs/      check.py       repeats the numbers of the paper: python3 check.py (needs numpy, about 90 seconds); its output is check_out.txt
               cylinder.py    exact tests of the inequalities on columns of 4 x 4 atoms, 14 random pairs of couplings
               smalltorus.py  exact tests of the infrared bound on small tori, 36 random pairs
               tests_out.txt  the output of these two
               wolff.c        the simulation of planes joined to a magnet in space; runmc.sh and runmc2.sh start it
               mc.txt, mc2.txt   its results: K, K', side, layers, <m^2>, error, <m^4>/<m^2>^2, error, number of clusters
               curve.txt      the two proved limits in the figure: K, chi of the plane, lower limit, upper limit
                              (python3 check.py curve computes them again)
earlier/       the paper of the same author that this one uses

THE QUESTION
Layers of an Ising magnet in d dimensions are joined by bonds K'. K' = 0 is dimension d, equal bonds are dimension d+1. How strong
must the bonds be for order, if one layer alone is a little too warm? The answer uses two numbers of one layer: its
susceptibility chi and its correlation length xi.

WHAT IS PROVED
1. No order if (2 chi - 1) tanh K' < 1, in every dimension. A similar rule holds for films of N layers. Lean has checked the
   finite form of the first rule.
2. Order if sinh 2K' is larger than an explicit constant times xi^2/chi^2, for every d >= 2.
3. For layers of five and more dimensions the critical strength K'_c obeys 2 chi K'_c -> 1 at the critical point of the layer.
4. The crossover exponent phi lies between 2 (gamma - nu) and gamma. For d >= 4 this gives phi = gamma = 1.

WHAT IS COMPUTED OR MEASURED
For planes joined to a magnet in space both limits, from exact correlations of the plane with ordinary rounding, and three
simulated points between them. From space to four dimensions 1.214 <= phi <= 1.237 uses critical exponents of others that are
numerical results.

WHAT WAS KNOWN BEFORE
Rule 1 without the "-1", and phi <= gamma, are by Borel, Procacci, Sanchis and Silva (2024). That phi = gamma was argued around
1970 by Abe, Suzuki, Liu and Stanley. For the plane a preprint of 24 December 2026 by Y. Shmalo claims phi = 7/4. We could read
only its abstract, we do not prove this value, and we do not use it.

WHAT IS NOT PROVED
Whether phi = gamma for layers of three dimensions. The numbers are not certified by interval arithmetic. The sharp law (3) was not
tested by a simulation, and it says nothing useful at ordinary couplings. No human expert has checked the paper yet.

Made with Claude, an AI model by Anthropic.
