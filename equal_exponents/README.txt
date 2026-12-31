DIFFERENT MAGNETS IN SPACE WITH PROVABLY EQUAL CRITICAL EXPONENTS
Viet Dang, Dresden, 28 December 2026

exponents_paper_2026-12-28_1509.pdf   the paper, 11 pages
exponents_paper_2026-12-28_1509.tex   its LaTeX source; it needs the two files in the folder figures
figures/       the two figures
lean/          the proof for Lean 4 (Decorated.lean) with its own README.txt
programs/      check.py     repeats the numbers and tests of the paper: python3 check.py (needs numpy, about one minute)
               check_out.txt   what it prints
               disorder.c   simulation of a magnet with a random mixture of two tuned networks
               run_disorder.sh, run_more.sh   all runs of it (about 14 minutes)
               disorder_data.txt, disorder_more.txt   its results, one line for each run

WHAT IS PROVED
1. Replace every bond of the cubic Ising magnet by a small ferromagnetic network with two ends. The networks may differ from bond
   to bond, also at random. If each of them is tuned, so that at one common temperature all act like the critical bond of the cubic
   lattice, then the new magnet has the same critical exponents as the cubic magnet: spontaneous magnetization, critical
   isotherm, susceptibility and correlation length above the critical temperature, correlations at it. The field may act on
   all atoms. The proof does not assume that exponents exist.
2. If the network is the same on every bond, the whole magnetization curve agrees after a change of the units, with an explicit
   error. If the networks are random, the average sees only the mean slope of their strengths.
3. chi >= c L^(4/3) for the susceptibility chi and the sharp length L, so nu <= 3 gamma / 4 if the exponents exist. This rests on
   a published theorem of Duminil-Copin and Panis (2025).
4. What published inequalities and point 3 leave together for the exponents, if they exist.
Lean has checked the comparison of the fields behind point 1 for finite magnets, and two smaller steps.

WHAT WAS KNOWN BEFORE
The replacement of bonds by networks is due to Fisher (1959). That one network on all bonds does not change the exponents
without a field is common knowledge. The paper says exactly what is new.

WHAT IS NOT PROVED
This does not explain universality. It enlarges the set of magnets for which it is exact, because every network is tuned.
Mixtures that are not tuned, unequal strengths along the axes and bonds between atoms further apart are not covered. No critical
exponent is calculated. A remark in the paper reports preprints of December 2026 that nobody has refereed; nothing rests on
them. No human expert has checked the paper yet.

Made with Claude, an AI model by Anthropic.
