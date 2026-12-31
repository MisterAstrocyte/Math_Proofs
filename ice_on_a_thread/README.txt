ICE ON A THREAD: UPPER LIMITS FOR THE DISORDER OF ICE
Viet Dang, Dresden, 28 December 2026

ice_paper_2026-12-28_2308.pdf   the paper, 8 pages
ice_paper_2026-12-28_2308.tex   its LaTeX source; it needs figures/fig_ice.pdf
figures/       the figure
lean/          the proof for Lean 4 (IceThread.lean) with its own README.txt
programs/      check.py         repeats the numbers of the paper apart from the longest runs: python3 check.py (numpy and gcc, about a minute)
               check_out.txt    its output
               ice.c            the upper limit of a thread, tested in whole numbers
               sectors.c        the largest eigenvalue for each value of the conserved flux
               law.py           the rule for the error of a thread
               runs.py          made runs.json (python3 runs.py small: five minutes; the thread with 31 bits needs 8 GB and half an hour)
               runs.json        all threads with their limits
               even.json        the threads with an even number of bits that give the constant c
               predictions.json what the rule predicted, written before the longest runs

THE QUESTION
In ice each oxygen has four neighbours, and there is one hydrogen between two neighbours, closer to one of them. Each oxygen has two hydrogens
close to it. So N molecules have about W^N arrangements. Nobody knows W exactly. Pauling estimated 1.5, simulations give 1.50747.

WHAT IS PROVED
1. Wind the crystal on a chain of cells with three whole numbers, one of them odd. The chain has at least as many arrangements per molecule
   as the crystal. Lean has checked the finite form, for every crystal whose atoms can be coloured black and white.
2. Ordinary ice: W <= 1.510697. Cubic ice: W <= 1.510790. The programs test these numbers in whole numbers, without rounding.
3. The smallest useful chain gives a formula: W <= (1 + sqrt 5)/2 for cubic ice, the golden ratio. This limit is weak.

WHAT IS MEASURED, NOT PROVED
The limits lie above W by an amount that follows from the lengths of the closed loops of the chain (Section 5 of the paper).

WHAT WAS KNOWN BEFORE
The inequality for covers is a theorem of P. Csikvari and A. Imolay (2020). For cubic ice a better limit, 1.5098377, was proposed on
28 December 2026 in a public collection. For ordinary ice the best earlier limit that we found is 1.5134461. The paper has a table.

WHAT IS NOT PROVED
There is no formula for W. No human expert has checked the paper yet.

Made with Claude, an AI model by Anthropic.
