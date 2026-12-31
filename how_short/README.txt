HOW SHORT CAN THE CRITICAL MAGNET BE WRITTEN? COMPRESSION AND THE THREE-DIMENSIONAL ISING MODEL
Viet Dang, Dresden, 28 December 2026

short_paper_2026-12-28_1618.pdf   the paper, 8 pages
short_paper_2026-12-28_1618.tex   its LaTeX source; it needs figures/fig_short.pdf and programs/tc.py
figures/       the figure
lean/          the proof for Lean 4 (Luck.lean) with its own README.txt
programs/      tc.py          the program with 637 signs that prints limits for tanh K_c, each line closer than the last.
                              It is exact and never wrong, but do not wait for its second line: it has to go through at least 2^64 states first
               check.py       repeats the numbers of the paper: python3 check.py (standard Python; gcc for the last part; 20 seconds)
               check_out.txt  its output
               table.txt      proved limits for the free energy, from the paper on the free energy
               states.json    measured energies and file sizes for 16 temperatures
               sw.c, ctx.c    the simulation of the magnet, and the coder that reads the crystal atom by atom
earlier/       the two papers of the same author that this one uses

WHAT IS PROVED
1. If a number is known to b bits, a formula with at most b - k - 1 bits fits by luck with a chance of at most 2^(-k). Checked by Lean.
2. tc.py prints fractions a < b with a < tanh K_c < b, and b - a shrinks by the factor 2/3 in each line.
3. The critical magnet needs between 0.676 and 0.879 bits per atom.

WHAT IS MEASURED
The entropy at the critical point is 0.805 bits per atom, and the small coder comes down to 0.811. gzip needs 0.939, xz 0.929.

WHAT WAS KNOWN BEFORE
The theory of information (Shannon, Kolmogorov) and both tests of the program. The starting point was an essay by Q. Yuan on compression.
The paper says exactly what is new. It does not find a formula.

Made with Claude, an AI model by Anthropic. No human expert has checked it yet.
