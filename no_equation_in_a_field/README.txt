IN A FIELD, THE ISING MAGNET IN SPACE OBEYS NO ALGEBRAIC DIFFERENTIAL EQUATION IN THE TEMPERATURE
Viet Dang, Dresden, 28 December 2026

field_paper_2026-12-28_1501.pdf   the paper, 11 pages
field_paper_2026-12-28_1501.tex   its LaTeX source
lean/          the proof for Lean 4 (Droplets.lean) with its own README.txt
programs/      check.py       repeats the numbers of the paper: python3 check.py (Python 3 without extra packages, a few seconds)
               check_out.txt  its output
               boxes.c        exact partition functions of small boxes in a field; z24.txt and z27.txt are its results
               remove.c       counts the ways to take cells out of a cube; removed.txt has its results
               boxes.sh       makes the three data files again (gcc, a few minutes at most, up to 0.5 GB of memory)

WHAT IS PROVED
1. Take the magnet on the cubic lattice with equal bonds in a fixed field H (field divided by temperature), H not zero.
   Its free energy, as a function of the coupling K, satisfies no algebraic differential equation, on no interval of K.
   The same holds for the magnetization and all higher derivatives in the field.
2. The coefficients of the low-temperature series in such a field obey no linear recurrence with polynomial coefficients.
3. A pattern in these coefficients: for every m and every j <= m-1 the coefficient that belongs to the surface of a cube of
   side m and to the volume m^3 - j is the coefficient of t^j in the product of 1/(1-t^n)^(8n): 1, 8, 52, 272, 1266, ...

WHAT WAS KNOWN BEFORE
Luo and Tian (two preprints of October and November 2026) proved statement 1 for the plane in every field, and for the cubic
lattice in all fields outside a countable set. They left open the fields for which exp(-2|H|) is an algebraic integer without
a real conjugate above 1, for example the golden ratio 0.618..., and announced a paper on them, which we did not find. The
idea to use droplets is theirs. Statement 3 for fixed j and large m is also in a preprint of Ma (December 2026). New, as far
as we know, are the remaining fields, the exact range j <= m-1 and a bound for all droplets at once.

WHAT IS NOT PROVED
The magnet without a field stays open. Lean has checked only the inequalities between volume and surface, not the main
lemma (Lemma 7) and not the theorems. No human expert has checked the paper yet.

Made with Claude, an AI model by Anthropic.
