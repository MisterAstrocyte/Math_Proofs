CORRECTIONS TO SCALING IN A HIERARCHICAL MAGNET: EXACT EXPONENTS AND A MAGNET WITHOUT THE LEADING CORRECTION
Viet Dang, Dresden, 28 December 2026

corrections_paper_2026-12-28_1554.pdf   the paper, 11 pages
corrections_paper_2026-12-28_1554.tex   its LaTeX source; it needs figures/fig_corrections.pdf
figures/       the figure
lean/          the proof for Lean 4 (Twist.lean) with its own README.txt
programs/      check.py       repeats the numbers of the paper: python3 check.py (needs numpy, a few seconds)
               check_out.txt  what it prints
               spec.py        the proved limits for the exponents (Theorem 2)
               local.py       the constants near the limit law (Lemma 8)
               orbit.py, orbcert.py      lower and upper bounds for a magnet while it is doubled
               improved.py    the improved magnet, Theorem 1 (a), about 3 minutes; its output: improved_log.txt, improved.json
               amps.py        the seven magnets, Theorem 1 (b), about 10 minutes; its output: amps_log.txt, amps.json
               ratios.py      the universal ratio and the limits of the moments (Theorem 3)
               figure_numbers.py         the twelve values behind the line of Figure 1(b), without a proof
               search.py, gen.py         find good starting numbers; they prove nothing (gen.py needs mpmath)
               data_72.json   the explicit vectors that gen.py found
               region.json    three sequences from the paper on universality, to show that the limit law is the same
               cubes_08.txt ... cubes_32.txt   simulated cubes at the critical temperature, one line for each block of sweeps
earlier/       the author's paper on the paths under zooming out. The author's paper on universality in Dyson's magnet, which this one
               builds on ("Different magnets, one critical behaviour"), is on the page "The open problems of the magnet"

WHAT IS PROVED
All theorems are about Dyson's hierarchical magnet in dimension three and about the complete graph. They are not about the cubic
lattice.
1. There is a hierarchical magnet with the spins 1, 0, -1 whose leading correction to scaling vanishes. The weight of the empty
   state is known to 16 digits. Before the forces are switched on, about one atom in four carries a spin.
2. The exponent of the first correction is omega = 0.6557362864547259849507(1). The later exponents have proved digits too.
3. The corrections of the sixth and the fourth moment have one and the same ratio, 9.7230463048172387(6), for every critical
   magnet of this kind that has a leading correction.
4. Two odd exponents are exactly (d+2)/2 and (d-2)/2 in every dimension d > 2, so 5/2 and 1/2 in dimension three.
5. On the complete graph the leading correction is computed for general atoms. It never vanishes there.
Points 1 to 3 rest on programs that use whole numbers and bound every rounding error. Lean has checked the two identities behind
point 4, but not these programs. An error would matter most in local.py and orbcert.py.

WHAT IS MEASURED
In simulated cubes the ratio of the corrections of two numbers a and c, which describe the shape of the fluctuations, is 0.511(3).

WHAT WAS KNOWN BEFORE
The limit law of this magnet was proved to exist by Koch and Wittwer (1994). Six of the exponents were calculated by Godina, Meurice
and Oktay (1999) without a proof; the digits agree. The paper says exactly what is new.

WHAT IS NOT PROVED
Anything about the cubic lattice. That the weight in point 1 is the only one. No human expert has checked the paper yet.

Made with Claude, an AI model by Anthropic.
