THE CRYSTAL ON A THREAD: CLOSER LIMITS FOR THE FREE ENERGY OF THE ISING MAGNET IN SPACE
Viet Dang, Dresden, 28 December 2026

thread_paper_2026-12-28_2056.pdf   the paper, 8 pages
thread_paper_2026-12-28_2056.tex   its LaTeX source; it needs figures/fig_thread.pdf
figures/       the figure
lean/          the proof for Lean 4 (Thread.lean) with its own README.txt
programs/      check.py         repeats the numbers of the paper apart from the longest runs: python3 check.py (numpy and gcc, ten seconds)
               check_out.txt    its output
               thread.c         the free energy of a thread (p,q,r), with certified limits
               site.c, slab.py  slabs and tubes for the lower limits, with certified limits
               make_limits.py, refine.py, start.json   made limits.json (about 40 minutes in all; make_limits.py needs scipy)
               limits.json      all limits, with the threads and the changed couplings
               earlier_limits.txt   the limits of the earlier paper
               table.txt        the table of all temperatures
               shapes_raw.json, shapes.json   120 threads at the critical point
earlier/       the earlier paper "The free energy of the Ising magnet in space"

WHAT IS PROVED
1. Take three whole numbers p < q < r and join each atom n of a chain to n+-p, n+-q and n+-r. The free energy of this thread is at
   least that of the cubic crystal, at every temperature. Lean has checked the finite form.
2. If the thread has no short closed loops, the two differ by at most 6K/n. So the crystal is a limit of threads.
3. At the critical point 0.7777328 <= f <= 0.7788116. That window is a third as wide as the one of the earlier paper.

WHAT IS MEASURED, NOT PROVED
The best threads are those whose closed loops form a lattice close to the hexagonal one. In the plane, at the critical point, the threads
(p,q) follow f + (pi/12)/(p^2+q^2).

WHAT WAS KNOWN BEFORE
Kramers and Wannier wound the square lattice on a screw in 1941. The inequality for covers is a theorem of N. Ruozzi (2012) for a wide
class of models. The way of searching comes from AlphaEvolve and FunSearch of Google DeepMind. The paper says exactly what is new.

WHAT IS NOT PROVED
There is no formula for the free energy. No human expert has checked the paper yet.

Made with Claude, an AI model by Anthropic.
