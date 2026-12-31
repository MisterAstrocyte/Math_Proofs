# Three missing proofs for the numbers of the critical Ising magnet: partial results

Dang Van Viet, Dresden, 31 December 2026, version 2. The proofs, the programs and the text were made with Claude, an AI model by Anthropic. No human expert has checked them yet.

## What is asked
The numbers of the critical magnet in space would have an exact definition if three things were proved: (E) the crossing equations have a solution, (U) it is the only one, (A) the magnet made of atoms is this solution. **All three are still open:** they are not proved in a refereed text, and not proved by us. The exact numbers of the magnet are not found here.

T. C. Huang (Hexagon 2612.02399, 338 pages, December 2026) claims that the magnet has exactly one scaling limit and that this limit is conformal. That preprint is not refereed. We have read 72 of its pages and found no error there, and we use nothing from it.

## What is shown
1. **On a line a finite calculation can say yes** (Theorems 1 to 3). Finitely many fields that satisfy finitely many linear conditions can be completed to an exact solution. A random walker on the ladder of the heavy fields does it.
2. **A whole region is proved** (Theorem 4, with a computer): solutions with only two chosen fields, for all s between 1/2 and 1.
3. **Alone or provable** (Theorem 5): at every point there is either such a certificate with room to spare or a functional, never both. An isolated solution cannot be found in this way.
4. **Random zoom** (Theorems 8 and 9): seen from a random distance, a critical lattice has a law that does not change under zooming, and almost every view has a sharp dimension. So the typical view is enough for sharp critical exponents, and (E) and (A) become one question.
5. **Luck** (Section 5, numbers only): in space, walkers find the known point quickly, but this proves nothing. The table for the plane belongs to a simulated landscape that flatters the walkers.

## Who proposed what
Section 6 of the paper says what is known: the analytic functional bootstrap (Mazac and Paulos; Paulos and Zan), the inequalities for the lattice (Messager and Miracle-Sole; Simon; Aizenman and Duminil-Copin), random zooms of fractal measures (Hochman). Step 2 of Table 2, the rotations, is proved by now for the spin. This theorem is not ours: Wang; Chang, Liu, Ma and Xu; for more magnets Qiu (see the package `rotations.zip`).

## How to run
Python 3.13 with numpy, scipy, mpmath, matplotlib and python-flint. Start the programs inside the folder `programs`. Times on one core of a busy machine.

| Command | What it does | Time |
|---|---|---|
| `python3 check_region.py` | Theorem 4: proves the 38,753 boxes of `data/region_boxes.json` again, checks that there are no gaps, prints the border function | 36 s |
| `python3 prove_region.py 5` | Theorem 4: makes the list of boxes from nothing (writes `data/region_boxes.json` again; uses `region.py`) | about 4 min |
| `python3 test_explicit.py 200` | test without the walker: adds up all blocks at 200 random places and compares both sides of the crossing equation | 100 s |
| `python3 certify.py` | proves the 103 other certificates in `data/certificates_line.json` | 27 s |
| `python3 test_crossing.py 103` | tests these certificates with blocks | 41 s |
| `python3 test_formulas.py` | the operator on blocks and the constant J, high precision | 21 s |
| `python3 integrals.py` | the completions from their integral formula, compared with `walk.py` | 1 s |
| `python3 walker_mc.py` | throws the dice for Figure 1 (writes `data/walker_mc.json` again) | 23 s |
| `python3 edges.py` | lower edges for Figure 2, ordinary numbers (writes `data/edges_g4.json` again) | 16 s |
| `python3 outer.py 11` | the grey lines of Figure 2, here with derivatives up to order 11 (writes `data/outer_new.json`; the figure uses `data/outer_g4.json` with the orders 11, 21 and 41, a longer run) | 11 s |
| `python3 find2.py` | the search for certificates by linear programming, ordinary numbers (`find_yes.py` and `walk.py` are modules without output of their own) | 5 s |
| `python3 figures.py` | draws both figures | 2 s |

**Lean 4.33 with Mathlib**, no `sorry`, only the three standard axioms. In the folder `lean`, with Mathlib in `LEAN_PATH`: `lean Zoom.lean`, about half a minute. In a Lake project that has Mathlib: `lake env lean Zoom.lean`. It prints the axioms of the eight theorems that Section 6 of the paper names; the output is in `lean/output.txt`.

## Files
* `three_proofs.pdf`, `three_proofs.tex` (run `pdflatex three_proofs.tex` three times), `figures/`
* `lean/Zoom.lean`, `lean/output.txt`
* `programs/`, `data/`
* `luck/`: programs and data of Section 5, made by a second instance of Claude. `RESULT.md` is its report. Added later by the first instance: `space_memory_check.json` (six more walkers with memory in space) and `space_learn.py` with `space_learn.json` (walkers who learn their step length, in space). `room.py` (with `README_room.md`) tests one pair (s,e) in space with 50 to 140 equations; it needs clarabel, and gcc with AVX-512 to build `roomlib.so`. `exact_m.py` needs `generic_c.py` from the package `bootstrap_islands.zip` of the second paper. These are ordinary numbers and not proofs.

## What has changed in version 2
The theorems, their numbers and the proofs are the same. Step 2 of Table 2 (rotations) is no longer open for the spin. Huang's claim is named. A paragraph "Added in version 2" in Section 6 lists the papers that continue this one: `rotations.zip`, `plane_magnet.zip`, `far_views.zip`, `exact_solutions.zip`, `never_free.zip`. The references name the packages. Some comments in the programs were corrected; no line of code changed.
