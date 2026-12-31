# Exact solutions of the crossing equation: moving fields on a line, a region in the plane, and closed ways in space

Dang Van Viet, Dresden, 31 December 2026, version 2. The proofs, the programs and the text were made with Claude, an AI model by Anthropic. No human expert has checked them yet.

## What is shown
1. **On a line** (folder `ladder`): solutions exist in which infinitely many heavy fields sit at places that are not known beforehand (Theorems 5 and 6, with a computer).
2. **In the plane** (folder `planeregion`): exact solutions fill a region of the pairs (s, e) of the two lowest dimensions (Theorem 9 by hand, Theorem 10 with a computer). The magnet of the plane is a limit point of an open set of exact solutions.
3. **In space** (folder `powers`): finite sums of products of powers never give a solution with e > 2s if s < 2 (Theorem 12). At s = 3 one such sum works (Theorem 17).
4. **Newton's method** (folder `inverse`): on a line the inverse of the linearized equations is bounded (Theorem 19). In the plane and in space, at the free field, a single new field with spin two or more has no bounded repair.

## What is not shown
A solution of the crossing equation in space with the spectrum of the magnet, and the numbers of the magnet. (T. C. Huang, Hexagon 2612.02399, claims a construction of the scaling limit of the lattice magnet, which would give a solution. That preprint is not refereed, and we use nothing from it.)

## How to run
Python 3.13 with numpy, scipy, mpmath, matplotlib and python-flint. Start every program inside its own folder. Times on one core.

| Folder and command | What it does | Time |
|---|---|---|
| `ladder`: `python3 prove.py` | PROOF of Theorem 5 at one point; `python3 more.py` for 7 points (15 s) | 2 s |
| `ladder`: `python3 cover.py 5/4 7/4 1/20 1/2 1/25 1/40 300 cover_a.json`, `python3 cover.py 5/4 7/4 1/2 3/4 1/50 1/50 460 cover_b.json`, `python3 cover.py 5/4 7/4 1/100 1/20 1/25 1/200 200 cover_c.json` | PROOF of Theorem 6, three runs | 1 to 4 min together |
| `ladder`: `python3 prove0.py 100 25` | the strips with small strength; `python3 check_boxes.py 20` checks that nothing is left out (7 s) | 3 to 8 s |
| `ladder`: `audit.py`, `sample_T.py`, `check_crossing.py`, `run1.py`, `functional.py`, `explore.py 1.5 1.2 1.8 3.0`, `pgeneral.py`, `pnear1.py` | tests with ordinary numbers | 1 to 100 s |
| `planeregion/prog`: `python3 prove_strip.py` | PROOF for Theorem 10, 250 intervals (test: `prove_strip.py 0 5`, 3 s) | 2 min |
| `planeregion/prog`: `python3 corner.py` | PROOF of the slopes at the magnet | 1 s |
| `planeregion/prog`: `python3 prove_points.py` | PROOF at 87 of 90 single pairs (test: `prove_points.py 40 42`, 15 s) | 8 min |
| `planeregion/prog`: `gap_check.py`, `checks_theorem1.py`, `plot_region.py` | numbers, tests, the figure | 1 s to 2 min |
| `powers`: `python3 check_s3.py`, `python3 check_ingredients.py` | Theorem 17 and ingredients of Theorem 12 in exact arithmetic | 5 s, 2 s |
| `powers`: `check_s2.py`, `lp_scan.py`, `lp_large_spin.py`, `try_s52.py` | numbers and linear programs | 1 to 13 s |
| `inverse`: `python3 allp.py 7/5 10 1/200` | PROOF of Theorem 19 for s from 0.7 to 5 | 25 s |
| `inverse`: `check_allp.py`, `check_derivative.py`, `check_steps.py`, `check_cor.py`, `energy.py`, `neumann.py`, `line1.py`, `line5.py`, `line_table.py`, `rung.py` | tests and numbers on the line | 1 to 15 s |
| `inverse`: `plane_lp.py`, `plane2.py`, `plane3.py`, `space.py` | the table of the repairs, for example `python3 plane2.py 3/4 7 11 15 19 mode=T`, `python3 space.py gff 5 7 9 11 13` | 6 to 75 s |

`inverse/room.py` needs clarabel and the library `roomlib.so`: `gcc -O3 -march=native -shared -fPIC -o roomlib.so room.c -lquadmath -lm` (needs a processor with AVX-512).

**Lean 4.33 with Mathlib**, no `sorry`, standard axioms only: `ladder/Ladder.lean` and `powers/Powers.lean`, about 10 seconds each. With Mathlib in `LEAN_PATH`: `lean Ladder.lean`. Outputs: `ladder/lean.txt` and `powers/lean_out.txt`. The files contain single steps and not the whole proofs.

## Files
* `exact_solutions.pdf`, `exact_solutions.tex`, `figures/plane_region.pdf` (run `pdflatex exact_solutions.tex` three times)
* `ladder/`, `planeregion/prog/` and `planeregion/data/`, `powers/`, `inverse/`: programs, data (`.json`), outputs (`.txt`, `.out`, `.log`) and Lean files

## What has changed in version 2
The theorems, their numbers and the proofs are the same. The introduction names Huang's claim. The last paragraph of the abstract now says "a proof of this kind": it speaks about proofs that start from the crossing equation. The references name the packages.
