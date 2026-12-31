# The critical Ising magnet seen from far away: all distances, conformal symmetry, and the second number

Dang Van Viet, Dresden, 31 December 2026, version 2. The proofs, the programs and the text were made with Claude, an AI model by Anthropic. No human expert has checked them yet.

## What is shown
1. **All distances (Section 2).** What holds for typical views gives bounds between any two distances (Theorem 4). Either the infrared bound can be improved by a fixed power between any two distances, or the free field is one of the scaling limits (Theorem 6). There is exactly one scaling limit, or there are uncountably many (Theorem 7).
2. **Conformal symmetry (Section 3).** Almost every view is scale invariant and conformal, if the magnet has a local field without trace that carries momentum (Theorems 11 and 12). General inequalities for ferromagnets cannot replace this field (Theorem 13).
3. **The second number (Section 4).** A typical view of the energy is pure white noise or has no white part (Theorem 17). Its dimension e gives the heat of a window (Theorem 19). Lower bounds for the exponent nu (Theorem 20, Corollary 21).

## Changed since version 1: the first case of Theorem 6 is true
By a proof of Guochen Wang (Hexagon 2612.02303) no scaling limit of the critical magnet in space is Gaussian, and the gain over the infrared bound holds between any two distances. We have checked this proof line by line in a later paper (package `never_free.zip`). It is not refereed, and no human expert has checked our text.

## What is not shown
That the field without trace exists, that all distances show the same picture, that nu = 1/(3-e), and the exact numbers of the magnet. (T. C. Huang, Hexagon 2612.02399, claims one conformal scaling limit. That preprint is not refereed. We have read 72 of its 338 pages and found no error there, and we use nothing from it.)

## Who proposed what
The rotations: Wang; Chang, Liu, Ma and Xu; for more magnets Qiu (see the package `rotations.zip`). That no scaling limit is Gaussian: Nihilist Narwhal; Chang, Liu, Ma and Xu; Wang. That a conserved field without trace gives conformal symmetry is known to physicists (Polchinski). Sections 2.6, 3.7 and 4.7 say what is known and what we have not found elsewhere.

## How to run
Ordinary numbers; the proofs do not use them. Python 3.13 with numpy, scipy and mpmath. Start every program inside its own folder.

| Folder and command | What it does | Time |
|---|---|---|
| `heights`: `python3 edge_tests.py` | Theorem 6 for five explicit covariances, a drifting exponent, a test of Lemma 25 | 11 s |
| `heights`: `python3 examples_abc.py` | Examples A and B of Appendix A | 6 s |
| `conformal`: `python3 checks.py` | ten checks for Section 3: inequality (F3), Ward identities of the free field, the log-periodic example, vector fields | 9 s |
| `second`: `python3 evaluate_windows.py` | makes Table 2 from the data `mc64.txt` and `mc96.txt` | 1 s |
| `second`: `python3 plane_torus.py` | skewness of the energy for periodic squares in the plane | 3 s |
| `second`: `python3 tests_small.py` | the inequalities of Section 4 on 60 small magnets (reads `cube3.txt`) | 1 s |
| `second`: `gcc -O2 -o chain chain.c; ./chain 3 40 8` | Lemma 28: search over all reflections | 10 s |
| `second`: `gcc -O3 -o cube3 cube3.c; ./cube3 > cube3.txt` | exact counts for the cube 3x3x3 | 1 s |
| `second`: `gcc -O3 -march=native -o windows windows.c -lm; ./windows 64 450 20261231 0.2216546 new64.txt` | the simulation: side, seconds, seed, beta, output file. A new run gives other numbers within the errors. The second file came from `./windows 96 450 777 0.2216546 mc96.txt` | 450 s |

**Lean 4.33 with Mathlib**, no `sorry`, only the three standard axioms. With Mathlib in `LEAN_PATH`: `lean Heights.lean` in `heights`, `lean Typical.lean` in `conformal`, `lean Second.lean` in `second`: 5, 55 and 22 seconds on our machine. In a Lake project that has Mathlib: `lake env lean Heights.lean`. The outputs are in `lean_out.txt` and `lean_output.txt`. The files contain the steps that the paper names and not the whole proofs.

## Files
* `far_views.pdf`, `far_views.tex` (run `pdflatex far_views.tex` three times)
* `heights/`: `Heights.lean`, `lean_out.txt`, `edge_tests.py`, `examples_abc.py` with outputs (`.json`, `_out.txt`)
* `conformal/`: `Typical.lean`, `lean_output.txt`, `checks.py`, `checks.json`, `checks_output.txt`
* `second/`: `Second.lean`, `lean_out.txt`, `windows.c`, `mc64.txt`, `mc96.txt`, `evaluate_windows.py`, `evaluate_windows_out.txt`, `windows_table.json`, `plane_torus.py`, `plane_torus_out.txt`, `chain.c`, `cube3.c`, `cube3.txt`, `tests_small.py`, `tests_small_out.txt`

## What has changed in version 2
The theorems, their numbers and the proofs are the same. The first case of Theorem 6 is true (see above), and every view with a sharp size s of the spin has 1/2 < s < 1. Section 3.6 names a theorem from `never_free.zip`: even fields of finitely many spins with mean zero over the symmetries of the cube have at least the size 2s+1, so no vector field of this kind has the size 2. The preprints on rotations and Huang's claim are named. The references name the packages.
