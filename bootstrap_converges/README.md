# Convergence of the numerical conformal bootstrap for four identical scalars

Package of the paper by Dang Van Viet, Dresden, Germany, 30 December 2026 (second version, evening).
The proofs, programs and text were made with Claude, an AI model by Anthropic. No human expert has checked them yet.

**What the paper proves.** The numerical conformal bootstrap tests the crossing equation with finitely many derivatives at one point. The paper proves that nothing is lost in the limit: the allowed values, the bounds on gaps and the bounds on squared OPE coefficients converge to the true ones, and a solution stands at the end. One assumption is needed: the first equations bound the total strength of all fields. In three dimensions this is proved here for all unitary fields and 1/2 ≤ Δσ ≤ 0.76. The paper also proves that finite solutions are exponentially good: if a list of fields passes the test of order L, its heavy terms have almost no strength, and without them it solves the crossing equation on the line z = z̄ up to an error of the size z^(2L), with explicit constants. In the whole square the error is exponentially small, too. New in the second version: how fast the bounds come down. In one dimension, for Δσ = 1/2, the best gap of order L is at most 2 + C/L (Theorem 11), and a derived law gives the leading term 5/(πL). In three dimensions better tests suggest that the end for the gap 5 lies about 0.000009 above the critical Ising magnet, so that the two are close neighbours but not equal.

| file | what it holds | place in the paper |
|---|---|---|
| `bootstrap_converges.pdf`, `.tex`, `figures/` | the paper | |
| `lean/MiddlePoint.lean` | Lean 4 proof of the core, on the line and in the square, no gaps, standard axioms only (Section 5 is not checked by Lean) | Theorems 4 and 7, equation (6), Lemma 1 |
| `lean/Positivity.lean` | Lean 4 proof of the key formula behind the speed: all Taylor coefficients are ≥ 0 (the rest of Section 10 is not checked by Lean) | Lemma 13 |
| `certificates/weight.json` (8) | functionals that are positive on every field that unitarity allows | Theorem 8 |
| `certificates/gap5.json` (28) | no solution with the gap 5 for 0.51833 ≤ Δσ ≤ 1 | Theorem 10 |
| `certificates/gap4.json` (29) | no solution with the gap 4 for 0.51886 ≤ Δσ ≤ 0.7269 | Theorem 10 |
| `data/ends.json`, `data/flat.json` | computed ends in space and in the plane, with the fields of the solutions there | Table 1, Figure 1b |
| `data/line.json` | the test in one dimension, 2 to 40 equations, 40 digits | Section 9, Tables 2 and 3, Figure 1a |
| `data/line_size_0.75.json` | the same for Δσ = 3/4 | Table 4 |
| `data/product_ends.json` | computed ends with product functionals in the plane and in space, with the solutions and the functionals | Section 10, Table 5, Figure 2b |
| `data/right_side.json` | search on a grid to the right of the ends, with all scalars from 1/2 on | Section 8 |

The certificates are proofs once the programs have accepted them. The files in `data/` are ordinary computed numbers; no proof rests on them. The strengths in `ends.json` and `flat.json` are in units of (4r)^Δ with r = 3 − 2√2; the strength of the paper (share at the middle point) is 1.03 to 1.04 times larger for the light fields. `inside_space.py` prints both.

**Check it yourself** (from this folder)

- Lean: `lake env lean lean/MiddlePoint.lean` and `lake env lean lean/Positivity.lean` inside a project with Mathlib (made with Lean 4.33 and the Mathlib of that release). They print the axioms used: `propext`, `Classical.choice`, `Quot.sound`.
- Ball arithmetic (needs python-flint; missing tables are built first):
  `python3 programs/verify_weight.py certificates/weight.json` (table: about 5 minutes)
  `python3 programs/verify_new.py certificates/gap5.json certificates/gap4.json` (tables: about 10 to 20 minutes for 55 equations and 25 to 40 for 78 on two cores)
- Tests with an exact solution and with wrong inputs that must be refused:
  `python3 programs/new_control.py certificates/gap5.json`, `python3 programs/new_control.py certificates/gap4.json`
- One dimension (needs python-flint, about 15 minutes with two processes): `python3 programs/line_exact.py data/line_start.json line_again.json 2`
- Finite solutions against the limits of Theorem 4 (Table 3): `python3 programs/inside.py data/line.json` (one dimension, needs mpmath), `python3 programs/inside_space.py data/ends.json` (space, needs numpy)
- Section 10 (needs mpmath, numpy, python-flint; about 2 minutes): `python3 programs/speed_checks.py`
- The solutions of the product tests, put into the crossing equation itself with blocks from another program: `python3 programs/product/check_solution.py data/product_ends.json`
- The figures: `python3 programs/figure.py data/line.json data/ends.json data/flat.json figure.pdf`, `python3 programs/figure_speed.py data/line.json data/line_size_0.75.json data/ends.json data/flat.json data/product_ends.json figure2.pdf`

**The programs**

- `programs/newcheck.py`, `fast.py`: strict check of a certificate and its tables. `weightcheck.py`: strict check of a functional for Theorem 8. They are built on `onecheck.py`, `countcheck.py`, `tail.py`, `cert.py`, `rb.py` (blocks and their tails in ball arithmetic). `table.py` (published fields) is loaded only because `tail.py` also serves older proofs; no proof of this package uses it.
- `programs/two_gaps.py`: the guesses for the limit from the computed ends (Section 8). `figure.py`, `figure_speed.py`: the figures. `speed_checks.py`: checks for Section 10.
- `programs/product/`: the product functionals of Section 10. `fun1d.py`, `tab2.py`: functionals on the line and their tables (python-flint); `pf2.py` with `col3b.c`: columns of the linear programs in the plane and in space; `street4.py`, `ends.py`: search for an end, each step from the solution of the step before; `scratch_end.py`: the same with every step from scratch (used for 288 tests, and for the gap 5.5 from 162 tests on); `magnet_sum.py`: the crossing equation of the magnet with its 41 published fields; `check_solution.py`: independent check. Run `build.sh` in that folder first (gcc with libquadmath).
- `programs/search/`: how things were found. `newfind.py` with `ipmdd.c`: certificates; `weight.py`: the functionals of Theorem 8; `rough.py`, `rough_sharp.py`: the ends in space; `rough_plane.py`: the ends in the plane; `right_side.py`: the grid to the right of the ends; `line_search.py`: start values for one dimension. Run `build_simplex.sh` first (gcc with libquadmath).

The certificates and the computed ends come from the package `end_of_the_street.zip` of the same day, which had the convergence theorem for three dimensions only.
