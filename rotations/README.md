# Every scaling limit of the critical Ising magnet is invariant under rotations: a short proof

Dang Van Viet, Dresden, 31 December 2026, version 2. The proof, the programs and the text were made with Claude, an AI model by Anthropic. No human expert has checked them yet.

## What is shown
1. **Theorem 1.** Every scaling limit of the critical Ising magnet on the cubic lattice is invariant under all rotations: all correlations of the spins at distinct points, and the law of the limit field.
2. **Theorem 3.** The same holds for every field with the symmetry of the cube, mirror positivity in the axial and in the diagonal planes, a pairing bound and a size below 4. The reason is a rule of eight (Step 8 of the proof).
3. **Propositions 4 to 6.** For two points nothing more is needed. In the plane the number 4 is the exact border. A round two-point function alone is not enough.
4. **Proposition 7.** A typical view is white noise, the free massless field, or a field without contact term with a size above 1/2. By a later paper (package `never_free.zip`) only the third case occurs for the magnet.

## Who proposed what
Theorem 1 is not ours. It was proposed at about the same time by Guochen Wang (Hexagon 2612.02303, 15 December 2026), by Chi-Ming Chang, Reiko Liu, Wen-Jie Ma and Fengjun Xu (Hexagon 2612.02172, 15 December 2026), and for more magnets by Zhongpu Qiu (arXiv:2612.26587, 16 December 2026). Qiu had proved it for two points before (arXiv:2611.35889). The plan of our proof is Wang's. None of these texts is refereed. For the angular frequency four Qiu's second paper has the same argument as our Step 8. We did not find the rule of eight for all orders, the sizes below 4, the border in the plane, the example with two points and the statement on typical views in these texts. Section 7 of the paper says whose idea is what.

## What is not shown
Conformal invariance, that there is only one scaling limit, and the exact numbers of the magnet. (T. C. Huang, Hexagon 2612.02399, claims the first two. That preprint is not refereed, and we use nothing from it.)

## How to run
The programs test examples and single steps with ordinary numbers. The proof does not use them. Python 3.13 with numpy and mpmath. Start them inside the folder `programs`; each one writes its numbers into the `.json` file of the same name.

| Command | What it tests | Time |
|---|---|---|
| `python3 checks.py` | Section 4: the field with a round two-point function, and the sum of three currents | 4 s |
| `python3 checks2.py` | positivity of the border example in the plane; the operator bound of Section 5 on a strip of width 6 | 5 s |
| `python3 checks3.py` | mirror positivity at imaginary angles for fields that are not round (needs `checks.py`) | 2 s |
| `python3 checks5.py` | the quoted inequalities (Q2) and (Q3) on 1500 random magnets with 8 spins | 1 s |

**Lean.** `lean/Eight.lean` has two statements: `only_zero` (the counting in Step 9, with the convexity and the multiples of eight as assumptions) and `odd_quarter_vanishes` (the sign in Step 8). It was checked with Lean 4.33 and Mathlib. With Mathlib in `LEAN_PATH`: `lean Eight.lean`, a few seconds. In a Lake project that has Mathlib: `lake env lean Eight.lean`. The file prints the axioms; the output is in `lean/lean_out.txt`. There is no `sorry`.

## Files
* `rotations.pdf`, `rotations.tex` (run `pdflatex rotations.tex` three times)
* `programs/`: `checks.py`, `checks2.py`, `checks3.py`, `checks5.py` and their outputs `checks.json`, `checks2.json`, `checks3.json`, `checks5.json`
* `lean/`: `Eight.lean`, `lean_out.txt`

## What has changed in version 2
The theorems, their numbers and the proofs are the same. The texts of Chang, Liu, Ma and Xu and the second text of Qiu are named; we saw them only after version 1. Wang's other results are checked by now, so for the magnet only the third case of Proposition 7 occurs. Section 6 names a theorem on vector fields and Huang's claim. The references name the packages.
