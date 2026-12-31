# The magnet of the plane is the only solution near its point

Dang Van Viet, Dresden, 31 December 2026, version 2. The proofs, the programs and the text were made with Claude, an AI model by Anthropic. No human expert has checked them yet.

## What is shown
The numbers of a critical magnet would have an exact definition if three things were proved: a solution of the crossing equations exists (E), it is the only one (U), and the magnet made of atoms is this solution (A). We put the three together for the magnet of the plane.
1. **Theorem 1.** Take a unitary theory in the plane with a stress tensor. Let the energy be the only scalar below dimension 2 in sigma x sigma, and the stress tensor the only field with spin 2 below dimension 3. If 0 < s <= 3/20 and 9/10 <= e < 2, then s = 1/8, e = 1, and all four-point functions of sigma and the energy are those of the Ising magnet.
2. **Proposition 2 (computer proof in ball arithmetic).** The central charge is below 7/10 in this region. After that polynomials in the central charge leave only c = 1/2.
3. Up to s = 1/5 there are exactly two such points. At the free edge of the magnet crossing alone makes the last step.

## Who proposed what
The theory of the plane magnet is due to Belavin, Polyakov and Zamolodchikov, the list of central charges to Friedan, Qiu and Shenker, the scaling limit of the lattice to Chelkak, Hongler and Izyurov. We have not found the combination in the literature; our search was short.

## What is not shown
Nothing is shown for the magnet in space. There (E), (U) and (A) are open: not proved in a refereed text, and not proved by us. Section 9 says which piece is missing.

## How to run
Python 3.13 with python-flint, numpy, scipy, mpmath. Start every program inside the folder `programs`. Times on one core.

| Command | What it does | Time |
|---|---|---|
| `python3 prove.py` | PROOF of Proposition 2: checks all 42 functionals in `certificates.json` and that the regions are covered | 8 to 20 s |
| `python3 second.py small 30` | second proof program with another formula; also `box1 40` (40 s), `ext 40` (70 s), `box2 40` (150 s), `gap25 40` (5 s) | 1 s |
| `python3 gram.py` | the determinants of Section 4 in exact fractions | 1 s |
| `python3 local.py` | the table of the norms near the magnet, exact fractions | 1 s |
| `python3 check_formulas.py` | tests of the formulas | 1 s |
| `python3 test_exact.py`, `test_random.py` | the functionals on exact solutions and on random fields | 1 min each |
| `python3 test_dense.py` | 2.8 million allowed fields, ordinary numbers | 4 s |
| `python3 three.py 11 4.0` | numbers in Section 7 | 25 s |
| `python3 edge.py` | numbers in Section 8 | 2 s |
| `python3 cover.py 5 30 7/10 2 3 out.json 3/25 13/100 9/10 1 3/25 13/100 1 2` | example of the search for functionals (uses `lpc.py`) | 2 s |

**Lean 4.33 with Mathlib**: `lean/Point.lean`, no `sorry`, standard axioms only. With Mathlib in `LEAN_PATH`: `lean Point.lean`, under one minute. Output: `lean/lean_out.txt`. It contains the signs of the five determinants and the steps named in the paper, not the whole proof.

## Files
* `plane_magnet.pdf`, `plane_magnet.tex` (run `pdflatex plane_magnet.tex` three times)
* `programs/`: the programs above, `ball.py` (the checker, used by `prove.py` and `cover.py`), `certificates.json` (the functionals), the outputs `*_out.txt` and `second_*.txt`, and `negative_control.txt` (false claims that the checker refuses)
* `lean/`: `Point.lean`, `lean_out.txt`

## What has changed in version 2
The theorems, their numbers and the proofs are the same. The introduction names T. C. Huang's claim of one conformal scaling limit in space (Hexagon 2612.02399, not refereed, not used), and Section 9 says what is known by now about the scaling limits in space. The references name the packages.
