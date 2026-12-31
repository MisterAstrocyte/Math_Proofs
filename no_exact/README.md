# Is there no exact number of the critical Ising magnet? What can be proved, and what stays open

Dang Van Viet, Dresden, 31 December 2026. The question is the author's. The proofs, the programs and the text were made with Claude, an AI model by Anthropic. No human expert has checked them yet.

## The answer in short
"There is no exact number" can mean several things.

| Meaning | Answer |
|---|---|
| The critical coupling K_c, or a correlation at the critical point, is not a definite number | **false**: programs print them to any accuracy, with proof |
| The digits show that there is no formula | **false** for any number of digits |
| There is no regular equation, like Onsager's in the plane, for the critical temperatures of *all* magnets with unequal bonds | **true**, proved here |
| There is no analytic equation *at all* for the critical temperatures of all magnets | **expected**: an argument of physics, no proof |
| The single number K_c or s has no closed formula | **open**, no method is known |

The proved part looks at the edge where the magnet in space falls apart into planes. Let u be the coupling between the planes, K_c(u) the critical coupling inside of the planes, and K_* = ln(1+√2)/2 the critical coupling of one plane.

- **Theorem 5.** For all 0 < u ≤ 1: u^(2/3)/200 ≤ K_* − K_c(u) ≤ 5 u^(4/7).
- **Corollary 6.** Every analytic equation that holds for all critical magnets contains the equation of the plane at least three times along the whole edge. A polynomial equation between tanh K_c(u) and tanh u with whole coefficients has at least the degree 6 in tanh K_c(u).
- **Theorem 7.** With a quoted theorem of Duminil-Copin, Garban and Pete (2014): the power 4/7 is exact, and this degree is at least 14.

- **Section 8, an argument of physics, not a proof.** K_* − K_c(u) = A u^(4/7) (1 + … + b u² ln u + …) with b = 0.16798. If this logarithm is there, no analytic equation at all holds for all critical magnets.

## What it rests on
The idea that the edge speaks against a critical polynomial is due to M. E. Fisher (1995, scaling arguments; we know only the abstract). Theorem 5 uses the exact solution of the plane, the inequalities of Griffiths, of Simon and Lieb and of Messager and Miracle-Solé, and the infrared bound of Fröhlich, Simon and Spencer. The strict limits 1/2 < s < 1 in Theorem 1 use G. Wang's proof, which we checked in our paper "never_free". Nothing measured enters a proof. The magnet's closed formula is **not** found, and it is **not** proved that there is none.

## Files
| File | What it is | Time |
|---|---|---|
| `no_exact_number.pdf`, `.tex` | the paper | |
| `check.py` | the inequalities for one plane against exact determinants, the constants of Section 6, the simulated points (output `check_out.txt`) | 1 s |
| `check2.py` | the integral in the infrared step, the mirror inequality on a small square, the fractions between 4/7 and 2/3 (output `check2_out.txt`) | 1 s |
| `logarithm.py` | the numbers of Section 8 with their tests (output `logarithm_out.txt`) | 30 s |
| `cylinder.py` | Section 8: an independent test with two rolled-up planes (output `cylinder_out.txt`); `python3 cylinder.py 12` is a short run | 3 min, 4 GB |
| `figure.py` | Figure 1 (output `figure_out.txt`) | 2 s |
| `lean/Edge.lean` | Lean 4.33 with Mathlib, no `sorry`, standard axioms (output `lean/lean_out.txt`) | 6 s |

The programs need Python 3 with numpy, scipy, mpmath and matplotlib. Start them inside of this folder, for example `python3 check.py`. They work without error bounds and are no part of the proofs.

**Lean** has checked the way from the estimates of one plane to the two sides of Theorem 5, Corollary 6(a), and the step in Corollary 6(b) and Theorem 7 that allows only powers u^(p/q) with q ≥ 3, or with q divisible by 7. It has not checked the estimates of one plane, the inequalities of statistical mechanics, the theorem of Puiseux and the proof of Theorem 7.

The text: run `pdflatex no_exact_number.tex` three times.
