THE LEAN PROOF THAT BELONGS TO THE PAPER
"The paths of the Ising magnet under zooming out: a plane with a fence, two exact paths and a measured one"

Flow.lean           335 lines. The theorems of this paper that Lean has checked.
Scaling.lean        1130 lines. From the paper "The scaling functions of the Ising magnet": the product over the zeros and the sums of the
                    first and second powers. Flow.lean needs this file.
CircleTheorem.lean   245 lines. The circle theorem of Lee and Yang for finite networks, with Asano's contraction.
Windows.lean         636 lines. From the paper "Limits for the universal amplitude ratios of the Ising magnet". Scaling.lean needs it.
Walls.lean           757 lines. From the paper "The law of the walls in a long Ising magnet below the critical temperature".
Covering.lean        713 lines. The definitions of networks and partition functions, from the paper "The finite-size correction of the
                    Ising model counts its phases".
lakefile.toml, lean-toolchain   say which versions are used: Lean 4.33.0, Mathlib v4.33.0.

HOW TO CHECK IT
1. Install Lean: https://lean-lang.org/install
2. Open a terminal in this folder.
3. lake exe cache get        (downloads the finished files of Mathlib)
4. lake build                (about four minutes)
   The last lines list the axioms behind the theorems. They have to be
   propext, Classical.choice, Quot.sound and nothing else.
5. lake env leanchecker Flow
   This passes the finished proof to the kernel of Lean once more. No output means: accepted. Always give the name of a
   file; without a name the program may go through all of Mathlib, which takes hours.

THE THEOREMS OF Flow.lean          (the last three for every finite network with couplings K >= 0 and at least two atoms, at any temperature)
A, B, C are the second, fourth and sixth moment of the total magnetization S;  V = (4 A + 3 A^2 - B) / 6;
T = (30 A^3 - 15 A B + 60 A^2 + C - 20 B + 64 A) / 120.
power_sums3         the third derivative at zero of a product of factors 1 + w x, in sums of powers of the numbers w
sinh_derivs6        the fourth, the fifth and (at zero) the sixth derivative of a polynomial in sinh^2 h
weights_moments6    the sum of the cubes of the numbers w of the product over the zeros is T        (third formula of (8))
cauchy3, pairs3, sq_sum_ge     three inequalities between sums of powers
plane_fence         0 < A,  A^2 <= B,  B^2 <= A C,  V^2 <= A T,  2 T^2 <= V^3,  A <= V                  (formula (2) of Theorem 1)
plane_fence_scaled  with a' = V / A^2 and c' = T / A^3:  a'^2 <= c'  and  2 c'^2 <= a'^3
plane_fence_plain   with q = B / A^2, r = C / A^3, a = (3 - q) / 6, c = (r - 15 q + 30) / 120:
                    1 / (3 A) <= a <= 1 / 3,   a^2 + 1 / (45 A^2) <= c,   (6 a^2 + 9 a - 1) / 20 <= c        (first three parts of formula (3))

WHAT LEAN DOES NOT CHECK
- The limit of large magnets in Theorem 1, formula (4) (it follows from formula (3) by letting A grow).
- Theorem 2 (the path of long cold boxes), Proposition 3 (the complete graph) and Proposition 4 (the two ends).
  Theorem 2 rests on the paper about the scaling functions and on theorems about the infinite lattice that are quoted.
- All numbers. They come from the programs in the folder programs.

WHAT A READER HAS TO CHECK
Lean checks the proof. Whether the statements say what the paper claims, a person has to check. For this, read the
definitions Net, sp, Z in Covering.lean, num and mean in Windows.lean, total and weights in Scaling.lean, and the
statements of the theorems above.

The circle theorem (Lee and Yang 1952) is classical. That the cumulants of a ferromagnet are sums of powers over its zeros
is a formula of Newman (1975).

Made with Claude, an AI model by Anthropic, on 28 December 2026.
