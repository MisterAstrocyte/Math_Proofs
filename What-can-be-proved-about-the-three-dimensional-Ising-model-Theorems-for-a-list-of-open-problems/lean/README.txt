THE LEAN PROOFS THAT BELONG TO THE PAPER
"What can be proved about the three-dimensional Ising model? Theorems for a list of open problems"
(Reports 59 and 60 of the conversation)

NEW WITH THIS PAPER
Zeros.lean      360 lines. The zeros of the magnet in a field and its correlations: the sums of 1/tau^2
                and 1/tau^4 over all zeros tanh h = i tau, and the two bounds for the first zero.
                Also: closed loops and independent coins make the random clusters.
Twelve.lean     297 lines. The exact coefficients of the cubic magnet: the number of loop patterns
                through a bond is divisible by 4, and all coefficients of the energy series by 12.
Formula.lean    65 lines. The formula with three couplings: where it has no singular point, that it
                is Onsager's formula in the plane, and its critical point 1/(1 + 2 sqrt 2) in space.

FROM THE EARLIER PAPERS (Zeros.lean needs them)
Twin.lean, TwinHaar.lean        the equality of the Ising model and the gauge theory
LeeYang.lean                    the theorem of Lee and Yang for the magnet and for the gauge theory

lakefile.toml, lean-toolchain   say which versions are used: Lean 4.33.0, Mathlib v4.33.0.

HOW TO CHECK IT
1. Install Lean: https://lean-lang.org/install
2. Open a terminal in this folder.
3. lake exe cache get        (downloads the finished files of Mathlib)
4. lake build                (a few minutes; Lean checks all six files)
   The last lines list the axioms behind the theorems. They have to be
   propext, Classical.choice, Quot.sound and nothing else.
5. lake env leanchecker Zeros Twelve Formula
   This passes the finished proofs to the kernel of Lean once more. No output means: accepted.

WHICH STATEMENT IS WHICH THEOREM OF THE PAPER
Twin.zeros_pairs, Twin.zeros_quadruples      the two sums over the zeros (Theorem on the first zero)
Twin.no_early_zero, Twin.some_early_zero     the two bounds for the first zero
Magnet.four_divides, Magnet.twelve_divides   the divisibility theorem, part (a), for every box
Neighbour.corner_least, D_bound, plane, cubic_point   the statements about P and D
Twin.loops_and_coins                         the proposition on loops, coins and clusters

WHAT LEAN DOES NOT CHECK
The stability theorem, the weak gauge force, the Galois groups, the differential equation, the wall
and the inequality for four spins are proved in the paper, on paper. They use published theorems
that the library Mathlib does not contain.

WHAT A READER HAS TO CHECK
Lean checks the proofs. Whether the statements say what the paper claims, a person has to check.
For this, read the definitions wt, corr, fieldPoly, zeros, allPairs, allFours, clusterWeight and
loopsAndCoins in Zeros.lean, near, box, bonds, ends, paths and loops in Twelve.lean, P and D in
Formula.lean, and the statements of the theorems.

Made with Claude, an AI model by Anthropic, on 27 December 2026.
