THE LEAN PROOF THAT BELONGS TO THE PAPER
"The scaling functions of the Ising magnet: one family at every temperature except the critical one, and a window at the
critical one"

Scaling.lean        1130 lines. The theorems of this paper that Lean has checked.
CircleTheorem.lean   245 lines. The circle theorem of Lee and Yang for finite networks, with Asano's contraction. The proof is the one from
                    the paper "Lee and Yang's theorem for the gauge twin" of the same day.
Windows.lean         636 lines. From the paper "Limits for the universal amplitude ratios of the Ising magnet": four copies of a network
                    that are turned against each other. Scaling.lean uses this for the inequality of Griffiths, Hurst and Sherman.
Walls.lean           757 lines. From the paper "The law of the walls in a long Ising magnet below the critical temperature".
                    Windows.lean needs this file.
Covering.lean        713 lines. The definitions of networks and partition functions, from the paper "The finite-size correction of the
                    Ising model counts its phases". Walls.lean needs this file.
lakefile.toml, lean-toolchain   say which versions are used: Lean 4.33.0, Mathlib v4.33.0.

HOW TO CHECK IT
1. Install Lean: https://lean-lang.org/install
2. Open a terminal in this folder.
3. lake exe cache get        (downloads the finished files of Mathlib)
4. lake build                (about three minutes)
   The last lines list the axioms behind the theorems. They have to be
   propext, Classical.choice, Quot.sound and nothing else.
5. lake env leanchecker Scaling
   This passes the finished proof to the kernel of Lean once more. No output means: accepted. Always give the name of a
   file; without a name the program may go through all of Mathlib, which takes hours.

THE THEOREMS                                    (all for every finite network with couplings K >= 0, at any temperature)
ghs                 the third cumulant of the magnetization is not positive in a field h >= 0
gauss_upper         the mean of exp(h S) is at most exp(h^2 <S^2> / 2)
LeeYang.lee_yang    the circle theorem: all zeros lie at a purely imaginary field
product             the square of the mean of exp(h S) is a product of 1 + w sinh^2 h with numbers w >= 1, one for each atom
weights_moments     the sum of the numbers w is <S^2>, the sum of their squares is (4 <S^2> + 3 <S^2>^2 - <S^4>) / 6
window              Theorem 4 without the second lower limit
circle_lower        the second lower limit in Theorem 4
window_limit        the first part of Corollary 5: for every sequence of networks with <S^2> -> infinity and <S^4>/<S^2>^2 -> q < 3
ring_two_levels, ring_zeros     a ring with two levels, and the zeros of cosh sqrt(mu^2 + xi^2)

WHAT LEAN DOES NOT CHECK
- Theorem 1 (the function of large boxes at every temperature except the critical one), Theorem 3 (the two levels in a
  field) and Corollary 2 (zeros and order). They need the limit of large boxes and theorems about the infinite lattice that are quoted.
- The part of Corollary 5 with the sixth moment.
- All numbers. They come from the programs in the folder programs.

WHAT A READER HAS TO CHECK
Lean checks the proof. Whether the statements say what the paper claims, a person has to check. For this, read the
definitions Net, sp, Z in Covering.lean, num and mean in Windows.lean, total in Scaling.lean, and the statements of the
theorems above.

The inequality of Griffiths, Hurst and Sherman (1970), the circle theorem (Lee and Yang 1952) and the upper limit
exp(h^2 <S^2> / 2) (Newman 1975) are classical.

Made with Claude, an AI model by Anthropic, on 27 December 2026.
