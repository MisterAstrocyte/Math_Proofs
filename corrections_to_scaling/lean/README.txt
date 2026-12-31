THE LEAN PROOF THAT BELONGS TO THE PAPER
"Corrections to scaling in a hierarchical magnet: exact exponents and a magnet without the leading correction"

Twist.lean     92 lines. The two identities behind Theorem 4 (the exact odd exponents).
lakefile.toml, lean-toolchain   say which versions are used: Lean 4.33.0, Mathlib v4.33.0.

HOW TO CHECK IT
1. Install Lean: https://lean-lang.org/install
2. Open a terminal in this folder.
3. lake exe cache get        (downloads the finished files of Mathlib)
4. lake build                (less than a minute after the download)
   The last lines list the axioms behind the theorems. They have to be
   propext, Classical.choice, Quot.sound and nothing else.
5. lake env leanchecker Twist
   This passes the finished proof to the kernel of Lean once more. No output means: accepted. Always give the name of the
   file; without a name the program may go through all of Mathlib, which takes hours.

THE THEOREMS          (f is any polynomial over a field of characteristic 0; for shift_identity any field will do)
W N g           the mean value of g(z + Z) over a random number Z with the standard bell curve, written as the sum of
                g^(2j) / (2^j j!) for j < N
T s N f g       multiply f and g, replace z by s z, take the mean value W. With s = kappa^(1/2) this is the doubling map of the
                hierarchical magnet.
shift_identity  s * (2 T(f, f')) = derivative of T(f, f)
tilt_identity   2 T(f, X f) = 2 s (X T(f, f) + derivative of T(f, f));  the last T has one term less in its sum, which is
                exactly what the identity needs
W_complete      if the degree of g is below 2 N, one more term changes nothing: the sum is complete
If T(f, f) = f, these are the two eigenvalue equations of the paper, with the eigenvalues 1/s and 2 s.

WHAT LEAN DOES NOT CHECK
- The step from polynomials to the function of the fixed point, which is an infinite series. It is in Section 3 of the paper.
- Theorems 1, 2, 3 and 5, and all numbers. The numbers come from the programs in the folder programs. Lean has not checked
  these programs.

WHAT A READER HAS TO CHECK
Lean checks the proof. Whether the statements say what the paper claims, a person has to check. For this, read the definitions
W and T and the statements of the three theorems.

Made with Claude, an AI model by Anthropic, on 28 December 2026.
