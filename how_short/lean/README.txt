THE LEAN PROOF THAT BELONGS TO THE PAPER
"How short can the critical magnet be written? Compression and the three-dimensional Ising model"

Luck.lean            158 lines. The theorems of this paper that Lean has checked.
lakefile.toml, lean-toolchain   say which versions are used: Lean 4.33.0, Mathlib v4.33.0.

HOW TO CHECK IT
1. Install Lean: https://lean-lang.org/install
2. Open a terminal in this folder.
3. lake exe cache get        (downloads the finished files of Mathlib)
4. lake build                (less than a minute)
   The last lines list the axioms behind the theorems. They have to be
   propext, Classical.choice, Quot.sound and nothing else.

THE THEOREMS
card_words     fewer than 2^(m+1) words of zeros and ones have at most m letters
no_universal   every method of compression without loss leaves some file of n bits at n bits or more
luck           draw a number evenly from [0,1] and let it be known up to a window of the width 2^(-b); the chance that some
               formula with at most b - k - 1 bits lies in the window is at most 2^(-k), for every language of formulas
tangent        the entropy f(K) - K f'(K) of a convex free energy lies between two secants

NOT CHECKED BY LEAN
the program tc.py and Theorem 2, the corollary on Kolmogorov complexity, Shannon's theorem, and all numbers
