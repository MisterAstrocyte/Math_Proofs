THE LEAN PROOF THAT BELONGS TO THE PAPER
"From d to d+1 dimensions: when weakly joined Ising layers order"

Layers.lean         606 lines. It needs no other file of the author.
lean_out.txt        what Lean printed on 28 December 2026: the axioms behind the three theorems.
lakefile.toml, lean-toolchain   say which versions are used: Lean 4.33.0, Mathlib v4.33.0.

HOW TO CHECK IT
1. Install Lean: https://lean-lang.org/install
2. Open a terminal in this folder.
3. lake exe cache get        (downloads the finished files of Mathlib)
4. lake build                (less than a minute)
   The last lines list the axioms behind the theorems. They have to be
   propext, Classical.choice, Quot.sound and nothing else.
5. lake env leanchecker Layers
   This passes the finished proof to the kernel of Lean once more. No output means: accepted. Always give the name of the
   file; without a name the program may go through all of Mathlib, which takes hours.
   (Step 5 was not run for this package.)

THE THEOREMS          (for every finite network, with a coupling K e >= 0 of its own for every bond e)
leave        Lemma 5 of the paper, "leaving a piece": <s_a s_z> in the magnet E is at most <s_a s_z> in the piece F plus the sum over
             all bonds {x,y} of E outside of F, in both directions, of  J{x,y} <s_a s_x>_F <s_y s_z>_(E without {x,y}),  J = tanh K.
layers       The atoms are pairs (place, layer). In every layer alone the sum of the correlations with one atom is at most c. Every atom
             has at most D bonds to other layers, with J <= t on these bonds. If t (D c - 1) < 1, then in the whole network the sum
             of the correlations with one atom is at most  c (1 + D t c / (1 - t (D c - 1))).
layers_exp   The same in the usual form, with the weights exp(sum of K e s_x s_y) and t >= tanh K e.

WHAT LEAN DOES NOT CHECK
- Part (b) of Theorem 1 (films with the matrix M) and the step from finite networks to infinite lattices.
- Theorem 2 (order), Theorem 3 (the sharp law), Corollary 4 (exponents), Proposition 6 (infrared bound).
- All numbers. They come from the programs in the folder programs.

WHAT A READER HAS TO CHECK
Lean checks the proof. Whether the statements say what the paper claims, a person has to check. For this, read the
definitions sp, at', bd, SJ, G, inLayer and corr in Layers.lean and the statements of the theorems above.

The part of the file up to "leave" follows the author's paper on the critical temperature of 27 December 2026, where all
couplings were equal.

Made with Claude, an AI model by Anthropic, on 28 December 2026.
