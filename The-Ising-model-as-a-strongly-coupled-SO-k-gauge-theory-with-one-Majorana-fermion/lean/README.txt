THE LEAN PROOF THAT BELONGS TO THE PAPER
"The Ising model as a strongly coupled SO(k) gauge theory with one Majorana fermion:
an exact lattice duality, checked by a proof assistant"

Twin.lean       3,083 lines. The whole proof for an abstract average over matrices with
                determinant one. It needs only Lean, no library.
TwinHaar.lean   902 lines. The group SO(k) with Haar's measure, and real couplings.
                It needs Twin.lean and the library Mathlib.
lakefile.toml, lean-toolchain   say which versions are used: Lean 4.33.0, Mathlib v4.33.0.

HOW TO CHECK IT
1. Install Lean: https://lean-lang.org/install
2. Open a terminal in this folder.
3. lake exe cache get        (downloads the finished files of Mathlib)
4. lake build                (about a minute; Lean checks both files)
   The last lines list the axioms behind every theorem. They have to be
   propext, Classical.choice, Quot.sound and nothing else.
5. lake env leanchecker Twin TwinHaar
   This passes the finished proofs to the kernel of Lean once more. No output means: accepted.

Twin.lean can also be checked alone, without Mathlib:   lean Twin.lean

WHAT A READER HAS TO CHECK
Lean checks the proofs. Whether the statements say what the paper claims, a person has to check.
For this, read the definitions that are listed at the top of TwinHaar.lean, and the statements of
the theorems. Table 1 of the paper says which theorem has which name.

Made with Claude, an AI model by Anthropic, on 26 and 27 December 2026.
