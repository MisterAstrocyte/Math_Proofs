THE LEAN PROOF THAT BELONGS TO THE PAPER
"Lee and Yang's theorem for a strongly coupled SO(k) gauge theory with one Majorana fermion"

Twin.lean       3,083 lines. The equality of the Ising model and the gauge theory, for an abstract
                average over matrices with determinant one. It needs only Lean, no library.
TwinHaar.lean   902 lines. The group SO(k) with Haar's measure, and real couplings.
                It needs Twin.lean and the library Mathlib.
LeeYang.lean    363 lines. New with this paper: the theorem of Lee and Yang for the magnet, the
                extra atom as a field, and the theorem on the zeros of the gauge theory.
                It needs the other two files.
lakefile.toml, lean-toolchain   say which versions are used: Lean 4.33.0, Mathlib v4.33.0.

HOW TO CHECK IT
1. Install Lean: https://lean-lang.org/install
2. Open a terminal in this folder.
3. lake exe cache get        (downloads the finished files of Mathlib)
4. lake build                (a few minutes; Lean checks all three files)
   The last lines list the axioms behind the theorems. They have to be
   propext, Classical.choice, Quot.sound and nothing else.
5. lake env leanchecker Twin TwinHaar LeeYang
   This passes the finished proofs to the kernel of Lean once more. No output means: accepted.

WHAT A READER HAS TO CHECK
Lean checks the proofs. Whether the statements say what the paper claims, a person has to check.
For this, read the definitions "inField" and "Zfield" in LeeYang.lean, the definitions that are
listed at the top of TwinHaar.lean, and the statements of the theorems. Table 1 of the paper says
which statement has which name. The theorem of the paper is "gauge_lee_yang".

Made with Claude, an AI model by Anthropic, on 27 December 2026.
