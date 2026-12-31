THE LEAN PROOF THAT BELONGS TO THE PAPER
"How close can free fermions come to the three-dimensional Ising model?"

TwinBound.lean    392 lines. The matrices of a free model, a first limit for every number of bonds,
                  the limit for real weights, and three small networks on which no free model
                  counts all loops with +1.
SharpLimit.lean   383 lines. The sharp limit for every number of bonds, that it is reached on the
                  cubic lattice, and the sizes of the weights of the neighbour.
                  It needs TwinBound.lean.
lakefile.toml, lean-toolchain   say which versions are used: Lean 4.33.0, Mathlib v4.33.0.

HOW TO CHECK IT
1. Install Lean: https://lean-lang.org/install
2. Open a terminal in this folder.
3. lake exe cache get        (downloads the finished files of Mathlib)
4. lake build                (about a minute; Lean checks both files)
   The last lines list the axioms behind the theorems. They have to be
   propext, Classical.choice, Quot.sound and nothing else.
5. lake env leanchecker TwinBound SharpLimit
   This passes the finished proofs to the kernel of Lean once more. No output means: accepted.

WHAT A READER HAS TO CHECK
Lean checks the proofs. Whether the statements say what the paper claims, a person has to check.
For this, read the definitions "atoms" and "bonds" in TwinBound.lean, the definitions "limit",
"octa", "side", "stepBox", "bondBox", "four" and "six" in SharpLimit.lean, and the statements of the
theorems. Table 2 of the paper says which statement has which name.

Made with Claude, an AI model by Anthropic, on 27 December 2026.
