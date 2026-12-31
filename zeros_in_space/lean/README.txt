THE LEAN PROOF THAT BELONGS TO THE PAPER
"Where the Lee-Yang zeros of the Ising magnet in space lie: exact sums, proved windows, and every zero at low temperature"

Weights.lean         222 lines. The core of Lemma 6 of the paper, for every finite network.
CircleTheorem.lean   245 lines. The circle theorem of Lee and Yang for finite networks, with Asano's contraction. From an
                     earlier paper of the same author. Weights.lean needs it.
lakefile.toml, lean-toolchain   say which versions are used: Lean 4.33.0, Mathlib v4.33.0.
lean_out.txt         what Lean prints for Weights.lean: the axioms behind the four theorems.

HOW TO CHECK IT
1. Install Lean: https://lean-lang.org/install
2. Open a terminal in this folder.
3. lake exe cache get        (downloads the finished files of Mathlib)
4. lake build
   The last lines list the axioms behind the theorems. They have to be
   propext, Classical.choice, Quot.sound and nothing else.

THE SETTING
A finite network has atoms v and bonds e. Two unequal spins at the ends of a bond e cost the factor u e in [0,1] (in the magnet
exp(-2K)). All spins outside the network are fixed. An atom v that differs from them costs the factor w v in [0,1] (in the
magnet u to the number of bonds that leave the network at v). Every spin down has the factor z = exp(-2h), a complex number.
  plus z    the partition function if all spins outside point up
  minus z   the partition function if all spins outside point down

THE THEOREMS OF Weights.lean
plus_ne_zero    plus z is not zero for |z| < 1
minus_eq        minus z = z^n * plus (1/z) for z not zero, n = number of atoms
weight_le       |minus z| <= |plus z| for |z| <= 1
weight_circle   |minus z| = |plus z| for |z| = 1

WHAT LEAN DOES NOT CHECK
- The geometry of the contours, the number of contours (Lemma 7), the convergence of the expansion (Lemma 8).
- Theorems 1, 2 and 3 of the paper. They are proved on paper.
- All numbers. They come from the programs in the folder programs.

WHAT A READER HAS TO CHECK
Lean checks the proof. Whether the statements say what the paper claims, a person has to check. For this, read the definitions
bonds, plus and minus and the statements of the four theorems in Weights.lean.

The circle theorem (Lee and Yang 1952) is classical.

Made with Claude, an AI model by Anthropic, on 28 December 2026.
