THE LEAN PROOF THAT BELONGS TO THE PAPER
"In a field, the Ising magnet in space obeys no algebraic differential equation in the temperature"

Droplets.lean       204 lines. Volume and surface of finite sets of cells of the cubic lattice. It needs only Mathlib.
lean_out.txt        the axioms that Lean lists for the theorems
lakefile.toml, lean-toolchain   say which versions are used: Lean 4.33.0, Mathlib v4.33.0.

HOW TO CHECK IT
1. Install Lean: https://lean-lang.org/install
2. Open a terminal in this folder.
3. lake exe cache get        (downloads the finished files of Mathlib)
4. lake build                (less than a minute)
   The last lines list the axioms behind the theorems. They have to be
   propext, Classical.choice, Quot.sound and nothing else.
5. lake env leanchecker Droplets
   This passes the finished proof to the kernel of Lean once more. No output means: accepted. Always give the name of a
   file; without a name the program may go through all of Mathlib, which takes hours.

THE THEOREMS OF Droplets.lean      (A is any finite set of cells of Z^3)
k A                 half the surface of A, defined as 3 |A| minus the number of pairs of neighbouring cells in A
shadows_le_k        the three shadows of A have together at most k A squares
loomis_whitney      |A|^2 is at most the product of the three shadows   (inequality of Loomis and Whitney, 1949)
volume_surface      27 |A|^2 <= (k A)^3
volume_le_cube      if k A <= 3 m^2, then |A| <= m^3
cube_sharp          the cube of side m >= 1 has m^3 cells and k = 3 m^2
several_droplets    if finitely many sets have together the half-surface 3 m^2 and A_c has the largest one, then
                    m (3 m^2 - k A_c) <= 6 (m^3 - sum of the volumes)            (first inequality of Lemma 6)

WHAT LEAN DOES NOT CHECK
Everything else: Lemma 4 (layers), Proposition 5 (corners), Lemma 7 (the main lemma), Proposition 8, Lemma 9 (differential
equations) and Theorems 1, 2 and 3. For these there are only the proofs in the paper.

WHAT A READER HAS TO CHECK
Lean checks the proof. Whether the statements say what the paper claims, a person has to check. For this, read the
definitions pairs1, pairs2, pairs3, k and shadow1, shadow2, shadow3 at the beginning of the file and the statements above.

Made with Claude, an AI model by Anthropic, on 28 December 2026.
