THE LEAN PROOF THAT BELONGS TO THE PAPER
"The crystal on a thread: closer limits for the free energy of the Ising magnet in space"

Thread.lean         400 lines. Covers of crystals with fields, and the theorem about the thread for finite boxes.
Covering.lean       713 lines. The definitions of networks and spins and the double cover without fields, from the paper "The
                    finite-size correction of the Ising model counts its phases". Thread.lean needs this file.
lean_out.txt        what Lean prints: the axioms behind each theorem.
lakefile.toml, lean-toolchain   say which versions are used: Lean 4.33.0, Mathlib v4.33.0.

HOW TO CHECK IT
1. Install Lean: https://lean-lang.org/install
2. Open a terminal in this folder.
3. lake exe cache get        (downloads the finished files of Mathlib)
4. lake build                (a few minutes)
   The last lines list the axioms behind the theorems. They have to be
   propext, Classical.choice, Quot.sound and nothing else.
5. lake env leanchecker Thread
   This passes the finished proof to the kernel of Lean once more. No output means: accepted. Always give the name of a
   file; without a name the program may go through all of Mathlib, which takes hours.

THE THEOREMS OF Thread.lean          (strengths of the bonds K >= 0, fields h >= 0)
signs_lower_field   signs on the bonds lower the sum over all states, also with fields
liftF_le            the partition function of a double cover is at most the square of the partition function, also with fields
crystal_double      if the group of cells G' is mapped onto G two to one, the crystal over G' is a double cover of the crystal over G
crystal_tower       if G' is mapped onto G and has 2^k times as many elements, then Z(G') <= Z(G)^(2^k)
crystal_perCell     so ln Z / (number of cells) does not grow when one goes to such a cover
thread_le           formula (3) of the paper, in every dimension d: the box with 2^(j+k) atoms along each side has at most the free
                    energy per atom of the closed thread with 2^j atoms, if one of the d whole numbers is odd

WHAT LEAN DOES NOT CHECK
- The limits k -> infinity and N -> infinity in the proof of Theorem 1(a), parts (b) and (c) with the error 6K/n.
- The lower limits of Section 5, apart from the inequality for covers with fields.
- All numbers. They come from the programs in the folder programs.

WHAT A READER HAS TO CHECK
Lean checks the proof. Whether the statements say what the paper claims, a person has to check. For this, read the definitions
Net, sp, Z and lift in Covering.lean, the definitions ZF, Plan, crystal, Zcr, simple, cubeZ and threadZ in Thread.lean, and the
statements of the theorems above.

The inequality for covers without fields is a special case of a theorem of N. Ruozzi (2012).

Made with Claude, an AI model by Anthropic, on 28 December 2026.
