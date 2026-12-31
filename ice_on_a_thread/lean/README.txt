THE LEAN PROOF THAT BELONGS TO THE PAPER
"Ice on a thread: upper limits for the disorder of ice"

IceThread.lean      910 lines. It needs only Mathlib.
lean_out.txt        what Lean prints: the axioms behind each theorem.
lakefile.toml, lean-toolchain   say which versions are used: Lean 4.33.0, Mathlib v4.33.0.

HOW TO CHECK IT
1. Install Lean: https://lean-lang.org/install
2. Open a terminal in this folder.
3. lake exe cache get        (downloads the finished files of Mathlib)
4. lake build                (a few minutes)
   The last lines list the axioms behind the theorems. They have to be
   propext, Classical.choice, Quot.sound and nothing else.
5. lake env leanchecker IceThread
   This passes the finished proof to the kernel of Lean once more. No output means: accepted. Always give the name of a
   file; without a name the program may go through all of Mathlib, which takes hours.

THE THEOREMS          (a state chooses bonds, with a prescribed number of chosen bonds at every atom; for ice this number is 2)
lift_le             a cover with two sheets has at most the square of the number of states, for every network of black and white atoms
crystal_double      if the group of cells G' is mapped onto G two to one, the crystal over G' is such a cover of the crystal over G
crystal_tower       if G' is mapped onto G and has 2^k times as many elements, then states(G') <= states(G)^(2^k)
box_le_thread       in every dimension d: the closed box with 2^(j+k) cells along each side has at most states(thread)^(2^((j+k)d-j)) states,
                    where the closed thread has 2^j cells, if one of the d whole numbers is odd
four_bonds          in both ice crystals every oxygen has four bonds
ice_le              formula (2) of the paper: the theorem for cubic ice and for ordinary ice

WHAT LEAN DOES NOT CHECK
- The limits of endless crystals and threads, and the largest eigenvalue (Section 3 of the paper).
- All numbers. They come from the programs in the folder programs, which test them in whole numbers.
- The law of Section 5, which is measured and not proved.

WHAT A READER HAS TO CHECK
Lean checks the proof. Whether the statements say what the paper claims, a person has to check. For this, read the definitions
Net, count, lift, Plan, crystal, states, box, thread, cubicIce, cubicStep, hexIce, hexStep and the statements of the theorems above.

The inequality for covers with two sheets is a theorem of P. Csikvari and A. Imolay (2020). The proof here was written for this file.

Made with Claude, an AI model by Anthropic, on 28 December 2026.
