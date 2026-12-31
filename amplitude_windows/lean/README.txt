THE LEAN PROOF THAT BELONGS TO THE PAPER
"Limits for the universal amplitude ratios of the Ising magnet: the solvable magnets stand at the ends"

Windows.lean    636 lines. The theorems of this paper that Lean has checked.
Walls.lean      757 lines. Three inequalities between the partition functions of a ring without a wall, with a wall, and of
                the ring of double length, from the paper "The law of the walls in a long Ising magnet below the critical
                temperature". Windows.lean needs this file.
Covering.lean   713 lines. The definitions of networks, double covers, rings and boxes, from the paper "The finite-size
                correction of the Ising model counts its phases". Walls.lean needs this file.
lakefile.toml, lean-toolchain   say which versions are used: Lean 4.33.0, Mathlib v4.33.0.

HOW TO CHECK IT
1. Install Lean: https://lean-lang.org/install
2. Open a terminal in this folder.
3. lake exe cache get        (downloads the finished files of Mathlib)
4. lake build                (about two minutes)
   The last lines list the axioms behind the theorems. They have to be
   propext, Classical.choice, Quot.sound and nothing else.
5. lake env leanchecker Windows
   This passes the finished proof to the kernel of Lean once more. No output means: accepted. Always give the name of a
   file; without a name the program may go through all of Mathlib, which takes hours.

THE THEOREMS                                    (number in the paper)
share_window        s_F lies between 0 and 1 for every ring of layers, with the same strength K >= 0 of all bonds
share_bosons, share_fermions   s_F = 0 for free bosons and s_F = 1 for free fermions
film_lower, film_upper, film_tension            (1a) limits for the price of a wall in one ring, before the limit of large area
critical_film       (1b) the window for the two amplitudes of a critical film, if the four limits exist
hot_cold            (4) the last step: from the formula with the directions of the zeros to c+ <= c-
cold_side, cold_curvature      (5) from the tangent plane and from the second derivatives, both already written with the
                    amplitudes, to the two inequalities
lebowitz            (6) the inequality of Lebowitz, with the proof of Ellis and Monroe (four copies, turned)
ginibre_four        (6) a case of Ginibre's inequality
four_spins          (6) both together, for every finite network

WHAT LEAN DOES NOT CHECK
- Proposition 2: flat networks reach the upper end. It rests on the formula of Kac and Ward.
- Proposition 3: layers in which every atom sees all others reach the lower end.
- The main part of Theorem 4: Green's formula and the limits. hot_cold starts from the formula that comes out.
- That the limits in critical_film exist, and that the magnet has the amplitudes that Theorems 1b, 4 and 5 assume.
- Proposition 7 on long cold magnets.
- All numbers. They come from the programs in the folder programs.

WHAT A READER HAS TO CHECK
Lean checks the proof. Whether the statements say what the paper claims, a person has to check. For this, read the
definitions Net, sp, Z, ring in Covering.lean, signed, seam, Za in Walls.lean, lnC, lnA, num, mean, corr2, corr4 in
Windows.lean, and the statements of the theorems above.

The inequality of Lebowitz (1974) and the case of Ginibre's inequality (1970) are classical. The lower limit of the window
for films goes back to Shuyang Xu (preprint of 24 December 2026, doi:10.5281/zenodo.25602305).

Made with Claude, an AI model by Anthropic, on 27 December 2026.
