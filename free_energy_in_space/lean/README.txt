THE LEAN PROOF THAT BELONGS TO THE PAPER
"The free energy of the Ising magnet in space: proved windows at every temperature, and zeros that reach the critical point"

FreeEnergy.lean     328 lines. The finite statements of this paper that Lean has checked.
Covering.lean       713 lines. The definitions of networks and spins, from the paper "The finite-size correction of the Ising
                    model counts its phases". FreeEnergy.lean needs this file.
lean_out.txt        what Lean prints: the axioms behind each theorem.
lakefile.toml, lean-toolchain   say which versions are used: Lean 4.33.0, Mathlib v4.33.0.

HOW TO CHECK IT
1. Install Lean: https://lean-lang.org/install
2. Open a terminal in this folder.
3. lake exe cache get        (downloads the finished files of Mathlib)
4. lake build                (a few minutes)
   The last lines list the axioms behind the theorems. They have to be
   propext, Classical.choice, Quot.sound and nothing else.
5. lake env leanchecker FreeEnergy
   This passes the finished proof to the kernel of Lean once more. No output means: accepted. Always give the name of a
   file; without a name the program may go through all of Mathlib, which takes hours.

THE THEOREMS OF FreeEnergy.lean          (for every finite network; t is any real number, the couplings are given by J = tanh K with 0 <= J <= 1)
griffiths_two'   Griffiths' second inequality for products of spins
GJ_mono          a correlation does not fall if bonds are added, also bonds of strength 1
tied             a bond of strength 1 counts only states in which its two spins are equal; so it fixes an atom to another one
one_step         the sum over all states with one more atom is 2 (1 + t^2 (sum of three correlations)) times the sum without it
gain_window      the comparison of steps, formula (4) of the paper: this factor does not fall if bonds or ties are added
all_steps        many steps together
add_atom         the sum over the spin of the new atom, formula (3)
growth_upper, growth_lower   a positive test vector bounds the growth of the powers of a matrix with entries >= 0
chain_eq         a chain of bonds, summed over the spins inside, at every complex coupling
glue             Lemma 6: two copies of a network, joined by two chains, at every complex coupling
omitted          the value that the square of the correlation leaves out if the joined network has no zero

WHAT LEAN DOES NOT CHECK
- How the shifted pieces of the cubic lattice fit into each other, the count of the walls (6K/n), the limits of large magnets in
  Theorems 1 and 4, and Theorem 5.
- The theorems of Schottky and Montel, the theorem on slabs, and the proofs of Theorems 3 and 7 apart from Lemma 6.
- All numbers. They come from the programs in the folder programs.

WHAT A READER HAS TO CHECK
Lean checks the proof. Whether the statements say what the paper claims, a person has to check. For this, read the definitions
Net and sp in Covering.lean, the definitions cw, cZ, cY, chain, glued, SJ, GJ, gain and layer in FreeEnergy.lean, and the
statements of the theorems above.

Griffiths' inequalities (1967, general form by Kelly and Sherman 1968) are classical.

Made with Claude, an AI model by Anthropic, on 28 December 2026.
