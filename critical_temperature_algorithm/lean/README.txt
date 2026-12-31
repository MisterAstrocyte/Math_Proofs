Two finite tests for the critical temperature of the three-dimensional magnet - the Lean proof
=============================================================================================

This belongs to the paper "A polynomial-time algorithm for the critical temperature of the three-dimensional Ising model"
by Viet Dang, Dresden, Germany, version of 27 December 2026, 21:11. The beginning of CriticalTemperature.lean says what is proved.

  CriticalTemperature.lean       the whole proof
  lakefile.toml, lean-toolchain  tell Lean which versions to use: Lean 4.33.0 and Mathlib v4.33.0

What Lean has checked
---------------------
  finite_test_corr      one finite block that passes the test bounds the sum of all correlations of an atom in every finite piece of the lattice
                        (warm side, Theorem 4 of the paper without the converse, for every dimension and every shape of the block)
  cubic_lattice         the cube of eight atoms passes the test: the cubic lattice is not magnetic for K <= 0.2045
  infrared              the infrared bound with the correlation of the two spins of each bond, for every magnet with mirrors
  torus_infrared_exp    the same for the torus in every dimension (cold side, Proposition 5 of the paper)

Not checked by Lean: the statements about the infinite lattice that rest on theorems from the literature (Theorems 1, 2 and 3 and
Proposition 11 of the paper), and the two simulations.

How to check it
---------------
1. Install Lean with its version manager elan (https://lean-lang.org/install).
2. In this folder:   lake exe cache get        (downloads the ready-made library, several GB)
                     lake build
   Without the first command the library is built from its source, which takes hours.
3. At the end Lean prints on which axioms the theorems depend. Only the three usual ones should appear:
   propext, Classical.choice, Quot.sound.

The file takes about one minute and 3 GB of memory.
