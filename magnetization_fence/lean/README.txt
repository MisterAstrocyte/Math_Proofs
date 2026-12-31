THE LEAN PROOF THAT BELONGS TO THE PAPER
"A closed fence for the magnetization of the Ising magnet in space"

Exits.lean      261 lines. Lemma 4 of the paper: every finite set of atoms has at least a exits, from the critical temperature on.
WarmTest.lean   883 lines. Lemma 3 and inequality (20): the finite test from the warm side. These are the first four sections of the file
                CriticalTemperature.lean of the paper "A polynomial-time algorithm for the critical temperature of the
                three-dimensional Ising model", with a new head. Exits.lean needs this file.
lakefile.toml, lean-toolchain   say which versions are used: Lean 4.33.0, Mathlib v4.33.0.

HOW TO CHECK IT
1. Install Lean: https://lean-lang.org/install
2. Open a terminal in this folder.
3. lake exe cache get        (downloads the finished files of Mathlib)
4. lake build                (about one minute)
   The last line lists the axioms behind the theorem. They have to be
   propext, Classical.choice, Quot.sound and nothing else.
5. lake env leanchecker Exits
   This passes the finished proof to the kernel of Lean once more. No output means: accepted. Always give the name of a
   file; without a name the program may go through all of Mathlib, which takes hours.

THE THEOREMS OF Exits.lean          (t = tanh K; G t (bonds S) a w is the correlation of the spins at a and w in the magnet on S alone)
test_turn       the finite test looks the same from every atom and for every missing bond at it
no_test         if the sums of the correlations are not bounded at t, no block passes the test
le_nb           two neighbours in a finite piece have a correlation of at least t
exits_ge        let 0 < t < 1. Suppose that the sums over z of <s_a s_z>_A, for all finite sets A and all a in A, have no common bound, and
                that no two neighbours in any finite set have a correlation above g, with g <= 1. Then for every finite set S, every a in S and
                every t' with t <= t' <= 1 the exits of S, seen from a, are at least (1 - t g) / (t (1 - t)) at t'.

WHAT LEAN DOES NOT CHECK
- That the sums of the correlations have no common bound at the critical temperature. The paper gives the reason in Section 5.
- Proposition 2 (the differential inequality, after Duminil-Copin and Tassion), the limit of large magnets, and with them Theorem 1.
- Theorems 5, 6 and 8, Corollary 7 and Lemma 9.
- All numbers. They come from the programs in the folder programs.

WHAT A READER HAS TO CHECK
Lean checks the proof. Whether the statement says what the paper claims, a person has to check. For this, read the definitions sp, bd, S and G
(section 1) and Zd, step, Nb and bonds (section 4) in WarmTest.lean, the definitions out and exitSum in Exits.lean, and the statement of exits_ge.

Made with Claude, an AI model by Anthropic, on 28 December 2026.
