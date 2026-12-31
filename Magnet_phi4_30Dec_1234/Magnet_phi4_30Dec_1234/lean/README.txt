One critical behaviour for all phi^4 magnets: the Lean files
Dang Van Viet, Dresden, Germany, viet.dang.de@gmail.com. Files of 29 December 2026, 23:30; they belong to the paper of 30 December 2026.

AllMagnets.lean     the new part of the proof. It begins with the definitions for atoms with any law, and it ends with the theorems
                    Dyson.one_critical_behaviour, Dyson.densities and Dyson.phi_four. It imports ManyMagnets.lean and Mathlib (Lean 4.33.0).
ManyMagnets.lean    sections 1 to 50: the proof of 28 December 2026, 21:15, unchanged.
Challenge.lean      the short trusted part: the definitions and the statements, with `sorry`.
ChallengeBase.lean  the first definitions (finite lists of spins), which Challenge.lean uses; they are the first section of ManyMagnets.lean.
Solution.lean       only imports AllMagnets.lean (needed by the tool Comparator).
comparator.json     the names of the theorems and of the permitted axioms, for Comparator.
DEVIATIONS.md       where the Lean statements differ in form from the paper.
build.log, comparator.log, leanchecker.log   the logs of the checks below.
lakefile.toml, lean-toolchain   a Lake project for these files (Lean 4.33.0, Mathlib v4.33.0).

Checks that were run on 29 December 2026
  1. Lean's build of AllMagnets.lean (4 min 47 s) without errors. Axioms: propext, Classical.choice, Quot.sound.
  2. Lean's second checker: leanchecker AllMagnets (82 s) and leanchecker ManyMagnets (157 s): passed.
  3. Comparator with the independent kernel nanoda and Lean's own kernel (747 s): passed ("Your solution is okay!"). The three theorems are
     exactly the ones stated in Challenge.lean. Comparator's sandbox (landrun) could not be installed here; it was replaced by a short script
     that calls the programs directly. The sandbox only protects against foreign files; it does not change what is checked.
No expert has reviewed the statements or the proof so far.
