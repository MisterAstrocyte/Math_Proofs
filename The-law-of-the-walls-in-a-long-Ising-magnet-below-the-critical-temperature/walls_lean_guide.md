# Guide to the Lean proof for "The law of the walls in a long Ising magnet below the critical temperature"

*This guide was written by Claude, an AI model by Anthropic.*

**In short.** Lean is a program that checks proofs step by step. It accepted both files, `Covering.lean` and `Walls.lean`, and the proofs have no gaps. Lean has checked the three inequalities of Theorem 2 and the central calculation in two steps of the proof of Theorem 1. It has **not** checked Theorem 1 itself (see part 3).

## 1. How to run it

1. Install Lean: https://lean-lang.org/install
2. Unpack `walls_lean_2026-12-27_2047.zip` and open a terminal in the folder `walls_lean`.
3. `lake exe cache get` downloads Mathlib, the large library of checked mathematics that the files need. It needs a few gigabytes, only the first time.
4. `lake build` checks both files in about one minute. At the end it must say `Build completed successfully`.
5. If you like: `lake env leanchecker Covering` and `lake env leanchecker Walls`. They send the finished proofs once more through the *kernel*, the small core of Lean that decides what is correct. No output means: accepted. Always write the name of a file. Without a name the program may go through all of Mathlib, and that takes hours.

The folder chooses the right versions itself: Lean 4.33.0 and Mathlib v4.33.0.

## 2. What Lean has checked

A *network* has atoms with spins +1 or −1, and bonds with strengths K ≥ 0. **Z** adds up the weights of all its states. **Z⁻** is the same sum with a minus sign on some bonds, which can force a wall. The *double cover* has two copies of the network, and each bond with a minus sign goes from one copy to the other. Its sum is **Z′**, or **Z′⁻** if it has a wall itself. The *levels* are the eigenvalues of the *transfer matrix*, the table of the weights of two neighbouring layers.

| Paper | Lean (line in `Walls.lean`) | In plain words |
|---|---|---|
| Theorem 2, formula (1): Z′⁻ ≤ Z Z⁻ | `cover_wall_le` (146), `cover_any_wall_le` (638) | The sum of the double cover with a wall is at most this product: the sum of the network without a wall times its sum with a wall. It does not matter which of the two copies of a bond gets the minus sign. |
| (1): Z Z⁻ ≤ Z′ | `wall_le_cover` (326) | The same product is at most the sum of the double cover without a wall. |
| (1): Z′ ≤ ½(Z² + (Z⁻)²) | `cover_le_squares` (93) | Twice the sum of the double cover is at most Z² plus (Z⁻)². |
| Theorem 2, second sentence | `ring_wall` (431), `ring_two_walls` (436), `ring_squares` (441), `rings_any` (701) | The same three facts for a ring of n layers and the ring of 2n layers. In `rings_any` every bond may have its own strength. |
| Section 2, remark (i): X(G′) ≤ (Z/Z⁻) X(G) | `ring_chi` (446) | X is the mean of (sum of all spins)², divided by the number of atoms. If a ring is made twice as long, X grows at most by the factor Z/Z⁻. |
| Section 3, proof of Proposition 3, end of Step 2 | `two_levels` (483), `two_levels_unique` (734) | Take finitely many numbers u ≥ 0, one of them 1. Their L-th powers add up to 2, and so do their 2L-th powers, up to an error δ < 1. Then one more number has an L-th power of at least 1 − 2δ. The L-th powers of all others add up to at most 3δ. If δ < 1/5, there is only one such number. |
| Section 4, formula (8), first half | `wall_rate` (536), `wall_rate_down` (714) | The chance that a wall from up to down (or from down to up) begins at a given layer of an endless tube is at most (1 − u)/(4r²). Here u is the second level divided by the highest one. A layer is settled (clearly up or clearly down) from r = 1 − δ_L on. |

The first three hold for every finite network, all strengths K ≥ 0 and all signs. From this table, the proof of Theorem 1 uses only `ring_two_walls`, `two_levels` and `wall_rate`.

## 3. What Lean has not checked

**Small steps between Lean and the text of the paper**

- The paper defines Z for rings with the transfer matrix. Lean adds up all states of the ring directly. That both are equal is well known, but it is not in the files.
- `two_levels` and `wall_rate` speak only about lists of numbers. Lean does not prove that the tube fulfils their conditions, or that the left side of `wall_rate` is the number w of the paper.
- `wall_rate` has 1 − u where (8) has a. This is enough, because 1 − u ≤ a.
- The letter W belongs to two *neighbouring* layers in `wall_rate`, but to a layer and the next *settled* layer in the paper.

**The other steps.** No part of Theorem 1, (a) to (e), is checked as a whole. The bounds for a_L are not checked either. Numbers in square brackets are references of the paper.

| Not checked | It rests on |
|---|---|
| Sections 1 and 2: properties of the levels, rule (4), what remark (i) says about K_c, films (5) | standard theory of matrices; Theorem 2; [11, 12]; for (5) also an expected law |
| Section 3, Step 1: formula (6) for long boxes | Theorem 1(c) of the earlier paper [10], not published and not checked by Lean; a theorem on exponential decay [15–17]; inequalities for correlations [13, 14] |
| Step 2: the two sums are near 2; Proposition 3 (a), (b) | Step 1 and D(B) ≥ 0 from [10]. A large part of D(B) ≥ 0 is in `Covering.lean` (`correction_nonneg`). |
| Steps 3 and 4: the second level is odd; lower bound for a_L | short arguments of the paper; Step 3 starts from `ring_two_walls` |
| Steps 5 and 6: the magnetization | [18] and [13, 14] |
| Section 4: (7) and Theorem 1(a); (9) and 1(e); (10) and 1(b) | Proposition 3, (8) and the paper's own arguments |
| Lemma 4 and the second half of (8); (11) and Theorem 1(c), (d) | the paper's own arguments. Lean proves the first half of (8) in another way. Theorem 1(c) and (d) need the second half too. |

Most of Section 4 is the paper's own argument, and no human expert has checked it yet. The numbers in Section 5 come from other programs, not from Lean. And Lean cannot know whether a statement means what the paper means. To judge this, read the definitions `Net`, `sp`, `Z`, `lift`, `ring`, `box`, `W`, `chi` in `Covering.lean` and `signed`, `oneWall`, `seam`, `Za` in `Walls.lean`.

## 4. My own runs, 27 December 2026

- **First check:** a separate copy of Claude read paper and code and ran everything again. It found no error in the proofs, but some places where the paper said more than Lean had checked. Now `Walls.lean` has four more theorems for this (from line 607 on), and the paper of 27 December 2026, 20:47 says exactly what is checked and what is not. In the abstract it said that three inequalities are used for the two levels. Only the middle one is used.
- **Result:** `Covering.lean` (713 lines) was accepted in 26 seconds, `Walls.lean` (757 lines) in 25 seconds, with no errors and no warnings. `leanchecker` accepted both files too, in 6 seconds each. Versions: Lean 4.33.0, Mathlib v4.33.0.
- **`lake build`:** successful in 33 seconds. Mathlib was already on the computer, so I did not test the download in step 3. Lake warned that my copy of Mathlib "has local changes": build settings and display code, not mathematics.
- **Axioms** are basic rules that Lean accepts without proof. All theorems use only the three standard ones: `propext`, `Classical.choice`, `Quot.sound`.
- **Hidden gaps:** I searched for `sorry`, `axiom`, `admit`, `native_decide`, `unsafe`, `opaque`, `implemented_by`. No proof uses them. Only comments and the last lines, which print the axioms, contain such words.
- **Tests that are not part of the files:** In 480 comparisons with small rings, Lean's definition and the transfer matrix gave the same Z. For three tubes with 3 × 3 atoms per layer, the left side of `wall_rate` and the number w of the paper were equal to ten decimal places.
