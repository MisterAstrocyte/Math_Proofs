THE LEAN PROOF THAT BELONGS TO THE PAPER
"With free bonds, the Ising magnet in space is as hard as the permanent"

Gadget.lean          221 lines. The local part of the proof: the triangle, its chains for every length, one vertex.
                     It imports only Mathlib (five modules).
lakefile.toml, lean-toolchain   say which versions are used: Lean 4.33.0, Mathlib v4.33.0.
lean_out.txt         what Lean printed: the axioms behind each theorem.

HOW TO CHECK IT
1. Install Lean: https://lean-lang.org/install
2. Open a terminal in this folder.
3. lake exe cache get        (downloads the finished files of Mathlib)
4. lake build                (about one minute after the cache)
   The last lines list the axioms behind the theorems. They have to be
   propext, Classical.choice, Quot.sound and nothing else.
5. lake env leanchecker Gadget
   This passes the finished proof to the kernel of Lean once more. No output means: accepted.

THE THEOREMS OF Gadget.lean       (R any commutative ring, F any field; p = 1 - a1^2 a2^2, q = a2 (1 - a1^2), r = a1 (1 - a2^2))
tri         the triangle: inner bonds 13, 23, 12 with weights a1, a2, b; outer bits b1 b2 b3 at the corners
tri_values  Lemma 2: with b = -(a1 a2) the values at 000, 011, 101, 110 are p, q, r, 0, and 0 at the odd patterns
chain       a chain, given by the list of its arc bits (head = last triangle) and the bit of its last outer bond;
            every carry bond has the weight gamma
chain_none          Lemma 3: no arc: p^n for last bit 0, and 0 for last bit 1
chain_false_of_mem  Lemma 3: an arc and last bit 0 give 0
chain_closed        Lemma 3: one arc with i triangles after it and k before it: (gamma r)^i q p^k for last bit 1, 0 for 0
chain_two           Lemma 3: two or more arcs give 0
chain_tuned         with gamma = p / r (r != 0) the weight is q p^(i+k), whatever the place of the arc
join_tuned          (q p^(m-1))^2 (p^2 / q^2) = (p^m)^2   (q != 0, m >= 1)
vertex              the two chains of a vertex and the join bond of weight zeta, summed over the bit of the join
vertex_none, vertex_one        Lemma 4: no arcs, or one arc out and one arc in: p^(2m) (tuned constants)
vertex_mismatch, vertex_two    Lemma 4: all other cases give 0
half_values         p = 15/16, q = r = 3/8, -1/4, gamma = 5/2, zeta = 25/4 for a1 = a2 = 1/2 over the rationals

WHAT LEAN DOES NOT CHECK
- That EG of a network is the sum over the bits of the outer bonds of the products of the inner sums of its groups.
- Lemma 1 (zero bonds and paths), Lemma 5 (the graph gives p^(2m^2) perm(I + Y)), Lemma 6 (the exact projection),
  Lemma 7 (the wiring in two layers), Lemma 8 (membership in VNP), and Theorems 1 and 2.
  These have written proofs in the paper and exact checks for small m in programs/check.py.

WHAT A READER HAS TO CHECK
Lean checks the proof. Whether the statements say what the paper claims, a person has to check. For this, read the
definitions wt, tri, p, q, r, chain, vertex at the top of Gadget.lean and the statements of the theorems above.

Made with Claude, an AI model by Anthropic, on 28 December 2026.
