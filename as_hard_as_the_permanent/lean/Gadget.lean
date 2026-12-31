import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The triangle gadget and its chains

Lean part of the paper "With free bonds, the Ising magnet in space is as hard as the permanent" (V. Dang, 28 December 2026).

* `tri a1 a2 b b1 b2 b3` is the triangle of the paper: corners 1, 2, 3, inner edges 13, 23, 12 with weights `a1`, `a2`, `b`, and one
  outer edge at each corner whose bit is `b1`, `b2`, `b3`. It is the sum, over the sets of inner edges in which the degree of corner
  `i` has the parity of `bi`, of the product of their weights.
* `tri_values` is Lemma 2 of the paper: with `b = -(a1*a2)` the values are `p, q, r, 0` at `000, 011, 101, 110` and `0` at the four
  inputs of odd parity.
* `chain` is the chain of triangles of the paper, given by the list of its arc bits (the head is the LAST triangle) and the bit of
  its last outer edge. Each inner carry edge has the weight `γ`.
* `chain_none`, `chain_false_of_mem`, `chain_one`, `chain_closed`: Lemma 3 of the paper, for chains of every length:
  no arc: `p^m` (last bit 0) and `0` (last bit 1); exactly one arc, with `i` triangles after it and `k` before it:
  `(γ r)^i q p^k` (last bit 1) and `0` (last bit 0); two or more arcs: `0`.
* `chain_tuned`, `join_tuned`: with `γ = p/r` the weight of one arc does not depend on its place, and with `ζ = p^2/q^2` a vertex
  with an arc in and an arc out weighs as much as a vertex without arcs.
* `half_values`: the numbers of the paper, `p = 15/16`, `q = r = 3/8`, `γ = 5/2`, `ζ = 25/4` for `a1 = a2 = 1/2`.
-/

namespace Gadget

variable {R : Type*} [CommRing R]

/-- weight of one edge: `w` if the edge is in the set, `1` if not -/
def wt (e : Bool) (w : R) : R := if e then w else 1

/-- the triangle; `e = (e13, e23, e12)` says which inner edges are in the set -/
def tri (a1 a2 b : R) (b1 b2 b3 : Bool) : R :=
  ∑ e : Bool × Bool × Bool,
    if (xor e.1 e.2.2 = b1) ∧ (xor e.2.1 e.2.2 = b2) ∧ (xor e.1 e.2.1 = b3) then
      wt e.1 a1 * wt e.2.1 a2 * wt e.2.2 b
    else 0

/-- the three numbers of the paper -/
def p (a1 a2 : R) : R := 1 - a1 ^ 2 * a2 ^ 2
def q (a1 a2 : R) : R := a2 * (1 - a1 ^ 2)
def r (a1 a2 : R) : R := a1 * (1 - a2 ^ 2)

/-- Lemma 2 of the paper. -/
theorem tri_values (a1 a2 : R) :
    tri a1 a2 (-(a1 * a2)) false false false = p a1 a2 ∧
    tri a1 a2 (-(a1 * a2)) false true true = q a1 a2 ∧
    tri a1 a2 (-(a1 * a2)) true false true = r a1 a2 ∧
    tri a1 a2 (-(a1 * a2)) true true false = 0 ∧
    tri a1 a2 (-(a1 * a2)) true false false = 0 ∧
    tri a1 a2 (-(a1 * a2)) false true false = 0 ∧
    tri a1 a2 (-(a1 * a2)) false false true = 0 ∧
    tri a1 a2 (-(a1 * a2)) true true true = 0 := by
  simp only [tri, p, q, r, wt, Fintype.sum_prod_type, Fintype.sum_bool]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring

/-- the chain; the list holds the arc bits, its head is the last triangle; `c` is the bit of the last outer edge -/
def chain (a1 a2 γ : R) : List Bool → Bool → R
  | [], c => if c then 0 else 1
  | a :: as, c => ∑ c' : Bool, chain a1 a2 γ as c' * wt c' γ * tri a1 a2 (-(a1 * a2)) c' a c

section
variable (a1 a2 γ : R)

lemma chain_ff (as : List Bool) : chain a1 a2 γ (false :: as) false = chain a1 a2 γ as false * p a1 a2 := by
  obtain ⟨h0, -, -, -, h4, -, -, -⟩ := tri_values a1 a2
  simp [chain, h0, h4, wt]

lemma chain_tf (as : List Bool) : chain a1 a2 γ (true :: as) false = 0 := by
  obtain ⟨-, -, -, h3, -, h5, -, -⟩ := tri_values a1 a2
  simp [chain, h3, h5]

lemma chain_ft (as : List Bool) : chain a1 a2 γ (false :: as) true = chain a1 a2 γ as true * γ * r a1 a2 := by
  obtain ⟨-, -, h2, -, -, -, h6, -⟩ := tri_values a1 a2
  simp [chain, h2, h6, wt]

lemma chain_tt (as : List Bool) : chain a1 a2 γ (true :: as) true = chain a1 a2 γ as false * q a1 a2 := by
  obtain ⟨-, h1, -, -, -, -, -, h7⟩ := tri_values a1 a2
  simp [chain, h1, h7, wt]

/-- Lemma 3, no arc -/
theorem chain_none (n : ℕ) :
    chain a1 a2 γ (List.replicate n false) false = p a1 a2 ^ n ∧
    chain a1 a2 γ (List.replicate n false) true = 0 := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    rw [List.replicate_succ, chain_ff, chain_ft, ih.1, ih.2]
    constructor
    · ring
    · ring

/-- Lemma 3: a chain whose last bit is 0 has weight 0 as soon as one arc is used -/
theorem chain_false_of_mem (as : List Bool) (h : true ∈ as) : chain a1 a2 γ as false = 0 := by
  induction as with
  | nil => simp at h
  | cons a as ih =>
    cases a with
    | true => exact chain_tf a1 a2 γ as
    | false =>
      rw [chain_ff]
      have : true ∈ as := by simpa using h
      rw [ih this, zero_mul]

/-- Lemma 3, one arc: `i` triangles after it (towards the end of the chain) -/
theorem chain_one (i : ℕ) (rest : List Bool) :
    chain a1 a2 γ (List.replicate i false ++ true :: rest) true =
      (γ * r a1 a2) ^ i * q a1 a2 * chain a1 a2 γ rest false ∧
    chain a1 a2 γ (List.replicate i false ++ true :: rest) false = 0 := by
  induction i with
  | zero => simp [chain_tt, chain_tf, mul_comm]
  | succ i ih =>
    rw [List.replicate_succ, List.cons_append, chain_ft, chain_ff, ih.1, ih.2]
    constructor
    · ring
    · ring

/-- Lemma 3 in closed form: exactly one arc, `i` triangles after it and `k` before it -/
theorem chain_closed (i k : ℕ) :
    chain a1 a2 γ (List.replicate i false ++ true :: List.replicate k false) true =
      (γ * r a1 a2) ^ i * q a1 a2 * p a1 a2 ^ k ∧
    chain a1 a2 γ (List.replicate i false ++ true :: List.replicate k false) false = 0 := by
  rw [(chain_one a1 a2 γ i _).1, (chain_none a1 a2 γ k).1]
  exact ⟨rfl, (chain_one a1 a2 γ i _).2⟩

/-- Lemma 3: two or more arcs give 0, whatever the last bit -/
theorem chain_two (i : ℕ) (rest : List Bool) (h : true ∈ rest) (c : Bool) :
    chain a1 a2 γ (List.replicate i false ++ true :: rest) c = 0 := by
  cases c with
  | false => exact (chain_one a1 a2 γ i rest).2
  | true => rw [(chain_one a1 a2 γ i rest).1, chain_false_of_mem a1 a2 γ rest h, mul_zero]
end

section field
variable {F : Type*} [Field F]

/-- with `γ = p/r` the weight of a chain with one arc does not depend on the place of the arc -/
theorem chain_tuned (a1 a2 : F) (hr : r a1 a2 ≠ 0) (i k : ℕ) :
    chain a1 a2 (p a1 a2 / r a1 a2) (List.replicate i false ++ true :: List.replicate k false) true =
      q a1 a2 * p a1 a2 ^ (i + k) := by
  rw [(chain_closed a1 a2 _ i k).1, div_mul_cancel₀ _ hr, pow_add]
  ring

/-- with `ζ = p^2/q^2`: two chains of length `m` with one arc each, times the join weight, weigh `p^(2m)`,
as much as two chains without arcs -/
theorem join_tuned (a1 a2 : F) (hq : q a1 a2 ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    (q a1 a2 * p a1 a2 ^ (m - 1)) ^ 2 * (p a1 a2 ^ 2 / q a1 a2 ^ 2) = (p a1 a2 ^ m) ^ 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  field_simp
  ring
end field


/-- one vertex of the paper (Lemma 4): its chain OUT (arc bits `u`), its chain IN (arc bits `w`) and the join edge of weight `ζ` between
their last outer edges, summed over the bit of the join edge -/
def vertex (a1 a2 γ ζ : R) (u w : List Bool) : R :=
  ∑ c : Bool, chain a1 a2 γ u c * chain a1 a2 γ w c * wt c ζ

section
variable (a1 a2 γ ζ : R)

/-- a vertex without arcs weighs `p^(2m)` -/
theorem vertex_none (m : ℕ) :
    vertex a1 a2 γ ζ (List.replicate m false) (List.replicate m false) = p a1 a2 ^ (2 * m) := by
  simp [vertex, (chain_none a1 a2 γ m).1, (chain_none a1 a2 γ m).2, wt]
  ring

/-- an arc out without an arc in (or the other way round) gives 0 -/
theorem vertex_mismatch (m : ℕ) (w : List Bool) (hw : true ∈ w) :
    vertex a1 a2 γ ζ (List.replicate m false) w = 0 ∧ vertex a1 a2 γ ζ w (List.replicate m false) = 0 := by
  simp [vertex, (chain_none a1 a2 γ m).2, chain_false_of_mem a1 a2 γ w hw]

/-- two arcs out (or in) give 0 -/
theorem vertex_two (i : ℕ) (rest w : List Bool) (h : true ∈ rest) :
    vertex a1 a2 γ ζ (List.replicate i false ++ true :: rest) w = 0 ∧
    vertex a1 a2 γ ζ w (List.replicate i false ++ true :: rest) = 0 := by
  simp [vertex, chain_two a1 a2 γ i rest h]
end

/-- with the tuned constants a vertex with one arc out and one arc in weighs `p^(2m)` too, wherever the arcs sit -/
theorem vertex_one {F : Type*} [Field F] (a1 a2 : F) (hq : q a1 a2 ≠ 0) (hr : r a1 a2 ≠ 0)
    (i k i' k' : ℕ) (h : i' + k' = i + k) :
    vertex a1 a2 (p a1 a2 / r a1 a2) (p a1 a2 ^ 2 / q a1 a2 ^ 2)
        (List.replicate i false ++ true :: List.replicate k false)
        (List.replicate i' false ++ true :: List.replicate k' false) =
      p a1 a2 ^ (2 * (i + k + 1)) := by
  simp only [vertex, Fintype.sum_bool, wt, if_true, Bool.false_eq_true, if_false,
    (chain_closed a1 a2 _ i k).2, (chain_closed a1 a2 _ i' k').2, zero_mul, add_zero]
  rw [chain_tuned a1 a2 hr i k, chain_tuned a1 a2 hr i' k', h]
  have := join_tuned a1 a2 hq (i + k + 1) (by omega)
  simp only [Nat.add_sub_cancel] at this
  rw [← pow_mul, mul_comm (i + k + 1) 2] at this
  rw [← this]
  ring

/-- the numbers of the paper -/
theorem half_values :
    p (1 / 2 : ℚ) (1 / 2) = 15 / 16 ∧ q (1 / 2 : ℚ) (1 / 2) = 3 / 8 ∧ r (1 / 2 : ℚ) (1 / 2) = 3 / 8 ∧
    -((1 / 2 : ℚ) * (1 / 2)) = -1 / 4 ∧
    p (1 / 2 : ℚ) (1 / 2) / r (1 / 2) (1 / 2) = 5 / 2 ∧
    p (1 / 2 : ℚ) (1 / 2) ^ 2 / q (1 / 2) (1 / 2) ^ 2 = 25 / 4 := by
  simp only [p, q, r]
  norm_num

end Gadget

#print axioms Gadget.tri_values
#print axioms Gadget.chain_none
#print axioms Gadget.chain_false_of_mem
#print axioms Gadget.chain_closed
#print axioms Gadget.chain_two
#print axioms Gadget.chain_tuned
#print axioms Gadget.join_tuned
#print axioms Gadget.vertex_none
#print axioms Gadget.vertex_mismatch
#print axioms Gadget.vertex_two
#print axioms Gadget.vertex_one
#print axioms Gadget.half_values
