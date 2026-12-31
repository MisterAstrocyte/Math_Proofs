/-
Solvable twins of a magnet: free fermions with one fermion per bond end.
For Lean 4 with Mathlib (checked with version 4.33.0 of both). 27 December 2026. Made with Claude, an AI model by Anthropic.

`T` = bond strength tanh K, `m x a b` = pair weight of the ends `a`, `b` at the atom `x` (complex, antisymmetric),
`J` = the matrix that joins the two ends of every bond (it keeps lengths).
The partition function is the Pfaffian of `sqrt T * M * sqrt T + J`, so a phase transition needs zeros of its determinant.

Part 1 (`free_twin_no_zero`): with pair weights of size at most one and at most `z` ends per atom, the determinant has no zero
  as long as `t ^ 2 * (z * (z - 1) / 2) < 1`, on every network, for real or complex bond strengths of size at most `t`.
Part 2 (`sign_twin_no_zero`): six ends and pair weights `+1`, `-1` in any cyclic order: no zero for `t < 2 - √3`.
Part 3 (`k33`, `k5`, `cubic_loops`): no pair weights at all give every loop the weight `+1` on `K₃,₃`, on `K₅` or on the cubic lattice.

Not in this file: that the partition function of the twin is this Pfaffian, that a transition needs zeros close to the real axis, the sharp limit
`t < 1 / (1 + 2 √2)` for six ends, and the theorem of Fröhlich, Simon and Spencer for the magnet itself. Those are proofs on paper or quoted.
-/
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix Finset ComplexConjugate

set_option linter.unusedSimpArgs false

noncomputable section

namespace FreeTwin

variable {ι : Type*} [Fintype ι]

/-- squared length of a complex vector -/
def sq (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

theorem sq_nonneg' (v : ι → ℂ) : 0 ≤ sq v := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sq_eq_zero {v : ι → ℂ} (h : sq v = 0) : v = 0 := by
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h i (Finset.mem_univ i)
  simpa using this

theorem mul_conj' (z : ℂ) : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem sq_cast (v : ι → ℂ) : ((sq v : ℝ) : ℂ) = ∑ i, v i * conj (v i) := by
  simp only [sq, Complex.ofReal_sum, mul_conj']

/-- Cauchy and Schwarz -/
theorem cs (r z : ι → ℂ) : ‖∑ j, r j * z j‖ ^ 2 ≤ sq r * sq z := by
  have h1 : ‖∑ j, r j * z j‖ ≤ ∑ j, ‖r j‖ * ‖z j‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => norm_mul _ _))
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- two vectors `v` and `conj u` that are orthogonal: the squared length of a combination -/
theorem sq_comb (α β : ℂ) (v u : ι → ℂ) (h : ∑ j, v j * u j = 0) :
    sq (fun j => α * v j + β * conj (u j)) = ‖α‖ ^ 2 * sq v + ‖β‖ ^ 2 * sq u := by
  have h' : ∑ j, conj (v j) * conj (u j) = 0 := by
    have := congrArg conj h
    simpa [map_sum] using this
  apply Complex.ofReal_injective
  rw [sq_cast]
  push_cast
  rw [sq_cast, sq_cast]
  have e : ∀ j, (α * v j + β * conj (u j)) * conj (α * v j + β * conj (u j)) =
      (α * conj α) * (v j * conj (v j)) + (β * conj β) * (u j * conj (u j)) +
      (α * conj β) * (v j * u j) + (β * conj α) * (conj (v j) * conj (u j)) := by
    intro j
    simp only [map_add, map_mul, Complex.conj_conj]
    ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, h, h', mul_zero, add_zero]
  rw [mul_conj' α, mul_conj' β]
  push_cast
  ring

/-- For an antisymmetric matrix the singular values come in pairs, so its norm is at most half of the sum of squares. -/
theorem pairs (M : ι → ι → ℂ) (hM : ∀ i j, M j i = -M i j) (v : ι → ℂ) :
    2 * sq (fun i => ∑ j, M i j * v j) ≤ (∑ i, sq (M i)) * sq v := by
  set u : ι → ℂ := fun i => ∑ j, M i j * v j with hu
  set b : ι → ℂ := fun i => ∑ j, M i j * conj (u j) with hb
  set S := sq v with hS
  set U := sq u with hU
  have S0 : 0 ≤ S := sq_nonneg' v
  have U0 : 0 ≤ U := sq_nonneg' u
  -- v and conj u are orthogonal
  have orth : ∑ j, v j * u j = 0 := by
    have e1 : ∑ j, v j * u j = ∑ j, ∑ k, v j * (M j k * v k) := by
      simp only [hu, Finset.mul_sum]
    have e2 : ∑ j, ∑ k, v j * (M j k * v k) = -∑ j, ∑ k, v j * (M j k * v k) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hM j k]; ring
    rw [e1]
    exact self_eq_neg.mp e2
  -- the row bound
  have row : ∀ i, U * ‖u i‖ ^ 2 + S * ‖b i‖ ^ 2 ≤ S * U * sq (M i) := by
    intro i
    set Q := U * ‖u i‖ ^ 2 + S * ‖b i‖ ^ 2 with hQ
    have Q0 : 0 ≤ Q := add_nonneg (mul_nonneg U0 (sq_nonneg _)) (mul_nonneg S0 (sq_nonneg _))
    have R0 : 0 ≤ sq (M i) := sq_nonneg' _
    have h1 : ∑ j, M i j * (((U : ℂ) * conj (u i)) * v j + ((S : ℂ) * conj (b i)) * conj (u j)) = ((Q : ℝ) : ℂ) := by
      have : ∀ j, M i j * (((U : ℂ) * conj (u i)) * v j + ((S : ℂ) * conj (b i)) * conj (u j)) =
          ((U : ℂ) * conj (u i)) * (M i j * v j) + ((S : ℂ) * conj (b i)) * (M i j * conj (u j)) := fun j => by ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      have eu : ∑ j, M i j * v j = u i := rfl
      have eb : ∑ j, M i j * conj (u j) = b i := rfl
      rw [eu, eb, hQ]
      push_cast
      have k1 := mul_conj' (u i)
      have k2 := mul_conj' (b i)
      push_cast at k1 k2
      linear_combination (U : ℂ) * k1 + (S : ℂ) * k2
    have h2 : sq (fun j => ((U : ℂ) * conj (u i)) * v j + ((S : ℂ) * conj (b i)) * conj (u j)) = S * U * Q := by
      rw [sq_comb _ _ _ _ orth]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg U0, abs_of_nonneg S0, RCLike.norm_conj, mul_pow]
      rw [← hS, ← hU, hQ]; ring
    have h3 := cs (M i) (fun j => ((U : ℂ) * conj (u i)) * v j + ((S : ℂ) * conj (b i)) * conj (u j))
    rw [h1, h2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg Q0] at h3
    rcases eq_or_lt_of_le Q0 with hz | hpos
    · rw [← hz]; exact mul_nonneg (mul_nonneg S0 U0) R0
    · have : Q * Q ≤ (S * U * sq (M i)) * Q := by nlinarith [h3]
      exact le_of_mul_le_mul_right this hpos
  -- sum over all rows
  have tot : U * U + S * sq b ≤ S * U * ∑ i, sq (M i) := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => row i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    exact h
  -- Cauchy and Schwarz for v and b
  have low : U ^ 2 ≤ S * sq b := by
    have e : ∑ i, v i * b i = -((U : ℝ) : ℂ) := by
      have e1 : ∑ i, v i * b i = ∑ i, ∑ j, v i * (M i j * conj (u j)) := by simp only [hb, Finset.mul_sum]
      rw [e1, Finset.sum_comm, hU, sq_cast, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e3 : ∑ i, v i * (M i j * conj (u j)) = -((∑ i, M j i * v i) * conj (u j)) := by
        rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hM j i]; ring
      rw [e3]
    have h := cs v b
    rwa [e, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg U0] at h
  rcases eq_or_lt_of_le U0 with hz | hpos
  · rw [← hz, mul_zero]
    exact mul_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg' _) S0
  · have : (2 * U) * U ≤ ((∑ i, sq (M i)) * S) * U := by nlinarith [tot, low]
    exact le_of_mul_le_mul_right this hpos

/-- A matrix that keeps lengths plus a matrix that shortens every vector has no zero determinant. -/
theorem det_ne_zero [DecidableEq ι] (A J : Matrix ι ι ℂ) (c : ℝ) (hc : c < 1) (hJ : ∀ v, sq (J *ᵥ v) = sq v)
    (hA : ∀ v, sq (A *ᵥ v) ≤ c * sq v) : (A + J).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have h1 : J *ᵥ v = -(A *ᵥ v) := by
    rw [Matrix.add_mulVec] at h0
    exact eq_neg_of_add_eq_zero_right h0
  have h2 : sq v = sq (A *ᵥ v) := by
    rw [← hJ v, h1]; simp [sq]
  have h3 := hA v
  have h4 : 0 < sq v := lt_of_le_of_ne (sq_nonneg' v) fun e => hv (sq_eq_zero e.symm)
  nlinarith

/-- The bonds: every end `i` is joined to the end `p i` with a phase `s i`. This matrix keeps lengths. -/
def bonds [DecidableEq ι] (p : Equiv.Perm ι) (s : ι → ℂ) : Matrix ι ι ℂ := fun i j => if j = p i then s i else 0

theorem bonds_keep [DecidableEq ι] (p : Equiv.Perm ι) (s : ι → ℂ) (hs : ∀ i, ‖s i‖ = 1) (v : ι → ℂ) :
    sq (bonds p s *ᵥ v) = sq v := by
  have e : ∀ i, (bonds p s *ᵥ v) i = s i * v (p i) := by
    intro i
    simp [bonds, Matrix.mulVec, dotProduct]
  simp only [sq, e, norm_mul, hs, one_mul]
  exact Equiv.sum_comp p fun i => ‖v i‖ ^ 2

variable {V : Type*} [Fintype V] [DecidableEq V] {z : ℕ}

/-- the atoms: pair weights `m x a b`, every end `i` with the square root `r i` of the strength of its bond -/
def atoms (m : V → Fin z → Fin z → ℂ) (r : V × Fin z → ℂ) : Matrix (V × Fin z) (V × Fin z) ℂ :=
  fun i j => if i.1 = j.1 then r i * m i.1 i.2 j.2 * r j else 0

theorem atoms_mulVec (m : V → Fin z → Fin z → ℂ) (r v : V × Fin z → ℂ) (x : V) (a : Fin z) :
    (atoms m r *ᵥ v) (x, a) = r (x, a) * ∑ b, m x a b * (r (x, b) * v (x, b)) := by
  simp only [atoms, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single x]
  · simp only [if_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  · intro y _ hy
    simp [Ne.symm hy]
  · intro h; exact absurd (Finset.mem_univ x) h

/-- if the pair weights of every atom lengthen squared lengths by at most `B`, the atoms with strengths up to `t` do so by at most `t ^ 2 * B` -/
theorem atoms_bound (m : V → Fin z → Fin z → ℂ) (B : ℝ) (hB : ∀ x (w : Fin z → ℂ), sq (fun a => ∑ b, m x a b * w b) ≤ B * sq w) (B0 : 0 ≤ B)
    (r : V × Fin z → ℂ) (t : ℝ) (hr : ∀ i, ‖r i‖ ^ 2 ≤ t) (t0 : 0 ≤ t) (v : V × Fin z → ℂ) : sq (atoms m r *ᵥ v) ≤ t ^ 2 * B * sq v := by
  have e1 : sq (atoms m r *ᵥ v) = ∑ x, ∑ a, ‖r (x, a)‖ ^ 2 * ‖∑ b, m x a b * (r (x, b) * v (x, b))‖ ^ 2 := by
    simp only [sq, Fintype.sum_prod_type, atoms_mulVec, norm_mul, mul_pow]
  have e2 : sq v = ∑ x, sq (fun b => v (x, b)) := by simp only [sq, Fintype.sum_prod_type]
  rw [e1, e2, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have h1 : ∑ a, ‖r (x, a)‖ ^ 2 * ‖∑ b, m x a b * (r (x, b) * v (x, b))‖ ^ 2 ≤ t * sq (fun a => ∑ b, m x a b * (r (x, b) * v (x, b))) := by
    simp only [sq, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hr _) (sq_nonneg _)
  have h2 := hB x fun b => r (x, b) * v (x, b)
  have h3 : sq (fun b => r (x, b) * v (x, b)) ≤ t * sq (fun b => v (x, b)) := by
    simp only [sq, Finset.mul_sum, norm_mul, mul_pow]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hr _) (sq_nonneg _)
  calc _ ≤ t * (B * (t * sq (fun b => v (x, b)))) :=
        h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 B0)) t0)
    _ = t ^ 2 * B * sq (fun b => v (x, b)) := by ring

/-- **No zero, complex weights.** Every network, at most `z` ends at every atom, pair weights of size at most one. -/
theorem free_twin_no_zero (m : V → Fin z → Fin z → ℂ) (hm : ∀ x a b, m x b a = -m x a b) (h1 : ∀ x a b, ‖m x a b‖ ≤ 1)
    (r : V × Fin z → ℂ) (t : ℝ) (hr : ∀ i, ‖r i‖ ^ 2 ≤ t) (t0 : 0 ≤ t) (ht : t ^ 2 * ((z : ℝ) * (z - 1) / 2) < 1)
    (p : Equiv.Perm (V × Fin z)) (s : V × Fin z → ℂ) (hs : ∀ i, ‖s i‖ = 1) : (atoms m r + bonds p s).det ≠ 0 := by
  have key : ∀ x (w : Fin z → ℂ), sq (fun a => ∑ b, m x a b * w b) ≤ ((z : ℝ) * (z - 1) / 2) * sq w := by
    intro x w
    have h2 := pairs (m x) (hm x) w
    have h3 : ∑ a, sq (m x a) ≤ (z : ℝ) * (z - 1) := by
      have h4 : ∀ a b, ‖m x a b‖ ^ 2 ≤ if a = b then 0 else 1 := by
        intro a b
        split_ifs with h
        · subst h
          have : m x a a = 0 := self_eq_neg.mp (hm x a a)
          simp [this]
        · exact pow_le_one₀ (norm_nonneg _) (h1 x a b)
      calc ∑ a, sq (m x a) ≤ ∑ a : Fin z, ∑ b : Fin z, (if a = b then (0 : ℝ) else 1) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h4 a b
        _ = (z : ℝ) * (z - 1) := by
            have : ∀ a : Fin z, ∑ b : Fin z, (if a = b then (0 : ℝ) else 1) = z - 1 := by
              intro a
              have e : ∀ b : Fin z, (if a = b then (0 : ℝ) else 1) = 1 - if a = b then 1 else 0 := by
                intro b; split_ifs <;> ring
              simp [e, Finset.sum_sub_distrib]
            simp [this]; ring
    have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg' w)
    linarith
  have z0 : 0 ≤ (z : ℝ) * (z - 1) / 2 := by
    rcases Nat.eq_zero_or_pos z with h | h
    · subst h; simp
    · have : (1 : ℝ) ≤ z := by exact_mod_cast h
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ z) (by linarith : (0 : ℝ) ≤ z - 1)
      linarith
  exact det_ne_zero _ _ _ ht (bonds_keep p s hs) (atoms_bound m _ key z0 r t hr t0)

/-- six neighbours: no zero as long as `15 t² < 1`, that is `t < 0.2581…` -/
theorem six_neighbours (m : V → Fin 6 → Fin 6 → ℂ) (hm : ∀ x a b, m x b a = -m x a b) (h1 : ∀ x a b, ‖m x a b‖ ≤ 1)
    (r : V × Fin 6 → ℂ) (t : ℝ) (hr : ∀ i, ‖r i‖ ^ 2 ≤ t) (t0 : 0 ≤ t) (ht : 15 * t ^ 2 < 1)
    (p : Equiv.Perm (V × Fin 6)) (s : V × Fin 6 → ℂ) (hs : ∀ i, ‖s i‖ = 1) : (atoms m r + bonds p s).det ≠ 0 := by
  refine free_twin_no_zero m hm h1 r t hr t0 ?_ p s hs
  norm_num
  linarith

/-! ### Signs -/

/-- the cyclic order: `+1` for `a < b`, `-1` for `a > b` -/
def order (a b : Fin 6) : ℝ := if a < b then 1 else if b < a then -1 else 0

theorem order_real (x : Fin 6 → ℝ) : ∑ a, (∑ b, order a b * x b) ^ 2 ≤ (7 + 4 * √3) * ∑ a, x a ^ 2 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  set s := √3 with hs
  have e : ∀ a : Fin 6, ∑ b, order a b * x b = ![x 1 + x 2 + x 3 + x 4 + x 5, -x 0 + x 2 + x 3 + x 4 + x 5, -x 0 - x 1 + x 3 + x 4 + x 5,
      -x 0 - x 1 - x 2 + x 4 + x 5, -x 0 - x 1 - x 2 - x 3 + x 5, -x 0 - x 1 - x 2 - x 3 - x 4] a := by
    intro a
    fin_cases a <;> simp [Fin.sum_univ_six, order] <;> ring
  simp only [e, Fin.sum_univ_six, Matrix.cons_val]
  have d1 : 0 ≤ 2 + 4 * s := by linarith
  have d2 : 0 ≤ (30 + 28 * s) / 11 := by linarith
  have d3 : 0 ≤ 24 / 11 + 56 * s / 33 := by linarith
  have d4 : 0 ≤ 1 + s := by linarith
  have q1 := mul_nonneg d1 (sq_nonneg (x 0 + (2 / 11 - 4 * s / 11) * x 1 + (1 / 11 - 2 * s / 11) * x 2 + (-1 / 11 + 2 * s / 11) * x 4 + (-2 / 11 + 4 * s / 11) * x 5))
  have q2 := mul_nonneg d2 (sq_nonneg (x 1 + (4 / 11 - 20 * s / 33) * x 2 + (5 / 11 - 14 * s / 33) * x 3 + (6 / 11 - 8 * s / 33) * x 4 + (7 / 11 - 2 * s / 33) * x 5))
  have q3 := mul_nonneg d3 (sq_nonneg (x 2 + (1 / 4 - 3 * s / 4) * x 3 + (1 / 4 - s / 4) * x 4 + (1 / 4 + s / 4) * x 5))
  have q4 := mul_nonneg d4 (sq_nonneg (x 3 - s * x 4 + x 5))
  have sum := add_nonneg (add_nonneg q1 q2) (add_nonneg q3 q4)
  rw [← sub_nonneg]
  refine le_of_le_of_eq sum ?_
  linear_combination -(-64*s*x 1^2/121 - 64*s*x 1*x 2/121 + 64*s*x 1*x 4/121 + 128*s*x 1*x 5/121 - 12784*s*x 2^2/11979 - 15680*s*x 2*x 3/11979 - 5792*s*x 2*x 4/11979 + 4096*s*x 2*x 5/11979 - 33845*s*x 3^2/23958 - 13895*s*x 3*x 4/11979 + 6055*s*x 3*x 5/11979 - 33251*s*x 4^2/23958 - 4691*s*x 4*x 5/11979 - 15437*s*x 5^2/23958 + 32*x 0*x 1/11 + 16*x 0*x 2/11 - 16*x 0*x 4/11 - 32*x 0*x 5/11 + 32*x 1^2/121 + 1216*x 1*x 2/363 + 784*x 1*x 3/363 + 32*x 1*x 4/33 - 80*x 1*x 5/363 + 248*x 2^2/1331 + 13300*x 2*x 3/3993 + 2724*x 2*x 4/1331 + 3044*x 2*x 5/3993 - 799*x 3^2/7986 + 12811*x 3*x 4/3993 + 3483*x 3*x 5/1331 - 919*x 4^2/2662 + 13619*x 4*x 5/3993 + 817*x 5^2/7986) * h3

theorem order_complex (w : Fin 6 → ℂ) : sq (fun a => ∑ b, (order a b : ℂ) * w b) ≤ (7 + 4 * √3) * sq w := by
  have n : ∀ c : ℂ, ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
    intro c; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hr := order_real fun b => (w b).re
  have hi := order_real fun b => (w b).im
  have er : ∀ a, (∑ b, (order a b : ℂ) * w b).re = ∑ b, order a b * (w b).re := by intro a; simp
  have ei : ∀ a, (∑ b, (order a b : ℂ) * w b).im = ∑ b, order a b * (w b).im := by intro a; simp
  simp only [sq, n, er, ei, Finset.sum_add_distrib, mul_add]
  exact add_le_add hr hi

/-- **No zero, signs.** Six ends at every atom, pair weights `+1` and `-1` from a cyclic order `o x` of the ends and phases `σ x a`:
no zero while `tanh K < 2 - √3`, that is `K < ln 3 / 4`. -/
theorem sign_twin_no_zero (o : V → Equiv.Perm (Fin 6)) (σ : V → Fin 6 → ℂ) (hσ : ∀ x a, ‖σ x a‖ = 1)
    (r : V × Fin 6 → ℂ) (t : ℝ) (hr : ∀ i, ‖r i‖ ^ 2 ≤ t) (t0 : 0 ≤ t) (ht : t < 2 - √3)
    (p : Equiv.Perm (V × Fin 6)) (s : V × Fin 6 → ℂ) (hs : ∀ i, ‖s i‖ = 1) :
    (atoms (fun x a b => σ x a * σ x b * (order (o x a) (o x b) : ℂ)) r + bonds p s).det ≠ 0 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have B0 : 0 ≤ 7 + 4 * √3 := by linarith
  have key : ∀ x (w : Fin 6 → ℂ), sq (fun a => ∑ b, σ x a * σ x b * (order (o x a) (o x b) : ℂ) * w b) ≤ (7 + 4 * √3) * sq w := by
    intro x w
    set w' : Fin 6 → ℂ := fun c => σ x ((o x).symm c) * w ((o x).symm c) with hw'
    have e1 : ∀ a, ∑ b, σ x a * σ x b * (order (o x a) (o x b) : ℂ) * w b = σ x a * ∑ c, (order (o x a) c : ℂ) * w' c := by
      intro a
      rw [← Equiv.sum_comp (o x) fun c => (order (o x a) c : ℂ) * w' c, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [hw', Equiv.symm_apply_apply]; ring
    have e2 : sq (fun a => ∑ b, σ x a * σ x b * (order (o x a) (o x b) : ℂ) * w b) = sq (fun c => ∑ d, (order c d : ℂ) * w' d) := by
      simp only [sq, e1, norm_mul, hσ, one_mul]
      exact Equiv.sum_comp (o x) fun c => ‖∑ d, (order c d : ℂ) * w' d‖ ^ 2
    have e3 : sq w' = sq w := by
      simp only [sq, hw', norm_mul, hσ, one_mul]
      exact Equiv.sum_comp (o x).symm fun c => ‖w c‖ ^ 2
    rw [e2, ← e3]
    exact order_complex w'
  have h1 : t ^ 2 * (7 + 4 * √3) < 1 := by
    have h2 : √3 < 2 := by nlinarith
    have h4 : t ^ 2 < (2 - √3) ^ 2 := by nlinarith
    have h5 : (2 - √3) ^ 2 * (7 + 4 * √3) = 1 := by nlinarith
    nlinarith
  exact det_ne_zero _ _ _ h1 (bonds_keep p s hs) (atoms_bound _ _ key B0 r t hr t0)

/-! ### Loops

A closed loop that visits every atom at most once gets the weight `(-1) ^ (n + 1) * ∏ (pair weights along the way) * ∏ (-1 for every bond walked
in its own direction)`. That is the coefficient of the loop in the Pfaffian. The magnet needs `+1` for every loop. -/

/-- bonds point from the smaller number to the larger one -/
def st {n : ℕ} (a b : Fin n) : ℂ := if a < b then -1 else 1

variable {n : ℕ}
def loop3 (w : Fin n → Fin n → Fin n → ℂ) (a b c : Fin n) : ℂ := st a b * st b c * st c a * (w a c b * w b a c * w c b a)
def loop4 (w : Fin n → Fin n → Fin n → ℂ) (a b c d : Fin n) : ℂ :=
  -(st a b * st b c * st c d * st d a * (w a d b * w b a c * w c b d * w d c a))
def loop5 (w : Fin n → Fin n → Fin n → ℂ) (a b c d e : Fin n) : ℂ :=
  st a b * st b c * st c d * st d e * st e a * (w a e b * w b a c * w c b d * w d c e * w e d a)
def loop6 (w : Fin n → Fin n → Fin n → ℂ) (a b c d e f : Fin n) : ℂ :=
  -(st a b * st b c * st c d * st d e * st e f * st f a * (w a f b * w b a c * w c b d * w d c e * w e d f * w f e a))

/-- `K₃,₃`: atoms 0, 1, 2 joined to 3, 4, 5. Three loops of four and two loops of six cannot all have the weight `+1`,
whatever the pair weights `w x a b` at the six atoms are. -/
theorem k33 (w : Fin 6 → Fin 6 → Fin 6 → ℂ) (hw : ∀ x a b, w x b a = -w x a b)
    (h1 : loop4 w 0 3 1 4 = 1) (h2 : loop4 w 0 3 2 5 = 1) (h3 : loop4 w 1 4 2 5 = 1)
    (h4 : loop6 w 0 3 1 4 2 5 = 1) (h5 : loop6 w 0 3 2 5 1 4 = 1) : False := by
  have key : loop4 w 0 3 1 4 * loop4 w 0 3 2 5 * loop4 w 1 4 2 5 = -(loop6 w 0 3 1 4 2 5 * loop6 w 0 3 2 5 1 4) := by
    simp [loop4, loop6, st]
    rw [hw 1 4 5, hw 4 0 1, hw 5 0 2, hw 5 1 2]
    ring
  rw [h1, h2, h3, h4, h5] at key
  norm_num at key

/-- `K₅`: five atoms, every one joined to every other. Seven loops cannot all have the weight `+1`. -/
theorem k5 (w : Fin 5 → Fin 5 → Fin 5 → ℂ) (hw : ∀ x a b, w x b a = -w x a b)
    (h1 : loop5 w 0 1 2 3 4 = 1) (h2 : loop5 w 0 1 3 4 2 = 1) (h3 : loop5 w 0 2 1 4 3 = 1)
    (h4 : loop3 w 0 1 2 = 1) (h5 : loop4 w 0 1 3 4 = 1) (h6 : loop4 w 0 2 4 3 = 1) (h7 : loop4 w 1 2 3 4 = 1) : False := by
  have key : loop5 w 0 1 2 3 4 * loop5 w 0 1 3 4 2 * loop5 w 0 2 1 4 3 =
      -(loop3 w 0 1 2 * loop4 w 0 1 3 4 * loop4 w 0 2 4 3 * loop4 w 1 2 3 4) := by
    simp [loop3, loop4, loop5, st]
    simp only [hw 0 1 2, hw 0 1 3, hw 0 1 4, hw 0 2 3, hw 0 2 4, hw 0 3 4, hw 1 0 2, hw 1 0 3, hw 1 0 4, hw 1 2 3, hw 1 2 4, hw 1 3 4, hw 2 0 1, hw 2 0 3, hw 2 0 4, hw 2 1 3, hw 2 1 4, hw 2 3 4, hw 3 0 1, hw 3 0 2, hw 3 0 4, hw 3 1 2, hw 3 1 4, hw 3 2 4, hw 4 0 1, hw 4 0 2, hw 4 0 3, hw 4 1 2, hw 4 1 3, hw 4 2 3]
    ring
  rw [h1, h2, h3, h4, h5, h6, h7] at key
  norm_num at key

/-- the end opposite to a step: +x -x +y -y +z -z are 0 1 2 3 4 5 -/
def opp : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]

/-- weight of a closed loop of eight steps on the cubic lattice, the same pair weights at every atom; half of the bonds are walked in their own direction -/
def eight (w : Fin 6 → Fin 6 → ℂ) (a b c d e f g h : Fin 6) : ℂ :=
  -(w (opp h) a * w (opp a) b * w (opp b) c * w (opp c) d * w (opp d) e * w (opp e) f * w (opp f) g * w (opp g) h)

/-- On the cubic lattice four loops of eight steps cannot all have the weight `+1`. -/
theorem cubic_loops (w : Fin 6 → Fin 6 → ℂ) (hw : ∀ a b, w b a = -w a b)
    (h1 : eight w 0 0 2 1 4 1 3 5 = 1) (h2 : eight w 0 0 2 1 4 1 5 3 = 1)
    (h3 : eight w 0 0 3 1 4 2 1 5 = 1) (h4 : eight w 0 0 5 3 1 4 1 2 = 1) : False := by
  have key : eight w 0 0 2 1 4 1 3 5 * eight w 0 0 2 1 4 1 5 3 = -(eight w 0 0 3 1 4 2 1 5 * eight w 0 0 5 3 1 4 1 2) := by
    simp only [eight, opp, Matrix.cons_val]
    simp only [hw 0 1, hw 0 2, hw 0 3, hw 0 4, hw 0 5, hw 1 2, hw 1 3, hw 1 4, hw 1 5, hw 2 3, hw 2 4, hw 2 5, hw 3 4, hw 3 5, hw 4 5]
    ring
  rw [h1, h2, h3, h4] at key
  norm_num at key

end FreeTwin

#print axioms FreeTwin.free_twin_no_zero
#print axioms FreeTwin.six_neighbours
#print axioms FreeTwin.sign_twin_no_zero
#print axioms FreeTwin.k33
#print axioms FreeTwin.k5
#print axioms FreeTwin.cubic_loops
