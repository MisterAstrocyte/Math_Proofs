import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.QuotientGroup.Basic

/-
  Ice on a thread, for Lean 4 with Mathlib (checked with version 4.33.0 of both). 28 December 2026.

  THE THEOREMS   (a network has black atoms, white atoms and bonds, each bond joins a black and a white atom; a state chooses some of the bonds,
                  so that every atom has a prescribed number of chosen bonds; for ice this number is 2 at every atom)
    `Ice.lift_le`        A cover with two sheets has at most the square of the number of states. For every network and all prescribed numbers.
    `Ice.crystal_double` If the group of cells G' is mapped onto G two to one, the crystal over G' is such a cover of the crystal over G.
    `Ice.crystal_tower`  If G' is mapped onto G and has 2^k times as many elements:  states(G') ≤ states(G)^(2^k).
    `Ice.box_le_thread`  p are d whole numbers, one of them odd. The closed box with 2^(j+k) cells along each of its d sides has at most
                         states(thread)^(2^((j+k)d-j)) states, where the closed thread has 2^j cells and a step in the direction i leads p i cells further.
    `Ice.four_bonds`     In both ice crystals every oxygen has four bonds.
    `Ice.ice_le`         The theorem about the thread for cubic ice and for ordinary ice.

  WHAT A READER HAS TO CHECK: the definitions `Net`, `count`, `lift`, `Plan`, `crystal`, `states`, `box`, `thread`, `cubicIce`, `cubicStep`, `hexIce`, `hexStep`
  and the statements of these theorems. In small boxes and threads two atoms can be joined by several bonds.
  Not in this file: the limits of endless crystals, the largest eigenvalue, and all numbers.
  The inequality for covers is a theorem of P. Csikvári and A. Imolay (2020); the proof here is written for this file.
  There is no `sorry`. The last lines print the axioms: only propext, Classical.choice and Quot.sound. Made with Claude, an AI model by Anthropic.
-/

namespace Ice
open Finset

/-! ### Angles: the `2 M` directions `π k / M` -/
noncomputable def co (M : ℕ) (k : ZMod (2 * M)) : ℝ := Real.cos (Real.pi * k.val / M)
noncomputable def si (M : ℕ) (k : ZMod (2 * M)) : ℝ := Real.sin (Real.pi * k.val / M)

section Angles
variable (M : ℕ) [NeZero M]

theorem ang_int (m : ℤ) : co M (m : ZMod (2 * M)) = Real.cos (Real.pi * m / M) ∧ si M (m : ZMod (2 * M)) = Real.sin (Real.pi * m / M) := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have h1 : (((m : ZMod (2 * M)).val : ℕ) : ℤ) = m % ((2 * M : ℕ) : ℤ) := ZMod.val_intCast m
  have h2 : m % ((2 * M : ℕ) : ℤ) = m - ((2 * M : ℕ) : ℤ) * (m / ((2 * M : ℕ) : ℤ)) := Int.emod_def _ _
  have h3 : (((m : ZMod (2 * M)).val : ℕ) : ℝ) = m - (2 * M) * ((m / ((2 * M : ℕ) : ℤ) : ℤ) : ℝ) := by
    have : ((((m : ZMod (2 * M)).val : ℕ) : ℤ) : ℝ) = ((m - ((2 * M : ℕ) : ℤ) * (m / ((2 * M : ℕ) : ℤ)) : ℤ) : ℝ) := by rw [h1, h2]
    push_cast at this ⊢
    exact this
  have h4 : Real.pi * (((m : ZMod (2 * M)).val : ℕ) : ℝ) / M = Real.pi * m / M - ((m / ((2 * M : ℕ) : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [h3]; field_simp
  constructor
  · unfold co; rw [h4, Real.cos_sub_int_mul_two_pi]
  · unfold si; rw [h4, Real.sin_sub_int_mul_two_pi]

theorem rep (k : ZMod (2 * M)) : ∃ m : ℤ, k = (m : ZMod (2 * M)) := ⟨(k.val : ℤ), by simp⟩

theorem co_neg (k : ZMod (2 * M)) : co M (-k) = co M k := by
  obtain ⟨m, rfl⟩ := rep M k
  rw [← Int.cast_neg, (ang_int M _).1, (ang_int M _).1]
  push_cast
  rw [show Real.pi * (-(m : ℝ)) / M = -(Real.pi * m / M) by ring, Real.cos_neg]

theorem si_neg (k : ZMod (2 * M)) : si M (-k) = - si M k := by
  obtain ⟨m, rfl⟩ := rep M k
  rw [← Int.cast_neg, (ang_int M _).2, (ang_int M _).2]
  push_cast
  rw [show Real.pi * (-(m : ℝ)) / M = -(Real.pi * m / M) by ring, Real.sin_neg]

theorem half_turn (k : ZMod (2 * M)) : co M (k + (M : ZMod (2 * M))) = - co M k ∧ si M (k + (M : ZMod (2 * M))) = - si M k := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  obtain ⟨m, rfl⟩ := rep M k
  have e : ((m : ZMod (2 * M)) + (M : ZMod (2 * M))) = ((m + (M : ℤ) : ℤ) : ZMod (2 * M)) := by push_cast; rfl
  have a : Real.pi * ((m + (M : ℤ) : ℤ) : ℝ) / M = Real.pi * m / M + Real.pi := by push_cast; field_simp
  rw [e, (ang_int M _).1, (ang_int M _).1, (ang_int M _).2, (ang_int M _).2, a, Real.cos_add_pi, Real.sin_add_pi]
  exact ⟨rfl, rfl⟩

theorem co_sub (a b : ZMod (2 * M)) : co M (a - b) = co M a * co M b + si M a * si M b := by
  obtain ⟨m, rfl⟩ := rep M a
  obtain ⟨n, rfl⟩ := rep M b
  rw [← Int.cast_sub, (ang_int M _).1, (ang_int M _).1, (ang_int M _).1, (ang_int M _).2, (ang_int M _).2, ← Real.cos_sub]
  congr 1; push_cast; ring

/-- the sum of `cos^a sin^b` over all directions is not negative -/
theorem power_sum_nonneg (a b : ℕ) : 0 ≤ ∑ k : ZMod (2 * M), co M k ^ a * si M k ^ b := by
  have hodd : Odd b → ∑ k : ZMod (2 * M), co M k ^ a * si M k ^ b = 0 := by
    intro hb
    have h := Equiv.sum_comp (Equiv.neg (ZMod (2 * M))) (fun k => co M k ^ a * si M k ^ b)
    have h2 : ∑ k : ZMod (2 * M), co M (Equiv.neg _ k) ^ a * si M (Equiv.neg _ k) ^ b = - ∑ k : ZMod (2 * M), co M k ^ a * si M k ^ b := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Equiv.neg_apply, co_neg, si_neg, hb.neg_pow]; ring
    rw [h2] at h; linarith
  have hodd2 : Odd a → Even b → ∑ k : ZMod (2 * M), co M k ^ a * si M k ^ b = 0 := by
    intro ha hb
    have h := Equiv.sum_comp (Equiv.addRight (M : ZMod (2 * M))) (fun k => co M k ^ a * si M k ^ b)
    have h2 : ∑ k : ZMod (2 * M), co M (Equiv.addRight (M : ZMod (2 * M)) k) ^ a * si M (Equiv.addRight (M : ZMod (2 * M)) k) ^ b
        = - ∑ k : ZMod (2 * M), co M k ^ a * si M k ^ b := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Equiv.coe_addRight, (half_turn M k).1, (half_turn M k).2, ha.neg_pow, hb.neg_pow]; ring
    rw [h2] at h; linarith
  rcases Nat.even_or_odd b with hb | hb
  · rcases Nat.even_or_odd a with ha | ha
    · exact Finset.sum_nonneg fun k _ => mul_nonneg (ha.pow_nonneg _) (hb.pow_nonneg _)
    · exact (hodd2 ha hb).ge
  · exact (hodd hb).ge

/-- the exponential of a direction -/
noncomputable def ex (k : ZMod (2 * M)) : ℂ := (co M k : ℂ) + (si M k : ℂ) * Complex.I

theorem ex_int (m : ℤ) : ex M (m : ZMod (2 * M)) = Complex.exp ((Real.pi * m / M : ℝ) * Complex.I) := by
  unfold ex
  rw [(ang_int M m).1, (ang_int M m).2, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

theorem ex_add (a b : ZMod (2 * M)) : ex M (a + b) = ex M a * ex M b := by
  obtain ⟨m, rfl⟩ := rep M a
  obtain ⟨n, rfl⟩ := rep M b
  rw [← Int.cast_add, ex_int, ex_int, ex_int, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem ex_zero : ex M 0 = 1 := by
  have := ex_int M 0
  simpa using this

theorem ex_sum {ι : Type} (s : Finset ι) (f : ι → ZMod (2 * M)) : ex M (∑ i ∈ s, f i) = ∏ i ∈ s, ex M (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ex_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ex_add, ih]

theorem ex_add_neg (k : ZMod (2 * M)) : ex M k + ex M (-k) = ((2 * co M k : ℝ) : ℂ) := by
  unfold ex; rw [co_neg, si_neg]; push_cast; ring

/-- the sum over all directions tells whether a whole number is zero -/
theorem ex_orth (m : ℤ) (hm : |m| < 2 * M) : ∑ k : ZMod (2 * M), ex M (k * (m : ZMod (2 * M))) = if m = 0 then ((2 * M : ℕ) : ℂ) else 0 := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  split_ifs with h
  · subst h; simp [ex_zero, ZMod.card]
  · have h1 : ex M (m : ZMod (2 * M)) ≠ 1 := by
      rw [ex_int, Ne, Complex.exp_eq_one_iff]
      rintro ⟨n, hn⟩
      have h2 : (Real.pi * m / M : ℝ) = n * (2 * Real.pi) := by
        have h3 : ((Real.pi * m / M : ℝ) : ℂ) * Complex.I = ((n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by rw [hn]; push_cast; ring
        exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h3
      have h4 : (m : ℝ) = 2 * M * n := by
        have hp := Real.pi_ne_zero
        field_simp at h2
        nlinarith [h2]
      have h5 : m = 2 * M * n := by exact_mod_cast h4
      have h6 : (2 * (M : ℤ)) ∣ m := ⟨n, h5⟩
      exact h (Int.eq_zero_of_abs_lt_dvd h6 hm)
    have h2 := Equiv.sum_comp (Equiv.addRight (1 : ZMod (2 * M))) (fun k => ex M (k * (m : ZMod (2 * M))))
    have h3 : ∑ k : ZMod (2 * M), ex M (Equiv.addRight (1 : ZMod (2 * M)) k * (m : ZMod (2 * M))) =
        (∑ k : ZMod (2 * M), ex M (k * (m : ZMod (2 * M)))) * ex M (m : ZMod (2 * M)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Equiv.coe_addRight, add_mul, one_mul, ex_add]
    rw [h3] at h2
    have h4 : (∑ k : ZMod (2 * M), ex M (k * (m : ZMod (2 * M)))) * (ex M (m : ZMod (2 * M)) - 1) = 0 := by rw [mul_sub, h2, mul_one, sub_self]
    exact (mul_eq_zero.1 h4).resolve_right (sub_ne_zero.2 h1)
end Angles

/-! ### The heart: signs only lower a sum -/
theorem sum_units {A : Type} [AddCommMonoid A] (f : ℤˣ → A) : ∑ u : ℤˣ, f u = f 1 + f (-1) := by
  rw [show (univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide)]

section Heart
variable {E L R : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- a product of cosines and sines of the same direction, with some factors `0` or `1` -/
theorem mixed_power (M : ℕ) [NeZero M] (d : E → ℤ) (hd : ∀ e, d e = 0 ∨ d e = 1) (t s : Finset E) :
    ∃ (c : ℝ) (a b : ℕ), 0 ≤ c ∧ ∀ k : ZMod (2 * M),
      ∏ e ∈ s, (if e ∈ t then co M ((d e : ZMod (2 * M)) * k) else si M ((d e : ZMod (2 * M)) * k)) = c * (co M k ^ a * si M k ^ b) := by
  have c0 : co M (0 : ZMod (2 * M)) = 1 := by simp [co]
  have s0 : si M (0 : ZMod (2 * M)) = 0 := by simp [si]
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, 0, zero_le_one, fun k => by simp⟩
  | insert e s he ih =>
    obtain ⟨c, a, b, hc, h⟩ := ih
    rcases hd e with h0 | h1
    · by_cases ht : e ∈ t
      · exact ⟨c, a, b, hc, fun k => by rw [Finset.prod_insert he, h k, if_pos ht, h0]; simp [c0]⟩
      · exact ⟨0, 0, 0, le_refl _, fun k => by rw [Finset.prod_insert he, if_neg ht, h0]; simp [s0]⟩
    · by_cases ht : e ∈ t
      · exact ⟨c, a + 1, b, hc, fun k => by rw [Finset.prod_insert he, h k, if_pos ht, h1]; simp only [Int.cast_one, one_mul]; ring⟩
      · exact ⟨c, a, b + 1, hc, fun k => by rw [Finset.prod_insert he, h k, if_neg ht, h1]; simp only [Int.cast_one, one_mul]; ring⟩

theorem side_nonneg (M : ℕ) [NeZero M] (g : E → L) (d : E → ℤ) (hd : ∀ e, d e = 0 ∨ d e = 1) (t : Finset E) :
    0 ≤ ∑ θ : L → ZMod (2 * M), ∏ e, (if e ∈ t then co M ((d e : ZMod (2 * M)) * θ (g e)) else si M ((d e : ZMod (2 * M)) * θ (g e))) := by
  have h1 : ∑ θ : L → ZMod (2 * M), ∏ e, (if e ∈ t then co M ((d e : ZMod (2 * M)) * θ (g e)) else si M ((d e : ZMod (2 * M)) * θ (g e))) =
      ∏ v, ∑ k : ZMod (2 * M), ∏ e ∈ univ.filter (fun e => g e = v), (if e ∈ t then co M ((d e : ZMod (2 * M)) * k) else si M ((d e : ZMod (2 * M)) * k)) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [← Finset.prod_fiberwise univ g]
    refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun e he => ?_
    rw [(Finset.mem_filter.1 he).2]
  rw [h1]
  refine Finset.prod_nonneg fun v _ => ?_
  obtain ⟨c, a, b, hc, h⟩ := mixed_power M d hd t (univ.filter fun e => g e = v)
  rw [Finset.sum_congr rfl fun k _ => h k, ← Finset.mul_sum]
  exact mul_nonneg hc (power_sum_nonneg M a b)

/-- the sum over all directions at all atoms -/
noncomputable def J (M : ℕ) [NeZero M] (l : E → L) (r : E → R) (d : E → ℤ) (ε : E → ℤˣ) : ℝ :=
  ∑ θ : L → ZMod (2 * M), ∑ φ : R → ZMod (2 * M), ∏ e,
    (co M ((d e : ZMod (2 * M)) * θ (l e)) * co M ((d e : ZMod (2 * M)) * φ (r e)) +
      ((ε e : ℤ) : ℝ) * (si M ((d e : ZMod (2 * M)) * θ (l e)) * si M ((d e : ZMod (2 * M)) * φ (r e))))

theorem J_expand (M : ℕ) [NeZero M] (l : E → L) (r : E → R) (d : E → ℤ) (ε : E → ℤˣ) : J M l r d ε =
    ∑ t ∈ (univ : Finset E).powerset, (∏ e ∈ univ \ t, ((ε e : ℤ) : ℝ)) *
      ((∑ θ : L → ZMod (2 * M), ∏ e, (if e ∈ t then co M ((d e : ZMod (2 * M)) * θ (l e)) else si M ((d e : ZMod (2 * M)) * θ (l e)))) *
       ∑ φ : R → ZMod (2 * M), ∏ e, (if e ∈ t then co M ((d e : ZMod (2 * M)) * φ (r e)) else si M ((d e : ZMod (2 * M)) * φ (r e)))) := by
  have split : ∀ (t : Finset E) (f g : E → ℝ), ∏ e, (if e ∈ t then f e else g e) = (∏ e ∈ t, f e) * ∏ e ∈ univ \ t, g e := by
    intro t f g
    rw [← Finset.prod_sdiff (Finset.subset_univ t), mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun e he => if_pos he
    · exact Finset.prod_congr rfl fun e he => if_neg (Finset.mem_sdiff.1 he).2
  unfold J
  have h1 : ∀ (θ : L → ZMod (2 * M)) (φ : R → ZMod (2 * M)), ∏ e,
      (co M ((d e : ZMod (2 * M)) * θ (l e)) * co M ((d e : ZMod (2 * M)) * φ (r e)) +
        ((ε e : ℤ) : ℝ) * (si M ((d e : ZMod (2 * M)) * θ (l e)) * si M ((d e : ZMod (2 * M)) * φ (r e)))) =
      ∑ t ∈ (univ : Finset E).powerset, (∏ e ∈ univ \ t, ((ε e : ℤ) : ℝ)) *
        ((∏ e, (if e ∈ t then co M ((d e : ZMod (2 * M)) * θ (l e)) else si M ((d e : ZMod (2 * M)) * θ (l e)))) *
         ∏ e, (if e ∈ t then co M ((d e : ZMod (2 * M)) * φ (r e)) else si M ((d e : ZMod (2 * M)) * φ (r e)))) := by
    intro θ φ
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [split, split, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun φ _ => h1 θ φ]
  rw [Finset.sum_congr rfl fun θ _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [Finset.mul_sum]

theorem J_le (M : ℕ) [NeZero M] (l : E → L) (r : E → R) (d : E → ℤ) (hd : ∀ e, d e = 0 ∨ d e = 1) (ε : E → ℤˣ) :
    J M l r d ε ≤ J M l r d 1 := by
  rw [J_expand, J_expand]
  refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right ?_ (mul_nonneg (side_nonneg M l d hd t) (side_nonneg M r d hd t))
  have h1 : ∏ e ∈ univ \ t, ((((1 : E → ℤˣ) e : ℤˣ) : ℤ) : ℝ) = 1 := Finset.prod_eq_one fun e _ => by simp
  rw [h1]
  have h2 : |∏ e ∈ univ \ t, ((ε e : ℤ) : ℝ)| = 1 := by
    rw [Finset.abs_prod]
    refine Finset.prod_eq_one fun e _ => ?_
    rcases Int.units_eq_one_or (ε e) with h | h <;> rw [h] <;> simp
  exact (le_abs_self _).trans h2.le

/-- the sums at all atoms vanish -/
def Bal (l : E → L) (r : E → R) (d : E → ℤ) (ε η : E → ℤˣ) : Prop :=
  (∀ v, ∑ e ∈ univ.filter (fun e => l e = v), (η e : ℤ) * d e = 0) ∧ ∀ w, ∑ e ∈ univ.filter (fun e => r e = w), (ε e : ℤ) * ((η e : ℤ) * d e) = 0

instance (l : E → L) (r : E → R) (d : E → ℤ) (ε η : E → ℤˣ) : Decidable (Bal l r d ε η) := by unfold Bal; infer_instance

theorem fibre {V : Type} [Fintype V] [DecidableEq V] (M : ℕ) [NeZero M] (g : E → V) (x : E → ℤ) (hx : ∀ e, |x e| ≤ 1) (hM : Fintype.card E < 2 * M) :
    ∑ θ : V → ZMod (2 * M), ∏ e, ex M (θ (g e) * (x e : ZMod (2 * M))) =
      if ∀ v, ∑ e ∈ univ.filter (fun e => g e = v), x e = 0 then ((2 * M : ℕ) : ℂ) ^ Fintype.card V else 0 := by
  have h1 : ∑ θ : V → ZMod (2 * M), ∏ e, ex M (θ (g e) * (x e : ZMod (2 * M))) =
      ∏ v, ∑ k : ZMod (2 * M), ex M (k * ((∑ e ∈ univ.filter (fun e => g e = v), x e : ℤ) : ZMod (2 * M))) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [← Finset.prod_fiberwise univ g]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Int.cast_sum, Finset.mul_sum, ex_sum]
    refine Finset.prod_congr rfl fun e he => ?_
    rw [(Finset.mem_filter.1 he).2]
  have h2 : ∀ v, |∑ e ∈ univ.filter (fun e => g e = v), x e| < 2 * (M : ℤ) := by
    intro v
    calc |∑ e ∈ univ.filter (fun e => g e = v), x e| ≤ ∑ e ∈ univ.filter (fun e => g e = v), |x e| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e ∈ univ.filter (fun e => g e = v), 1 := Finset.sum_le_sum fun e _ => hx e
      _ ≤ (Fintype.card E : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast Finset.card_le_univ _
      _ < 2 * (M : ℤ) := by exact_mod_cast hM
  rw [h1, Finset.prod_congr rfl fun v _ => ex_orth M _ (h2 v)]
  split_ifs with h
  · rw [Finset.prod_congr rfl fun v _ => if_pos (h v), Finset.prod_const, Finset.card_univ]
  · obtain ⟨v, hv⟩ := not_forall.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)

theorem units_mul_si (M : ℕ) [NeZero M] (u : ℤˣ) (k : ZMod (2 * M)) : si M (((u : ℤ) : ZMod (2 * M)) * k) = ((u : ℤ) : ℝ) * si M k ∧ co M (((u : ℤ) : ZMod (2 * M)) * k) = co M k := by
  rcases Int.units_eq_one_or u with h | h <;> subst h
  · simp
  · simp [si_neg, co_neg]

/-- the number of balanced signs is a sum over directions -/
theorem count_eq_J (M : ℕ) [NeZero M] (hM : Fintype.card E < 2 * M) (l : E → L) (r : E → R) (d : E → ℤ) (hd : ∀ e, d e = 0 ∨ d e = 1) (ε : E → ℤˣ) :
    ((2 * M : ℕ) : ℂ) ^ Fintype.card L * ((2 * M : ℕ) : ℂ) ^ Fintype.card R * ((univ.filter fun η => Bal l r d ε η).card : ℂ) =
      ((2 ^ Fintype.card E * J M l r d ε : ℝ) : ℂ) := by
  have hx : ∀ (η : E → ℤˣ) e, |(η e : ℤ) * d e| ≤ 1 := by
    intro η e
    rcases Int.units_eq_one_or (η e) with h | h <;> rcases hd e with h' | h' <;> rw [h, h'] <;> simp
  have hy : ∀ (η : E → ℤˣ) e, |-((ε e : ℤ) * ((η e : ℤ) * d e))| ≤ 1 := by
    intro η e
    rcases Int.units_eq_one_or (ε e) with h0 | h0 <;> rcases Int.units_eq_one_or (η e) with h | h <;> rcases hd e with h' | h' <;> rw [h0, h, h'] <;> simp
  -- one choice of signs
  have one : ∀ η : E → ℤˣ, (∑ θ : L → ZMod (2 * M), ∏ e, ex M (θ (l e) * (((η e : ℤ) * d e : ℤ) : ZMod (2 * M)))) *
      (∑ φ : R → ZMod (2 * M), ∏ e, ex M (φ (r e) * ((-((ε e : ℤ) * ((η e : ℤ) * d e)) : ℤ) : ZMod (2 * M)))) =
      if Bal l r d ε η then ((2 * M : ℕ) : ℂ) ^ Fintype.card L * ((2 * M : ℕ) : ℂ) ^ Fintype.card R else 0 := by
    intro η
    rw [fibre M l _ (hx η) hM, fibre M r _ (hy η) hM]
    have h2 : (∀ w, ∑ e ∈ univ.filter (fun e => r e = w), -((ε e : ℤ) * ((η e : ℤ) * d e)) = 0) ↔
        ∀ w, ∑ e ∈ univ.filter (fun e => r e = w), (ε e : ℤ) * ((η e : ℤ) * d e) = 0 := by
      refine forall_congr' fun w => ?_
      rw [Finset.sum_neg_distrib, neg_eq_zero]
    by_cases a : ∀ v, ∑ e ∈ univ.filter (fun e => l e = v), (η e : ℤ) * d e = 0
    · by_cases b : ∀ w, ∑ e ∈ univ.filter (fun e => r e = w), (ε e : ℤ) * ((η e : ℤ) * d e) = 0
      · rw [if_pos a, if_pos (h2.2 b), if_pos ⟨a, b⟩]
      · rw [if_pos a, if_neg (fun h => b (h2.1 h)), mul_zero, if_neg (show ¬ Bal l r d ε η from fun h => b (And.right h))]
    · rw [if_neg a, zero_mul, if_neg (show ¬ Bal l r d ε η from fun h => a (And.left h))]
  have lhs : ((2 * M : ℕ) : ℂ) ^ Fintype.card L * ((2 * M : ℕ) : ℂ) ^ Fintype.card R * ((univ.filter fun η => Bal l r d ε η).card : ℂ) =
      ∑ η : E → ℤˣ, ∑ θ : L → ZMod (2 * M), ∑ φ : R → ZMod (2 * M), ∏ e, (ex M (θ (l e) * (((η e : ℤ) * d e : ℤ) : ZMod (2 * M))) *
        ex M (φ (r e) * ((-((ε e : ℤ) * ((η e : ℤ) * d e)) : ℤ) : ZMod (2 * M)))) := by
    have : ∀ η : E → ℤˣ, ∑ θ : L → ZMod (2 * M), ∑ φ : R → ZMod (2 * M), ∏ e, (ex M (θ (l e) * (((η e : ℤ) * d e : ℤ) : ZMod (2 * M))) *
        ex M (φ (r e) * ((-((ε e : ℤ) * ((η e : ℤ) * d e)) : ℤ) : ZMod (2 * M)))) =
        if Bal l r d ε η then ((2 * M : ℕ) : ℂ) ^ Fintype.card L * ((2 * M : ℕ) : ℂ) ^ Fintype.card R else 0 := by
      intro η
      rw [← one η, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun φ _ => Finset.prod_mul_distrib
    rw [Finset.sum_congr rfl fun η _ => this η, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [lhs, Finset.sum_comm]
  unfold J
  rw [Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  have hp := Finset.prod_univ_sum (fun _ : E => (univ : Finset ℤˣ)) (fun e u => ex M (θ (l e) * (((u : ℤ) * d e : ℤ) : ZMod (2 * M))) *
        ex M (φ (r e) * ((-((ε e : ℤ) * ((u : ℤ) * d e)) : ℤ) : ZMod (2 * M))))
  rw [Fintype.piFinset_univ] at hp
  rw [← hp, ← Finset.card_univ (α := E), ← Finset.prod_const, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [sum_units, ← ex_add, ← ex_add]
  set A : ZMod (2 * M) := (d e : ZMod (2 * M)) * θ (l e)
  set B : ZMod (2 * M) := (d e : ZMod (2 * M)) * φ (r e)
  have e1 : θ (l e) * ((((1 : ℤˣ) : ℤ) * d e : ℤ) : ZMod (2 * M)) + φ (r e) * ((-((ε e : ℤ) * (((1 : ℤˣ) : ℤ) * d e)) : ℤ) : ZMod (2 * M)) = A - ((ε e : ℤ) : ZMod (2 * M)) * B := by
    simp only [A, B]; push_cast; ring
  have e2 : θ (l e) * ((((-1 : ℤˣ) : ℤ) * d e : ℤ) : ZMod (2 * M)) + φ (r e) * ((-((ε e : ℤ) * (((-1 : ℤˣ) : ℤ) * d e)) : ℤ) : ZMod (2 * M)) = -(A - ((ε e : ℤ) : ZMod (2 * M)) * B) := by
    simp only [A, B]; push_cast; ring
  rw [e1, e2, ex_add_neg, co_sub, (units_mul_si M (ε e) B).1, (units_mul_si M (ε e) B).2]
  congr 1
  ring

/-- **Signs only lower the number of balanced choices.** -/
theorem balanced_le (l : E → L) (r : E → R) (d : E → ℤ) (hd : ∀ e, d e = 0 ∨ d e = 1) (ε : E → ℤˣ) :
    (univ.filter fun η => Bal l r d ε η).card ≤ (univ.filter fun η => Bal l r d 1 η).card := by
  have hM : Fintype.card E < 2 * (Fintype.card E + 1) := by omega
  have h1 := count_eq_J (Fintype.card E + 1) hM l r d hd ε
  have h2 := count_eq_J (Fintype.card E + 1) hM l r d hd 1
  have h3 := J_le (Fintype.card E + 1) l r d hd ε
  have hN : (0 : ℝ) < ((2 * (Fintype.card E + 1) : ℕ) : ℝ) ^ Fintype.card L * ((2 * (Fintype.card E + 1) : ℕ) : ℝ) ^ Fintype.card R := by positivity
  have h1' : ((2 * (Fintype.card E + 1) : ℕ) : ℝ) ^ Fintype.card L * ((2 * (Fintype.card E + 1) : ℕ) : ℝ) ^ Fintype.card R * ((univ.filter fun η => Bal l r d ε η).card : ℝ) =
      2 ^ Fintype.card E * J (Fintype.card E + 1) l r d ε := by exact_mod_cast h1
  have h2' : ((2 * (Fintype.card E + 1) : ℕ) : ℝ) ^ Fintype.card L * ((2 * (Fintype.card E + 1) : ℕ) : ℝ) ^ Fintype.card R * ((univ.filter fun η => Bal l r d 1 η).card : ℝ) =
      2 ^ Fintype.card E * J (Fintype.card E + 1) l r d 1 := by exact_mod_cast h2
  have h4 : ((univ.filter fun η => Bal l r d ε η).card : ℝ) ≤ ((univ.filter fun η => Bal l r d 1 η).card : ℝ) := by
    refine le_of_mul_le_mul_left ?_ hN
    rw [h1', h2']
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  exact_mod_cast h4
end Heart

/-! ### Networks with two colours of atoms, and choices of bonds -/
/-- A network: black atoms `L`, white atoms `R`, bonds `E`; the bond `e` joins the black atom `l e` and the white atom `r e`. -/
structure Net where
  L : Type
  R : Type
  E : Type
  [fL : Fintype L]
  [dL : DecidableEq L]
  [fR : Fintype R]
  [dR : DecidableEq R]
  [fE : Fintype E]
  [dE : DecidableEq E]
  l : E → L
  r : E → R
attribute [instance] Net.fL Net.dL Net.fR Net.dR Net.fE Net.dE

/-- the choices of bonds (`x e = true`: the bond `e` is chosen) with exactly `m v` chosen bonds at the black atom `v` and `n w` at the white atom `w` -/
def count (N : Net) (m : N.L → ℕ) (n : N.R → ℕ) : ℕ :=
  (univ.filter fun x : N.E → Bool => (∀ v, (univ.filter fun e => N.l e = v ∧ x e = true).card = m v) ∧
    ∀ w, (univ.filter fun e => N.r e = w ∧ x e = true).card = n w).card

/-- the cover with two sheets `1` and `-1`: a bond with `ε e = -1` changes the sheet -/
def lift (N : Net) (ε : N.E → ℤˣ) : Net where
  L := N.L × ℤˣ
  R := N.R × ℤˣ
  E := N.E × ℤˣ
  l := fun e => (N.l e.1, e.2)
  r := fun e => (N.r e.1, ε e.1 * e.2)

/-- a chosen bond counts 1 -/
def bi (b : Bool) : ℤ := if b = true then 1 else 0

theorem card_bi {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V] (g : E → V) (x : E → Bool) (v : V) :
    ((univ.filter fun e => g e = v ∧ x e = true).card : ℤ) = ∑ e ∈ univ.filter (fun e => g e = v), bi (x e) := by
  rw [← Finset.filter_filter, Finset.card_filter]
  push_cast
  rfl

section Pairs
variable {E L R : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

theorem balanced_le' (l : E → L) (r : E → R) (d : E → ℤ) (hd : ∀ e, d e = 0 ∨ d e = 1 ∨ d e = -1) (ε : E → ℤˣ) :
    (univ.filter fun η => Bal l r d ε η).card ≤ (univ.filter fun η => Bal l r d 1 η).card := by
  let s : E → ℤˣ := fun e => if d e = -1 then -1 else 1
  have hs : ∀ e, (s e : ℤ) * |d e| = d e := by
    intro e
    rcases hd e with h | h | h <;> simp [s, h]
  have key : ∀ ε : E → ℤˣ, (univ.filter fun η => Bal l r d ε η).card = (univ.filter fun η => Bal l r (fun e => |d e|) ε η).card := by
    intro ε
    refine Finset.card_equiv (Equiv.mulRight s) fun η => ?_
    have h : ∀ e, ((η * s) e : ℤ) * |d e| = (η e : ℤ) * d e := by
      intro e
      rw [Pi.mul_apply, Units.val_mul, mul_assoc, hs]
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Equiv.coe_mulRight, Bal, h]
  rw [key, key]
  exact balanced_le l r _ (fun e => by rcases hd e with h | h | h <;> simp [h]) ε

/-- two choices `x`, `y`: together `2 m v` bonds at `v` and `2 n w` at `w`, and equally many of both, where `ε` exchanges them at the white atoms -/
def Good (l : E → L) (r : E → R) (m : L → ℕ) (n : R → ℕ) (ε : E → ℤˣ) (p : (E → Bool) × (E → Bool)) : Prop :=
  ((∀ v, ∑ e ∈ univ.filter (fun e => l e = v), (bi (p.1 e) + bi (p.2 e)) = 2 * m v) ∧ ∀ w, ∑ e ∈ univ.filter (fun e => r e = w), (bi (p.1 e) + bi (p.2 e)) = 2 * n w) ∧
  Bal l r (fun e => bi (p.1 e) - bi (p.2 e)) ε 1

instance (l : E → L) (r : E → R) (m : L → ℕ) (n : R → ℕ) (ε : E → ℤˣ) (p : (E → Bool) × (E → Bool)) : Decidable (Good l r m n ε p) := by unfold Good; infer_instance

/-- exchange `x e` and `y e` where `η e = -1` -/
def sw (η : E → ℤˣ) : ((E → Bool) × (E → Bool)) ≃ ((E → Bool) × (E → Bool)) where
  toFun p := (fun e => if η e = 1 then p.1 e else p.2 e, fun e => if η e = 1 then p.2 e else p.1 e)
  invFun p := (fun e => if η e = 1 then p.1 e else p.2 e, fun e => if η e = 1 then p.2 e else p.1 e)
  left_inv p := by
    ext e <;> by_cases h : η e = 1 <;> simp [h]
  right_inv p := by
    ext e <;> by_cases h : η e = 1 <;> simp [h]

theorem sw_good (l : E → L) (r : E → R) (m : L → ℕ) (n : R → ℕ) (ε η : E → ℤˣ) (p : (E → Bool) × (E → Bool)) :
    Good l r m n ε (sw η p) ↔ ((∀ v, ∑ e ∈ univ.filter (fun e => l e = v), (bi (p.1 e) + bi (p.2 e)) = 2 * m v) ∧
      ∀ w, ∑ e ∈ univ.filter (fun e => r e = w), (bi (p.1 e) + bi (p.2 e)) = 2 * n w) ∧ Bal l r (fun e => bi (p.1 e) - bi (p.2 e)) ε η := by
  have h1 : ∀ e, bi ((sw η p).1 e) + bi ((sw η p).2 e) = bi (p.1 e) + bi (p.2 e) := by
    intro e; by_cases h : η e = 1 <;> simp [sw, h, add_comm]
  have h2 : ∀ e, bi ((sw η p).1 e) - bi ((sw η p).2 e) = (η e : ℤ) * (bi (p.1 e) - bi (p.2 e)) := by
    intro e
    rcases Int.units_eq_one_or (η e) with h | h <;> simp [sw, h]
  simp only [Good, h1, Bal, h2, Pi.one_apply, Units.val_one, one_mul]

theorem good_le (l : E → L) (r : E → R) (m : L → ℕ) (n : R → ℕ) (ε : E → ℤˣ) :
    (univ.filter fun p => Good l r m n ε p).card ≤ (univ.filter fun p => Good l r m n 1 p).card := by
  have key : ∀ ε : E → ℤˣ, Fintype.card (E → ℤˣ) * (univ.filter fun p => Good l r m n ε p).card =
      ∑ p : (E → Bool) × (E → Bool), (univ.filter fun η => Good l r m n ε (sw η p)).card := by
    intro ε
    have h1 : ∀ η : E → ℤˣ, (univ.filter fun p => Good l r m n ε p).card = (univ.filter fun p => Good l r m n ε (sw η p)).card :=
      fun η => (Finset.card_equiv (sw η) fun p => by simp).symm
    calc Fintype.card (E → ℤˣ) * (univ.filter fun p => Good l r m n ε p).card = ∑ η : E → ℤˣ, (univ.filter fun p => Good l r m n ε (sw η p)).card := by
          rw [← Finset.sum_congr rfl fun η _ => h1 η, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = _ := by simp only [Finset.card_filter]; exact Finset.sum_comm
  refine Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := E → ℤˣ))
  rw [key, key]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases h : ((∀ v, ∑ e ∈ univ.filter (fun e => l e = v), (bi (p.1 e) + bi (p.2 e)) = 2 * m v) ∧
      ∀ w, ∑ e ∈ univ.filter (fun e => r e = w), (bi (p.1 e) + bi (p.2 e)) = 2 * n w)
  · have e1 : ∀ ε : E → ℤˣ, (univ.filter fun η => Good l r m n ε (sw η p)) = univ.filter fun η => Bal l r (fun e => bi (p.1 e) - bi (p.2 e)) ε η := by
      intro ε
      refine Finset.filter_congr fun η _ => ?_
      rw [sw_good]
      exact and_iff_right h
    rw [e1, e1]
    refine balanced_le' l r _ (fun e => ?_) ε
    cases p.1 e <;> cases p.2 e <;> simp [bi]
  · have e1 : (univ.filter fun η => Good l r m n ε (sw η p)) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun η _ hg => h ?_
      rw [sw_good] at hg
      exact hg.1
    rw [e1, Finset.card_empty]
    exact Nat.zero_le _
end Pairs

/-- the two sheets of a choice on the cover -/
def sheets (E : Type) : (E × ℤˣ → Bool) ≃ ((E → Bool) × (E → Bool)) where
  toFun f := (fun e => f (e, 1), fun e => f (e, -1))
  invFun p := fun e => if e.2 = 1 then p.1 e.1 else p.2 e.1
  left_inv f := by
    ext ⟨e, u⟩
    rcases Int.units_eq_one_or u with h | h <;> subst h <;> simp
  right_inv p := by ext e <;> simp

theorem count_sq (N : Net) (m : N.L → ℕ) (n : N.R → ℕ) : count N m n ^ 2 = (univ.filter fun p => Good N.l N.r m n 1 p).card := by
  unfold count
  rw [sq, ← Finset.card_product]
  congr 1
  ext p
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, Good, Bal, Pi.one_apply, Units.val_one, one_mul]
  have hz : ∀ {V : Type} [DecidableEq V] (g : N.E → V) (k : V → ℕ) (v : V),
      ((univ.filter fun e => g e = v ∧ p.1 e = true).card = k v ∧ (univ.filter fun e => g e = v ∧ p.2 e = true).card = k v) ↔
      (∑ e ∈ univ.filter (fun e => g e = v), (bi (p.1 e) + bi (p.2 e)) = 2 * k v ∧ ∑ e ∈ univ.filter (fun e => g e = v), (bi (p.1 e) - bi (p.2 e)) = 0) := by
    intro V _ g k v
    have h1 := card_bi g p.1 v
    have h2 := card_bi g p.2 v
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← h1, ← h2]
    omega
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩
    exact ⟨⟨fun v => ((hz N.l m v).1 ⟨a v, c v⟩).1, fun w => ((hz N.r n w).1 ⟨b w, d w⟩).1⟩, fun v => ((hz N.l m v).1 ⟨a v, c v⟩).2, fun w => ((hz N.r n w).1 ⟨b w, d w⟩).2⟩
  · rintro ⟨⟨a, b⟩, c, d⟩
    exact ⟨⟨fun v => ((hz N.l m v).2 ⟨a v, c v⟩).1, fun w => ((hz N.r n w).2 ⟨b w, d w⟩).1⟩, fun v => ((hz N.l m v).2 ⟨a v, c v⟩).2, fun w => ((hz N.r n w).2 ⟨b w, d w⟩).2⟩

theorem sum_sheets {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V] (g : E → V) (h : E × ℤˣ → ℤ) (v : V) (P : E × ℤˣ → ℤˣ) (s : ℤˣ) :
    ∑ e ∈ (univ : Finset (E × ℤˣ)).filter (fun e => (g e.1, P e) = (v, s)), h e = ∑ e ∈ univ.filter (fun e => g e = v), ∑ u : ℤˣ, if P (e, u) = s then h (e, u) else 0 := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hv : g e = v
  · rw [if_pos hv]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hp : P (e, u) = s
    · rw [if_pos hp, if_pos (by rw [hv, hp])]
    · rw [if_neg hp, if_neg (fun hh => hp (Prod.ext_iff.1 hh).2)]
  · rw [if_neg hv]
    exact Finset.sum_eq_zero fun u _ => if_neg fun hh => hv (Prod.ext_iff.1 hh).1

theorem count_lift (N : Net) (ε : N.E → ℤˣ) (m : N.L → ℕ) (n : N.R → ℕ) :
    count (lift N ε) (fun v => m v.1) (fun w => n w.1) = (univ.filter fun p => Good N.l N.r m n ε p).card := by
  unfold count
  refine Finset.card_equiv (sheets N.E) fun f => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  -- the sums on the two sheets
  have hL : ∀ v s, (((univ : Finset (N.E × ℤˣ)).filter fun e => (N.l e.1, e.2) = (v, s) ∧ f e = true).card : ℤ) = ∑ e ∈ univ.filter (fun e => N.l e = v), bi (f (e, s)) := by
    intro v s
    have h1 := card_bi (fun e : N.E × ℤˣ => (N.l e.1, e.2)) f (v, s)
    refine h1.trans ((sum_sheets N.l (fun e => bi (f e)) v (fun e => e.2) s).trans ?_)
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_ite_eq' univ s, if_pos (Finset.mem_univ _)]
  have hR : ∀ w s, (((univ : Finset (N.E × ℤˣ)).filter fun e => (N.r e.1, ε e.1 * e.2) = (w, s) ∧ f e = true).card : ℤ) = ∑ e ∈ univ.filter (fun e => N.r e = w), bi (f (e, ε e * s)) := by
    intro w s
    have h1 := card_bi (fun e : N.E × ℤˣ => (N.r e.1, ε e.1 * e.2)) f (w, s)
    refine h1.trans ((sum_sheets N.r (fun e => bi (f e)) w (fun e => ε e.1 * e.2) s).trans ?_)
    refine Finset.sum_congr rfl fun e _ => ?_
    have : ∀ u : ℤˣ, (ε e * u = s) ↔ (u = ε e * s) := by
      intro u
      rcases Int.units_eq_one_or (ε e) with h | h <;> rw [h]
      · simp
      · constructor
        · intro h2; rw [← h2]; simp
        · intro h2; rw [h2]; simp
    simp only [this]
    rw [Finset.sum_ite_eq' univ (ε e * s), if_pos (Finset.mem_univ _)]
  have hRR : ∀ w, ∑ e ∈ univ.filter (fun e => N.r e = w), bi (f (e, ε e * 1)) + ∑ e ∈ univ.filter (fun e => N.r e = w), bi (f (e, ε e * (-1))) = ∑ e ∈ univ.filter (fun e => N.r e = w), (bi (f (e, 1)) + bi (f (e, -1))) ∧
      ∑ e ∈ univ.filter (fun e => N.r e = w), bi (f (e, ε e * 1)) - ∑ e ∈ univ.filter (fun e => N.r e = w), bi (f (e, ε e * (-1))) = ∑ e ∈ univ.filter (fun e => N.r e = w), (ε e : ℤ) * (bi (f (e, 1)) - bi (f (e, -1))) := by
    intro w
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    constructor <;> refine Finset.sum_congr rfl fun e _ => ?_ <;> rcases Int.units_eq_one_or (ε e) with h | h <;> rw [h] <;> simp [add_comm]
  have eL : (∀ v : (lift N ε).L, ((univ : Finset (lift N ε).E).filter fun e => (lift N ε).l e = v ∧ f e = true).card = m v.1) ↔
      ((∀ v, ∑ e ∈ univ.filter (fun e => N.l e = v), (bi (f (e, 1)) + bi (f (e, -1))) = 2 * m v) ∧ ∀ v, ∑ e ∈ univ.filter (fun e => N.l e = v), (bi (f (e, 1)) - bi (f (e, -1))) = 0) := by
    constructor
    · intro h
      have a : ∀ v s, ∑ e ∈ univ.filter (fun e => N.l e = v), bi (f (e, s)) = m v := fun v s => (hL v s).symm.trans (congrArg (Nat.cast : ℕ → ℤ) (h (v, s)))
      exact ⟨fun v => by rw [Finset.sum_add_distrib, a, a]; ring, fun v => by rw [Finset.sum_sub_distrib, a, a]; ring⟩
    · rintro ⟨h1, h2⟩ ⟨v, s⟩
      have a := h1 v
      have b := h2 v
      rw [Finset.sum_add_distrib] at a
      rw [Finset.sum_sub_distrib] at b
      have c := hL v s
      have : ∑ e ∈ univ.filter (fun e => N.l e = v), bi (f (e, s)) = m v := by
        rcases Int.units_eq_one_or s with h | h <;> subst h <;> linarith
      rw [this] at c
      exact Int.natCast_inj.1 c
  have eR : (∀ w : (lift N ε).R, ((univ : Finset (lift N ε).E).filter fun e => (lift N ε).r e = w ∧ f e = true).card = n w.1) ↔
      ((∀ w, ∑ e ∈ univ.filter (fun e => N.r e = w), (bi (f (e, 1)) + bi (f (e, -1))) = 2 * n w) ∧ ∀ w, ∑ e ∈ univ.filter (fun e => N.r e = w), (ε e : ℤ) * (bi (f (e, 1)) - bi (f (e, -1))) = 0) := by
    constructor
    · intro h
      have a : ∀ w s, ∑ e ∈ univ.filter (fun e => N.r e = w), bi (f (e, ε e * s)) = n w := fun w s => (hR w s).symm.trans (congrArg (Nat.cast : ℕ → ℤ) (h (w, s)))
      exact ⟨fun w => by rw [← (hRR w).1, a, a]; ring, fun w => by rw [← (hRR w).2, a, a]; ring⟩
    · rintro ⟨h1, h2⟩ ⟨w, s⟩
      have a := h1 w
      have b := h2 w
      rw [← (hRR w).1] at a
      rw [← (hRR w).2] at b
      have c := hR w s
      have : ∑ e ∈ univ.filter (fun e => N.r e = w), bi (f (e, ε e * s)) = n w := by
        rcases Int.units_eq_one_or s with h | h <;> subst h <;> linarith
      rw [this] at c
      exact Int.natCast_inj.1 c
  refine (and_congr eL eR).trans ?_
  simp only [Good, Bal, sheets, Pi.one_apply, Units.val_one, one_mul]
  tauto

/-- **A cover with two sheets has at most the square of the number of choices.** For every network with two colours and all demands `m`, `n`. -/
theorem lift_le (N : Net) (ε : N.E → ℤˣ) (m : N.L → ℕ) (n : N.R → ℕ) :
    count (lift N ε) (fun v => m v.1) (fun w => n w.1) ≤ count N m n ^ 2 := by
  rw [count_lift, count_sq]
  exact good_le N.l N.r m n ε

/-- the same network with other names -/
structure Iso (N M : Net) where
  eL : N.L ≃ M.L
  eR : N.R ≃ M.R
  eE : N.E ≃ M.E
  hl : ∀ e, eL (N.l e) = M.l (eE e)
  hr : ∀ e, eR (N.r e) = M.r (eE e)

theorem count_iso {N M : Net} (i : Iso N M) (m : M.L → ℕ) (n : M.R → ℕ) : count N (fun v => m (i.eL v)) (fun w => n (i.eR w)) = count M m n := by
  unfold count
  refine Finset.card_equiv (Equiv.arrowCongr i.eE (Equiv.refl Bool)) fun x => ?_
  rw [Finset.mem_filter, Finset.mem_filter]
  have h1 : ∀ v, (univ.filter fun e => N.l e = v ∧ x e = true).card = (univ.filter fun e => M.l e = i.eL v ∧ (Equiv.arrowCongr i.eE (Equiv.refl Bool)) x e = true).card := by
    intro v
    refine Finset.card_equiv i.eE fun e => ?_
    rw [Finset.mem_filter, Finset.mem_filter, ← i.hl]
    simp
  have h2 : ∀ w, (univ.filter fun e => N.r e = w ∧ x e = true).card = (univ.filter fun e => M.r e = i.eR w ∧ (Equiv.arrowCongr i.eE (Equiv.refl Bool)) x e = true).card := by
    intro w
    refine Finset.card_equiv i.eE fun e => ?_
    rw [Finset.mem_filter, Finset.mem_filter, ← i.hr]
    simp
  refine and_congr (by simp) (and_congr ?_ ?_)
  · constructor
    · intro h v
      have := h (i.eL.symm v)
      rw [h1, Equiv.apply_symm_apply] at this
      simpa using this
    · intro h v; rw [h1]; exact h _
  · constructor
    · intro h w
      have := h (i.eR.symm w)
      rw [h2, Equiv.apply_symm_apply] at this
      simpa using this
    · intro h w; rw [h2]; exact h _

/-! ### Crystals -/
/-- The plan of a crystal: kinds of black atoms `A`, of white atoms `C`, of bonds `B`. A bond of the kind `e` joins a black atom of the kind `s e` and a white atom of the kind `t e`. -/
structure Plan where
  A : Type
  C : Type
  B : Type
  [fA : Fintype A]
  [dA : DecidableEq A]
  [fC : Fintype C]
  [dC : DecidableEq C]
  [fB : Fintype B]
  [dB : DecidableEq B]
  s : B → A
  t : B → C
attribute [instance] Plan.fA Plan.dA Plan.fC Plan.dC Plan.fB Plan.dB

/-- The crystal with the plan `P` over a finite commutative group `G` of cells: the bond `(x, e)` joins the black atom `s e` in the cell `x` and the white atom `t e` in the cell `x + g e`. -/
def crystal (P : Plan) (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (g : P.B → G) : Net where
  L := G × P.A
  R := G × P.C
  E := G × P.B
  l := fun e => (e.1, P.s e.2)
  r := fun e => (e.1 + g e.2, P.t e.2)

/-- the number of its states: `m a` chosen bonds at every black atom of the kind `a`, `n c` at every white one of the kind `c` -/
def states (P : Plan) (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (g : P.B → G) (m : P.A → ℕ) (n : P.C → ℕ) : ℕ :=
  count (crystal P G g) (fun v => m v.2) (fun w => n w.2)

section Cover
variable (P : Plan) {G' G : Type} [AddCommGroup G'] [Fintype G'] [DecidableEq G'] [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- If `G'` is mapped onto `G` two to one, the crystal over `G'` is a cover with two sheets of the crystal over `G`. -/
theorem crystal_double (π : G' →+ G) (hπ : Function.Surjective π) (τ : G') (hτ0 : τ ≠ 0) (hker : ∀ x, π x = 0 ↔ x = 0 ∨ x = τ)
    (g : P.B → G') (m : P.A → ℕ) (n : P.C → ℕ) :
    states P G' g m n ≤ states P G (fun e => π (g e)) m n ^ 2 := by
  classical
  have hπτ : π τ = 0 := (hker τ).2 (Or.inr rfl)
  have hττ : τ + τ = 0 := by
    rcases (hker (τ + τ)).1 (by rw [map_add, hπτ, add_zero]) with h | h
    · exact h
    · exact absurd (by simpa using h) hτ0
  let s : G → G' := Function.surjInv hπ
  have hs : ∀ x, π (s x) = x := Function.surjInv_eq hπ
  let sg : G' → ℤˣ := fun y => if y = s (π y) then 1 else -1
  have two : ∀ y, y = s (π y) ∨ y = s (π y) + τ := by
    intro y
    rcases (hker (y - s (π y))).1 (by rw [map_sub, hs, sub_self]) with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (by rw [← h]; abel)
  have sgτ : ∀ z, sg (z + τ) = - sg z := by
    intro z
    have e : π (z + τ) = π z := by rw [map_add, hπτ, add_zero]
    simp only [sg, e]
    rcases two z with h | h
    · rw [if_pos h, if_neg]
      intro h2
      rw [← h] at h2
      exact hτ0 (by simpa using h2)
    · have h1 : ¬ z = s (π z) := fun h2 => hτ0 (by rw [← h2] at h; simpa using h.symm)
      rw [if_neg h1, neg_neg, if_pos]
      nth_rewrite 1 [h]
      rw [add_assoc, hττ, add_zero]
  have sgs : ∀ x, sg (s x) = 1 := fun x => by simp [sg, hs]
  let eG : G' ≃ G × ℤˣ :=
    { toFun := fun y => (π y, sg y)
      invFun := fun p => if p.2 = 1 then s p.1 else s p.1 + τ
      left_inv := by
        intro y
        rcases two y with h | h
        · have : sg y = 1 := if_pos h
          simp only [this, if_true]; exact h.symm
        · have : sg y = -1 := by nth_rewrite 1 [h]; rw [sgτ, sgs]
          simp only [this]; rw [if_neg (by decide)]; exact h.symm
      right_inv := by
        rintro ⟨x, u⟩
        rcases Int.units_eq_one_or u with h | h <;> subst h
        · simp [hs, sgs]
        · simp only [if_neg (show ¬ (-1 : ℤˣ) = 1 by decide)]
          rw [sgτ, sgs, map_add, hπτ, add_zero, hs] }
  let ε : G × P.B → ℤˣ := fun e => sg (s e.1 + g e.2)
  have hstep : ∀ y e, sg (y + g e) = ε (π y, e) * sg y := by
    intro y e
    rcases two y with h | h
    · have h1 : sg y = 1 := if_pos h
      simp only [ε, h1, mul_one, ← h]
    · have h1 : sg y = -1 := by nth_rewrite 1 [h]; rw [sgτ, sgs]
      rw [h1, mul_neg_one]
      show sg (y + g e) = - sg (s (π y) + g e)
      rw [← sgτ]
      congr 1
      nth_rewrite 1 [h]
      abel
  let mv : ∀ X : Type, G' × X ≃ (G × X) × ℤˣ := fun X =>
    (eG.prodCongr (Equiv.refl X)).trans ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl G).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm))
  let i : Iso (crystal P G' g) (lift (crystal P G fun e => π (g e)) ε) :=
    { eL := mv P.A
      eR := mv P.C
      eE := mv P.B
      hl := fun e => rfl
      hr := by
        rintro ⟨y, e⟩
        show ((π (y + g e), P.t e), sg (y + g e)) = ((π y + π (g e), P.t e), ε (π y, e) * sg y)
        rw [map_add, hstep] }
  have h1 := count_iso i (fun v => m v.1.2) (fun w => n w.1.2)
  have h2 := lift_le (crystal P G fun e => π (g e)) ε (fun v => m v.2) (fun w => n w.2)
  unfold states
  exact h1.trans_le h2

theorem crystal_iso (π : G' ≃+ G) (g : P.B → G') (m : P.A → ℕ) (n : P.C → ℕ) : states P G' g m n = states P G (fun e => π (g e)) m n := by
  let i : Iso (crystal P G' g) (crystal P G fun e => π (g e)) :=
    { eL := π.toEquiv.prodCongr (Equiv.refl P.A)
      eR := π.toEquiv.prodCongr (Equiv.refl P.C)
      eE := π.toEquiv.prodCongr (Equiv.refl P.B)
      hl := fun e => rfl
      hr := by
        rintro ⟨y, e⟩
        show (π (y + g e), P.t e) = (π y + π (g e), P.t e)
        rw [map_add] }
  exact count_iso i (fun v => m v.2) (fun w => n w.2)
end Cover

/-- **The cover theorem for crystals.** If `G'` is mapped onto `G` and has `2^k` times as many elements, then the crystal over `G'` has
at most the `2^k`-th power of the number of states of the crystal over `G`. -/
theorem crystal_tower (P : Plan) (m : P.A → ℕ) (n : P.C → ℕ) (k : ℕ) :
    ∀ (G' G : Type) [AddCommGroup G'] [Fintype G'] [DecidableEq G'] [AddCommGroup G] [Fintype G] [DecidableEq G]
      (π : G' →+ G) (_ : Function.Surjective π) (_ : Fintype.card G' = 2 ^ k * Fintype.card G) (g : P.B → G'),
      states P G' g m n ≤ states P G (fun e => π (g e)) m n ^ 2 ^ k := by
  induction k with
  | zero =>
    intro G' G _ _ _ _ _ _ π hπ hc g
    have hb : Function.Bijective π := (Fintype.bijective_iff_surjective_and_card π).2 ⟨hπ, by simpa using hc⟩
    rw [pow_zero, pow_one]
    exact (crystal_iso P (AddEquiv.ofBijective π hb) g m n).le
  | succ k ih =>
    intro G' G _ _ _ _ _ _ π hπ hc g
    classical
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    -- an element of order two in the kernel
    have hcard : Nat.card G' = Nat.card G * Nat.card π.ker := by
      rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup π.ker]
      congr 1
      exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hπ).toEquiv
    have hker : Nat.card π.ker = 2 ^ (k + 1) := by
      have hG : 0 < Nat.card G := Nat.card_pos
      rw [Nat.card_eq_fintype_card, hc, ← Nat.card_eq_fintype_card, mul_comm] at hcard
      exact (Nat.eq_of_mul_eq_mul_left hG hcard).symm
    obtain ⟨⟨τ, hτ⟩, hord⟩ := exists_prime_addOrderOf_dvd_card' (G := π.ker) 2 (by rw [hker]; exact dvd_pow_self 2 (Nat.succ_ne_zero k))
    have hτ2 : addOrderOf τ = 2 := by rw [← hord]; exact (AddSubgroup.addOrderOf_mk τ hτ).symm
    have hτ0 : τ ≠ 0 := by
      intro h0
      rw [h0, addOrderOf_zero] at hτ2
      exact absurd hτ2 (by norm_num)
    have hττ : 2 • τ = 0 := by rw [← hτ2]; exact addOrderOf_nsmul_eq_zero τ
    let H : AddSubgroup G' := AddSubgroup.zmultiples τ
    have hH : ∀ x, x ∈ H ↔ x = 0 ∨ x = τ := by
      intro x
      constructor
      · intro hx
        obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
        rcases Int.even_or_odd' n with ⟨m, h | h⟩
        · left; rw [h, mul_comm, mul_zsmul, show (2 : ℤ) • τ = 0 by exact_mod_cast hττ, zsmul_zero]
        · right; rw [h, add_zsmul, one_zsmul, mul_comm, mul_zsmul, show (2 : ℤ) • τ = 0 by exact_mod_cast hττ, zsmul_zero, zero_add]
      · rintro (h | h)
        · rw [h]; exact H.zero_mem
        · rw [h]; exact AddSubgroup.mem_zmultiples τ
    let Q := G' ⧸ H
    have : Fintype Q := Fintype.ofFinite Q
    let q : G' →+ Q := QuotientAddGroup.mk' H
    have hq : Function.Surjective q := QuotientAddGroup.mk'_surjective H
    have hqk : ∀ x, q x = 0 ↔ x = 0 ∨ x = τ := fun x => by rw [← hH]; exact QuotientAddGroup.eq_zero_iff x
    have hle : ∀ x ∈ H, π x = 0 := by
      intro x hx
      rcases (hH x).1 hx with h | h
      · rw [h, map_zero]
      · rw [h]; exact hτ
    let ρ : Q →+ G := QuotientAddGroup.lift H π hle
    have hρ : ∀ x, ρ (q x) = π x := fun x => rfl
    have hρs : Function.Surjective ρ := fun y => by obtain ⟨x, hx⟩ := hπ y; exact ⟨q x, by rw [hρ, hx]⟩
    have hQ : Fintype.card Q = 2 ^ k * Fintype.card G := by
      have h1 : Nat.card G' = Nat.card Q * Nat.card H := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
      have h2 : Nat.card H = 2 := by rw [show Nat.card H = addOrderOf τ from Nat.card_zmultiples τ, hτ2]
      rw [h2, Nat.card_eq_fintype_card, hc, Nat.card_eq_fintype_card] at h1
      have : Fintype.card Q * 2 = (2 ^ k * Fintype.card G) * 2 := by rw [← h1]; ring
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) this
    have s1 := crystal_double P q hq τ hτ0 hqk g m n
    have s2 := ih Q G ρ hρs hQ (fun e => q (g e))
    calc states P G' g m n ≤ states P Q (fun e => q (g e)) m n ^ 2 := s1
      _ ≤ (states P G (fun e => ρ (q (g e))) m n ^ 2 ^ k) ^ 2 := Nat.pow_le_pow_left s2 2
      _ = states P G (fun e => π (g e)) m n ^ 2 ^ (k + 1) := by rw [← pow_mul, ← pow_succ]; rfl

/-! ### Crystals wound on a thread -/
/-- the closed box with `M` cells along each of the `d` directions; the bonds of the kind `e` lead `g e` cells further -/
def box (P : Plan) {d : ℕ} (g : P.B → Fin d → ℤ) (M : ℕ) [NeZero M] (m : P.A → ℕ) (n : P.C → ℕ) : ℕ :=
  states P (Fin d → ZMod M) (fun e i => ((g e i : ℤ) : ZMod M)) m n

/-- the closed thread with `N` cells: a step in the direction `i` leads `p i` cells further -/
def thread (P : Plan) {d : ℕ} (g : P.B → Fin d → ℤ) (p : Fin d → ℤ) (N : ℕ) [NeZero N] (m : P.A → ℕ) (n : P.C → ℕ) : ℕ :=
  states P (ZMod N) (fun e => ((∑ i, p i * g e i : ℤ) : ZMod N)) m n

/-- the projection of the box onto the thread, `x ↦ p 0 * x 0 + … + p (d-1) * x (d-1)` -/
def wind {d N M : ℕ} (h : N ∣ M) (p : Fin d → ℤ) : (Fin d → ZMod M) →+ ZMod N where
  toFun x := ∑ i, ((p i : ℤ) : ZMod N) * ZMod.castHom h (ZMod N) (x i)
  map_zero' := by simp
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, map_add, mul_add]

/-- **The thread.** `p` are `d` whole numbers, one of them odd. The box with `2^(j+k)` cells along each side has at most the
`2^((j+k)d-j)`-th power of the number of states of the closed thread with `2^j` cells. (The exponent is the quotient of the numbers of cells.) -/
theorem box_le_thread (P : Plan) {d : ℕ} (g : P.B → Fin d → ℤ) (p : Fin d → ℤ) (i₀ : Fin d) (hp : Odd (p i₀)) (j k : ℕ) (m : P.A → ℕ) (n : P.C → ℕ) :
    box P g (2 ^ (j + k)) m n ≤ thread P g p (2 ^ j) m n ^ 2 ^ ((j + k) * d - j) := by
  have hdvd : 2 ^ j ∣ 2 ^ (j + k) := pow_dvd_pow 2 (Nat.le_add_right j k)
  have hsurj : Function.Surjective (wind hdvd p) := by
    intro y
    have hu : IsUnit ((p i₀ : ℤ) : ZMod (2 ^ j)) := by
      have h1 : IsCoprime (p i₀) ((2 ^ j : ℕ) : ℤ) := by
        push_cast
        obtain ⟨c, hc⟩ := hp
        exact IsCoprime.pow_right ⟨1, -c, by rw [hc]; ring⟩
      obtain ⟨a, b, hab⟩ := h1
      refine IsUnit.of_mul_eq_one ((a : ℤ) : ZMod (2 ^ j)) ?_
      have h2 : ((a * p i₀ + b * ((2 ^ j : ℕ) : ℤ) : ℤ) : ZMod (2 ^ j)) = ((1 : ℤ) : ZMod (2 ^ j)) := by rw [hab]
      rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero, Int.cast_one] at h2
      rw [mul_comm]; exact h2
    obtain ⟨u, hu⟩ := hu
    obtain ⟨z, hz⟩ := ZMod.castHom_surjective hdvd ((↑u⁻¹ : ZMod (2 ^ j)) * y)
    refine ⟨Pi.single i₀ z, ?_⟩
    show ∑ i, ((p i : ℤ) : ZMod (2 ^ j)) * ZMod.castHom hdvd (ZMod (2 ^ j)) ((Pi.single i₀ z : Fin d → ZMod (2 ^ (j + k))) i) = y
    rw [Finset.sum_eq_single i₀]
    · rw [Pi.single_eq_same, hz, ← hu, ← mul_assoc, Units.mul_inv, one_mul]
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi, map_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hd : 1 ≤ d := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) i₀.2)
  have hexp : j ≤ (j + k) * d := le_trans (Nat.le_add_right j k) (Nat.le_mul_of_pos_right _ hd)
  have hcard : Fintype.card (Fin d → ZMod (2 ^ (j + k))) = 2 ^ ((j + k) * d - j) * Fintype.card (ZMod (2 ^ j)) := by
    rw [Fintype.card_fun, ZMod.card, ZMod.card, Fintype.card_fin, ← pow_mul, ← pow_add, Nat.sub_add_cancel hexp]
  have := crystal_tower P m n ((j + k) * d - j) (Fin d → ZMod (2 ^ (j + k))) (ZMod (2 ^ j)) (wind hdvd p) hsurj hcard (fun e i => ((g e i : ℤ) : ZMod (2 ^ (j + k))))
  have hw : (fun e => wind hdvd p (fun i => ((g e i : ℤ) : ZMod (2 ^ (j + k))))) = fun e => ((∑ i, p i * g e i : ℤ) : ZMod (2 ^ j)) := by
    funext e
    show ∑ i, ((p i : ℤ) : ZMod (2 ^ j)) * ZMod.castHom hdvd (ZMod (2 ^ j)) ((g e i : ℤ) : ZMod (2 ^ (j + k))) = _
    rw [Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_intCast, Int.cast_mul]
  rw [hw] at this
  exact this

/-! ### The two crystals of ice -/
/-- Cubic ice: one black and one white oxygen in a cell, four bonds. The black one is joined to the white ones in the cells `x`, `x+e₁`, `x+e₂`, `x+e₃`. -/
def cubicIce : Plan where
  A := Unit
  C := Unit
  B := Fin 4
  s := fun _ => ()
  t := fun _ => ()
def cubicStep : Fin 4 → Fin 3 → ℤ := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

/-- Ordinary (hexagonal) ice: four oxygens in a cell, black `A₁` (0) and `B₂` (1), white `B₁` (0) and `A₂` (1). Two layers of puckered rings of six, one the mirror image of the other:
`A₁` is joined to `B₁` in the cells `x`, `x+e₁`, `x+e₂` and to `A₂` above it in the cell `x`; `B₂` is joined to `A₂` in the cells `x`, `x-e₁`, `x-e₂` and to `B₁` above it in the cell `x+e₃`. -/
def hexIce : Plan where
  A := Fin 2
  C := Fin 2
  B := Fin 8
  s := ![0, 0, 0, 0, 1, 1, 1, 1]
  t := ![0, 0, 0, 1, 1, 1, 1, 0]
def hexStep : Fin 8 → Fin 3 → ℤ := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 0], ![0, 0, 0], ![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]]

/-- every oxygen has four bonds -/
theorem four_bonds : (∀ a, (univ.filter fun e => cubicIce.s e = a).card = 4) ∧ (∀ c, (univ.filter fun e => cubicIce.t e = c).card = 4) ∧
    (∀ a, (univ.filter fun e => hexIce.s e = a).card = 4) ∧ ∀ c, (univ.filter fun e => hexIce.t e = c).card = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- **Ice on a thread.** The number of arrangements that satisfy the ice rule in the closed box with `2^(j+k)` cells along each side
is at most the `2^((j+k)·3-j)`-th power of the number for the closed thread with `2^j` cells. For cubic and for hexagonal ice, and for all whole numbers `p`, one of them odd. -/
theorem ice_le (p : Fin 3 → ℤ) (i₀ : Fin 3) (hp : Odd (p i₀)) (j k : ℕ) :
    box cubicIce cubicStep (2 ^ (j + k)) (fun _ => 2) (fun _ => 2) ≤ thread cubicIce cubicStep p (2 ^ j) (fun _ => 2) (fun _ => 2) ^ 2 ^ ((j + k) * 3 - j) ∧
    box hexIce hexStep (2 ^ (j + k)) (fun _ => 2) (fun _ => 2) ≤ thread hexIce hexStep p (2 ^ j) (fun _ => 2) (fun _ => 2) ^ 2 ^ ((j + k) * 3 - j) :=
  ⟨box_le_thread cubicIce cubicStep p i₀ hp j k _ _, box_le_thread hexIce hexStep p i₀ hp j k _ _⟩

end Ice
#print axioms Ice.lift_le
#print axioms Ice.crystal_double
#print axioms Ice.crystal_tower
#print axioms Ice.box_le_thread
#print axioms Ice.four_bonds
#print axioms Ice.ice_le
