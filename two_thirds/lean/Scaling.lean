import Windows
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import CircleTheorem

/-
  The scaling function of a magnet, fenced in by two numbers. For Lean 4 with Mathlib (checked with version 4.33.0 of both). 27 December 2026.
  Covering.lean, Walls.lean, Windows.lean and CircleTheorem.lean have to be compiled before.

  THE SETTING. `Net` (in Covering.lean) is a finite network of atoms and bonds. Every bond e has a coupling K e ≥ 0, divided by the temperature. `total N σ` is the sum of all spins of the
  state σ, and `mean N K F` is the mean value of F in thermal equilibrium without a field. So `mean N K fun σ => exp (h * total N σ)` is the ratio Z(h) / Z(0) of the partition functions
  with and without a field h on every atom.

  THE THEOREMS
    `Magnet.ghs`            The third cumulant of the magnetization is not positive in a field h ≥ 0 (Griffiths, Hurst and Sherman 1970), for any weights w ≥ 0 of the atoms.
    `Magnet.gauss_upper`    So ⟨exp (h S)⟩ ≤ exp (h² ⟨S²⟩ / 2) (Newman 1975).
    `Magnet.product`        ⟨exp (h S)⟩² is the product of 1 + w sinh² h over the zeros of the partition function, with real numbers w ≥ 1. This uses the circle theorem (CircleTheorem.lean).
    `Magnet.weights_moments` The sum of the numbers w is A = ⟨S²⟩, and the sum of their squares is (4 A + 3 A² - B) / 6 with B = ⟨S⁴⟩.
    `Magnet.window`         For every field h, with m = √((4 A + 3 A² - B) / 12):
                              cosh (h √A) ≤ 1 + (A² / B) (cosh (h √(B / A)) - 1) ≤ ⟨exp (h S)⟩ ≤ (1 + m sinh² h) exp ((A / 2 - m) sinh² h),   and   ⟨exp (h S)⟩ ≤ exp (h² A / 2).
    `Magnet.circle_lower`   With V = (4 A + 3 A² - B) / 6:  (1 + sinh² h · V / A) ^ (A² / (2 V)) ≤ ⟨exp (h S)⟩.
    `Magnet.window_limit`   The same for the limit of any sequence of networks at any temperatures, if A → ∞ and B / A² → q < 3: the number q alone fences in the limit of ⟨exp (t S / √A)⟩.
    `Magnet.ring_two_levels`, `Magnet.ring_zeros`   The function 2 exp (-M a / 2) cosh (M ρ) of a ring with two levels, and the zeros of cosh √(μ² + ξ²).

  There is no `sorry`. The last lines print the axioms: only propext, Classical.choice and Quot.sound.
  WHAT A READER HAS TO CHECK: the definitions `Net`, `sp`, `Z` (Covering.lean), `num`, `mean` (Windows.lean), `total`, and the statements of the theorems.
  NOT CHECKED HERE: the theorems of the paper on long boxes (they need the levels of the transfer matrix in the limit of large cross-sections), and every measured number.
  Made with Claude, an AI model by Anthropic.
-/
set_option linter.unusedSectionVars false

namespace Magnet
open Finset

/-! ### 1. Probabilities are positive: limits from below -/
/-- moments of a finite distribution: `E X^(2n+2) ≥ E X² · (E X⁴ / E X²)^n` -/
theorem moments_lower {ι : Type} [Fintype ι] (p X : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hA : 0 < ∑ i, p i * X i ^ 2) (n : ℕ) :
    (∑ i, p i * X i ^ 2) * ((∑ i, p i * X i ^ 4) / ∑ i, p i * X i ^ 2) ^ n ≤ ∑ i, p i * X i ^ (2 * (n + 1)) := by
  set A := ∑ i, p i * X i ^ 2 with hAdef
  have h := Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun i => p i * X i ^ 2 / A) (fun i => X i ^ 2)
    (fun i _ => div_nonneg (mul_nonneg (hp i) (sq_nonneg _)) hA.le) (by rw [← Finset.sum_div, ← hAdef, div_self hA.ne']) (fun i _ => sq_nonneg _) n
  have e1 : ∑ i, p i * X i ^ 2 / A * X i ^ 2 = (∑ i, p i * X i ^ 4) / A := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, p i * X i ^ 2 / A * (X i ^ 2) ^ n = (∑ i, p i * X i ^ (2 * (n + 1))) / A := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by rw [← pow_mul]; ring
  rw [e1, e2, le_div_iff₀ hA] at h
  linarith

/-- **The lower limit from the second and the fourth moment**, for every finite distribution. -/
theorem cosh_lower {ι : Type} [Fintype ι] (p X : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (hA : 0 < ∑ i, p i * X i ^ 2) (t : ℝ) :
    1 + (∑ i, p i * X i ^ 2) ^ 2 / (∑ i, p i * X i ^ 4) * (Real.cosh (t * √((∑ i, p i * X i ^ 4) / ∑ i, p i * X i ^ 2)) - 1) ≤ ∑ i, p i * Real.cosh (t * X i) := by
  set A := ∑ i, p i * X i ^ 2 with hAdef
  set B := ∑ i, p i * X i ^ 4 with hBdef
  have hB : 0 < B := by
    have h := moments_lower p X hp hA 1
    rw [← hAdef, ← hBdef, pow_one, mul_div_cancel₀ _ hA.ne'] at h
    have h0 := moments_lower p X hp hA 0
    -- `B > 0` because some `p i * X i ^ 2` is positive
    have : ∃ i ∈ Finset.univ, 0 < p i * X i ^ 2 := by
      by_contra hc
      exact absurd (Finset.sum_nonpos fun i hi => not_lt.mp fun h => hc ⟨i, hi, h⟩) (not_le.mpr hA)
    obtain ⟨i, _, hi⟩ := this
    have hpi : 0 < p i := (hp i).lt_of_ne fun h => by rw [← h] at hi; simp at hi
    have hxi : 0 < X i ^ 2 := pos_of_mul_pos_right hi hpi.le
    refine lt_of_lt_of_le (mul_pos hpi (by have := mul_pos hxi hxi; calc (0:ℝ) < X i ^ 2 * X i ^ 2 := this
                                                                      _ = X i ^ 4 := by ring)) (Finset.single_le_sum (f := fun j => p j * X j ^ 4) (fun j _ => mul_nonneg (hp j) (by positivity)) (Finset.mem_univ i))
  have hq : 0 < B / A := div_pos hB hA
  -- both sides as series
  have hR : HasSum (fun n : ℕ => ∑ i, p i * ((t * X i) ^ (2 * n) / ((2 * n).factorial : ℝ))) (∑ i, p i * Real.cosh (t * X i)) :=
    hasSum_sum fun i _ => (Real.hasSum_cosh (t * X i)).mul_left (p i)
  have hc := (Real.hasSum_cosh (t * √(B / A))).mul_left (A ^ 2 / B)
  have hd : HasSum (fun n : ℕ => if n = 0 then (1 - A ^ 2 / B) else 0) (1 - A ^ 2 / B) := by
    simpa using hasSum_ite_eq 0 (1 - A ^ 2 / B)
  have hL := hd.add hc
  have e : 1 + A ^ 2 / B * (Real.cosh (t * √(B / A)) - 1) = 1 - A ^ 2 / B + A ^ 2 / B * Real.cosh (t * √(B / A)) := by ring
  rw [e]
  refine hasSum_le (fun n => ?_) hL hR
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [h1]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    have hm := moments_lower p X hp hA m
    have e1 : ∑ i, p i * ((t * X i) ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ)) = t ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ) * ∑ i, p i * X i ^ (2 * (m + 1)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring
    have e2 : A ^ 2 / B * ((t * √(B / A)) ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ)) = t ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ) * (A * (B / A) ^ m) := by
      rw [mul_pow, pow_mul (√(B / A)), Real.sq_sqrt hq.le, pow_succ (B / A) m]
      field_simp
    simp only [Nat.succ_eq_add_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, zero_add]
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hm (div_nonneg (by rw [pow_mul]; positivity) (by positivity))

/-- the lower limit is itself at least `cosh`, the function of a magnet that has only two states -/
theorem lower_ge_cosh (A B t : ℝ) (hA : 0 < A) (hB : 0 < B) (h : A ^ 2 ≤ B) : Real.cosh (t * √A) ≤ 1 + A ^ 2 / B * (Real.cosh (t * √(B / A)) - 1) := by
  have hq : 0 < B / A := div_pos hB hA
  have hd : HasSum (fun n : ℕ => if n = 0 then (1 - A ^ 2 / B) else 0) (1 - A ^ 2 / B) := by
    simpa using hasSum_ite_eq 0 (1 - A ^ 2 / B)
  have e : 1 + A ^ 2 / B * (Real.cosh (t * √(B / A)) - 1) = 1 - A ^ 2 / B + A ^ 2 / B * Real.cosh (t * √(B / A)) := by ring
  rw [e]
  refine hasSum_le (fun n => ?_) (Real.hasSum_cosh (t * √A)) (hd.add ((Real.hasSum_cosh (t * √(B / A))).mul_left (A ^ 2 / B)))
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    have hAB : A ≤ B / A := by rw [le_div_iff₀ hA]; nlinarith
    have e2 : A ^ 2 / B * ((t * √(B / A)) ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ)) = t ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ) * (A * (B / A) ^ m) := by
      rw [mul_pow, pow_mul (√(B / A)), Real.sq_sqrt hq.le, pow_succ (B / A) m]
      field_simp
    have e1 : (t * √A) ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ) = t ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ) * (A * A ^ m) := by
      rw [mul_pow, pow_mul (√A), Real.sq_sqrt hA.le, pow_succ A m]; ring
    simp only [Nat.succ_eq_add_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, zero_add]
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le hAB m) hA.le) (div_nonneg (by rw [pow_mul]; positivity) (by positivity))

/-! ### 2. The magnet in a field: the inequality of Griffiths, Hurst and Sherman -/
section cone
variable {V : Type} [Fintype V] [DecidableEq V]

theorem good_smul {f : (V → Four) → ℝ} (hf : Good f) {c : ℝ} (hc : 0 ≤ c) : Good fun τ => c * f τ := by
  intro n
  have : ∑ τ : V → Four, (∏ v, ∏ j, turn j (τ v) ^ n v j) * (c * f τ) = c * ∑ τ : V → Four, (∏ v, ∏ j, turn j (τ v) ^ n v j) * f τ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring
  rw [this]
  exact mul_nonneg hc (hf n)

theorem good_total {f : (V → Four) → ℝ} (hf : Good f) (j : Fin 4) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) : Good fun τ => f τ * ∑ v, w v * turn j (τ v) := by
  suffices h : ∀ s : Finset V, Good fun τ : V → Four => f τ * ∑ v ∈ s, w v * turn j (τ v) from h univ
  intro s
  induction s using Finset.induction with
  | empty => intro n; simp
  | insert v s hv ih =>
    intro n
    refine (good_add (good_smul (good_turn hf j v) (hw v)) ih n).trans_eq (Finset.sum_congr rfl fun τ _ => ?_)
    beta_reduce
    rw [Finset.sum_insert hv]
    ring

theorem good_turn_pow {f : (V → Four) → ℝ} (hf : Good f) (j : Fin 4) (p : V) (m : ℕ) : Good fun τ => f τ * turn j (τ p) ^ m := by
  induction m with
  | zero => simpa using hf
  | succ m ih =>
    intro n
    refine (good_turn ih j p n).trans_eq (Finset.sum_congr rfl fun τ _ => ?_)
    ring

theorem good_field_one {f : (V → Four) → ℝ} (hf : Good f) (p : V) {c : ℝ} (hc : 0 ≤ c) : Good fun τ => f τ * Real.exp (c * turn 0 (τ p)) := by
  intro n
  have h : ∀ τ ∈ (Finset.univ : Finset (V → Four)), HasSum (fun m : ℕ => (∏ v, ∏ j, turn j (τ v) ^ n v j) * (f τ * ((c * turn 0 (τ p)) ^ m / (m.factorial : ℝ))))
      ((∏ v, ∏ j, turn j (τ v) ^ n v j) * (f τ * Real.exp (c * turn 0 (τ p)))) := by
    intro τ _
    rw [Real.exp_eq_exp_ℝ]
    exact ((NormedSpace.expSeries_div_hasSum_exp (c * turn 0 (τ p))).mul_left _).mul_left _
  refine (hasSum_sum h).nonneg fun m => ?_
  have : ∑ τ : V → Four, (∏ v, ∏ j, turn j (τ v) ^ n v j) * (f τ * ((c * turn 0 (τ p)) ^ m / (m.factorial : ℝ))) =
      c ^ m / (m.factorial : ℝ) * ∑ τ : V → Four, (∏ v, ∏ j, turn j (τ v) ^ n v j) * (f τ * turn 0 (τ p) ^ m) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by rw [mul_pow]; ring
  rw [this]
  exact mul_nonneg (by positivity) (good_turn_pow hf 0 p m n)

theorem good_field {f : (V → Four) → ℝ} (hf : Good f) (c : V → ℝ) (hc : ∀ v, 0 ≤ c v) : Good fun τ => f τ * ∏ v, Real.exp (c v * turn 0 (τ v)) := by
  suffices h : ∀ s : Finset V, Good fun τ : V → Four => f τ * ∏ v ∈ s, Real.exp (c v * turn 0 (τ v)) from h univ
  intro s
  induction s using Finset.induction with
  | empty => simpa using hf
  | insert v s hv ih =>
    intro n
    refine (good_field_one ih v (hc v) n).trans_eq (Finset.sum_congr rfl fun τ _ => ?_)
    beta_reduce
    rw [Finset.prod_insert hv]
    ring

end cone

/-- the magnetization of a state, with a weight for every atom -/
noncomputable def smag (N : Net) (w : N.V → ℝ) (σ : N.V → ℤˣ) : ℝ := ∑ v, w v * sp (σ v)
/-- the sum over all states of `S^n exp (h S)`, where `S` is the magnetization -/
noncomputable def mom (N : Net) (K : N.E → ℝ) (w : N.V → ℝ) (n : ℕ) (h : ℝ) : ℝ := num N K fun σ => smag N w σ ^ n * Real.exp (h * smag N w σ)

section field
variable (N : Net) (K : N.E → ℝ) (w : N.V → ℝ)

theorem quad_four (f₁ f₂ f₃ f₄ : (N.V → ℤˣ) → ℝ) :
    quad N K (fun τ => f₁ (fun v => (τ v).1.1) * f₂ (fun v => (τ v).1.2) * (f₃ (fun v => (τ v).2.1) * f₄ fun v => (τ v).2.2)) = num N K f₁ * num N K f₂ * (num N K f₃ * num N K f₄) := by
  rw [← two_prod, ← two_prod, ← four_prod]

theorem turn_total (j : Fin 4) (τ : N.V → Four) : ∑ v, w v * turn j (τ v) =
    match j with
    | 0 => (smag N w (fun v => (τ v).1.1) + smag N w (fun v => (τ v).1.2) + smag N w (fun v => (τ v).2.1) + smag N w fun v => (τ v).2.2) / 2
    | 1 => (smag N w (fun v => (τ v).1.1) + smag N w (fun v => (τ v).1.2) - smag N w (fun v => (τ v).2.1) - smag N w fun v => (τ v).2.2) / 2
    | 2 => (smag N w (fun v => (τ v).1.1) - smag N w (fun v => (τ v).1.2) + smag N w (fun v => (τ v).2.1) - smag N w fun v => (τ v).2.2) / 2
    | 3 => (smag N w (fun v => (τ v).2.1) - smag N w (fun v => (τ v).2.2) - smag N w (fun v => (τ v).1.1) + smag N w fun v => (τ v).1.2) / 2 := by
  fin_cases j <;> simp only [turn, tt, qq, smag] <;> rw [eq_div_iff (two_ne_zero)] <;>
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] <;> exact Finset.sum_congr rfl fun v _ => by ring

/-- **The third cumulant is not positive** (Griffiths, Hurst and Sherman 1970), for the total magnetization in a field `h ≥ 0`. -/
theorem ghs (hK : ∀ e, 0 ≤ K e) (hw : ∀ v, 0 ≤ w v) (h : ℝ) (hh : 0 ≤ h) :
    mom N K w 3 h * mom N K w 0 h ^ 2 - 3 * mom N K w 2 h * mom N K w 1 h * mom N K w 0 h + 2 * mom N K w 1 h ^ 3 ≤ 0 := by
  have g := good_total (good_total (good_total (good_field (good_bonds N.a N.b K hK) (fun v => 2 * h * w v) fun v => by have := hw v; positivity) 1 w hw) 2 w hw) 3 w hw (fun _ _ => 0)
  let E : ℕ → (N.V → ℤˣ) → ℝ := fun n σ => smag N w σ ^ n * Real.exp (h * smag N w σ)
  let pr : ℕ → ℕ → ℕ → ℕ → ℝ := fun a b c d => quad N K fun τ => E a (fun v => (τ v).1.1) * E b (fun v => (τ v).1.2) * (E c (fun v => (τ v).2.1) * E d fun v => (τ v).2.2)
  have hp : ∀ a b c d, pr a b c d = mom N K w a h * mom N K w b h * (mom N K w c h * mom N K w d h) := fun a b c d => quad_four N K (E a) (E b) (E c) (E d)
  have key : ∑ τ : N.V → Four, (∏ v, ∏ j, turn j (τ v) ^ (0 : ℕ)) * ((∏ e, Real.exp (K e * inner4 (τ (N.a e)) (τ (N.b e)))) * (∏ v, Real.exp (2 * h * w v * turn 0 (τ v))) *
      (∑ v, w v * turn 1 (τ v)) * (∑ v, w v * turn 2 (τ v)) * ∑ v, w v * turn 3 (τ v)) =
      1 / 8 * (-(pr 3 0 0 0 + pr 0 3 0 0 + pr 0 0 3 0 + pr 0 0 0 3) + (pr 2 1 0 0 + pr 2 0 1 0 + pr 2 0 0 1 + pr 1 2 0 0 + pr 0 2 1 0 + pr 0 2 0 1 + pr 1 0 2 0 + pr 0 1 2 0 + pr 0 0 2 1
        + pr 1 0 0 2 + pr 0 1 0 2 + pr 0 0 1 2) - 2 * (pr 1 1 1 0 + pr 1 1 0 1 + pr 1 0 1 1 + pr 0 1 1 1)) := by
    simp only [pr, quad, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hE : ∏ v, Real.exp (2 * h * w v * turn 0 (τ v)) = Real.exp (h * smag N w fun v => (τ v).1.1) * Real.exp (h * smag N w fun v => (τ v).1.2) *
        (Real.exp (h * smag N w fun v => (τ v).2.1) * Real.exp (h * smag N w fun v => (τ v).2.2)) := by
      rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      have := turn_total N w 0 τ
      simp only at this
      have e : ∑ v, 2 * h * w v * turn 0 (τ v) = 2 * h * ∑ v, w v * turn 0 (τ v) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
      rw [e, this]; ring
    have h1 := turn_total N w 1 τ
    have h2 := turn_total N w 2 τ
    have h3 := turn_total N w 3 τ
    simp only at h1 h2 h3
    rw [hE, h1, h2, h3]
    simp only [pow_zero, Finset.prod_const_one, one_mul, E, pow_one]
    ring
  beta_reduce at g
  rw [key] at g
  simp only [hp] at g
  have h0 : 0 < mom N K w 0 h := by
    unfold mom num
    refine Finset.sum_pos (fun σ _ => ?_) Finset.univ_nonempty
    simp only [pow_zero, one_mul]
    positivity
  set A0 := mom N K w 0 h
  set A1 := mom N K w 1 h
  set A2 := mom N K w 2 h
  set A3 := mom N K w 3 h
  have : 0 ≤ A0 * -(A3 * A0 ^ 2 - 3 * A2 * A1 * A0 + 2 * A1 ^ 3) := by
    refine le_trans ?_ (le_of_eq (show 2 * (1 / 8 * (-(A3 * A0 * (A0 * A0) + A0 * A3 * (A0 * A0) + A0 * A0 * (A3 * A0) + A0 * A0 * (A0 * A3)) + (A2 * A1 * (A0 * A0) + A2 * A0 * (A1 * A0) + A2 * A0 * (A0 * A1)
      + A1 * A2 * (A0 * A0) + A0 * A2 * (A1 * A0) + A0 * A2 * (A0 * A1) + A1 * A0 * (A2 * A0) + A0 * A1 * (A2 * A0) + A0 * A0 * (A2 * A1) + A1 * A0 * (A0 * A2) + A0 * A1 * (A0 * A2) + A0 * A0 * (A1 * A2))
      - 2 * (A1 * A1 * (A1 * A0) + A1 * A1 * (A0 * A1) + A1 * A0 * (A1 * A1) + A0 * A1 * (A1 * A1)))) = _ by ring))
    exact mul_nonneg zero_le_two g
  have := nonneg_of_mul_nonneg_right this h0
  linarith

end field


/-! ### 3. The bell curve is an upper limit (Newman 1975), from the inequality of Griffiths, Hurst and Sherman -/
section gauss
variable (N : Net) (K : N.E → ℝ) (w : N.V → ℝ)

theorem mom_deriv (n : ℕ) (h : ℝ) : HasDerivAt (mom N K w n) (mom N K w (n + 1) h) h := by
  have key : ∀ σ ∈ (Finset.univ : Finset (N.V → ℤˣ)), HasDerivAt (fun h => smag N w σ ^ n * Real.exp (h * smag N w σ) * ∏ e, Real.exp (K e * (sp (σ (N.a e)) * sp (σ (N.b e)))))
      (smag N w σ ^ (n + 1) * Real.exp (h * smag N w σ) * ∏ e, Real.exp (K e * (sp (σ (N.a e)) * sp (σ (N.b e))))) h := by
    intro σ _
    have h1 := (((((hasDerivAt_id h).mul_const (smag N w σ)).exp).const_mul (smag N w σ ^ n)).mul_const (∏ e, Real.exp (K e * (sp (σ (N.a e)) * sp (σ (N.b e))))))
    refine h1.congr_deriv ?_
    simp only [id, one_mul]
    ring
  exact HasDerivAt.fun_sum key

theorem mom_pos (h : ℝ) : 0 < mom N K w 0 h := by
  unfold mom num
  refine Finset.sum_pos (fun σ _ => ?_) Finset.univ_nonempty
  simp only [pow_zero, one_mul]
  positivity

theorem mom_flip (n : ℕ) (h : ℝ) : mom N K w n (-h) = (-1) ^ n * mom N K w n h := by
  unfold mom num
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft (fun _ => -1 : N.V → ℤˣ))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hs : smag N w ((Equiv.mulLeft (fun _ => -1 : N.V → ℤˣ)) σ) = -smag N w σ := by
    unfold smag
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Equiv.coe_mulLeft, Pi.mul_apply, sp_mul, sp_neg_one]
    ring
  beta_reduce
  rw [hs]
  simp only [Equiv.coe_mulLeft, Pi.mul_apply, sp_mul, sp_neg_one]
  have e1 : ∀ x y : ℝ, -1 * x * (-1 * y) = x * y := fun x y => by ring
  simp only [e1, neg_mul_neg]
  rw [neg_pow]
  ring

theorem mom_odd_zero (n : ℕ) (hn : Odd n) : mom N K w n 0 = 0 := by
  have h := mom_flip N K w n 0
  rw [neg_zero, hn.neg_one_pow] at h
  linarith

/-- **The bell curve is an upper limit** at every field: `⟨exp (h S)⟩ ≤ exp (h² ⟨S²⟩ / 2)`. -/
theorem gauss_upper (hK : ∀ e, 0 ≤ K e) (hw : ∀ v, 0 ≤ w v) (h : ℝ) :
    mom N K w 0 h ≤ mom N K w 0 0 * Real.exp (h ^ 2 / 2 * (mom N K w 2 0 / mom N K w 0 0)) := by
  suffices H : ∀ h : ℝ, 0 ≤ h → mom N K w 0 h ≤ mom N K w 0 0 * Real.exp (h ^ 2 / 2 * (mom N K w 2 0 / mom N K w 0 0)) by
    rcases le_total 0 h with h0 | h0
    · exact H h h0
    · have := H (-h) (neg_nonneg.mpr h0)
      rwa [mom_flip, pow_zero, one_mul, neg_sq] at this
  clear h
  have hp := mom_pos N K w
  have hd := mom_deriv N K w
  set v := mom N K w 2 0 / mom N K w 0 0 with hv
  have m1 : mom N K w 1 0 = 0 := mom_odd_zero N K w 1 odd_one
  -- the variance falls with the field
  have dphi : ∀ h, HasDerivAt (fun h => (mom N K w 2 h * mom N K w 0 h - mom N K w 1 h ^ 2) / mom N K w 0 h ^ 2)
      ((mom N K w 3 h * mom N K w 0 h ^ 2 - 3 * mom N K w 2 h * mom N K w 1 h * mom N K w 0 h + 2 * mom N K w 1 h ^ 3) / mom N K w 0 h ^ 3) h := by
    intro h
    have h1 := (((hd 2 h).mul (hd 0 h)).sub ((hd 1 h).pow 2)).div ((hd 0 h).pow 2) (pow_ne_zero 2 (hp h).ne')
    refine h1.congr_deriv ?_
    have := (hp h).ne'
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, zero_add]
    field_simp
    push_cast
    ring
  have phi_anti : AntitoneOn (fun h => (mom N K w 2 h * mom N K w 0 h - mom N K w 1 h ^ 2) / mom N K w 0 h ^ 2) (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun h _ => (dphi h).continuousAt.continuousWithinAt) (fun h _ => (dphi h).differentiableAt.differentiableWithinAt) fun h hh => ?_
    rw [interior_Ici, Set.mem_Ioi] at hh
    rw [(dphi h).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (ghs N K w hK hw h hh.le) (pow_nonneg (hp h).le 3)
  have phi_le : ∀ h : ℝ, 0 ≤ h → (mom N K w 2 h * mom N K w 0 h - mom N K w 1 h ^ 2) / mom N K w 0 h ^ 2 ≤ v := by
    intro h hh
    refine (phi_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hh) hh).trans_eq ?_
    beta_reduce
    rw [m1, hv]
    have := (hp 0).ne'
    field_simp
    ring
  -- the magnetization lies below its tangent
  have dg : ∀ h, HasDerivAt (fun h => v * h - mom N K w 1 h / mom N K w 0 h) (v - (mom N K w 2 h * mom N K w 0 h - mom N K w 1 h ^ 2) / mom N K w 0 h ^ 2) h := by
    intro h
    have h1 := ((hasDerivAt_id h).const_mul v).sub ((hd 1 h).div (hd 0 h) (hp h).ne')
    refine h1.congr_deriv ?_
    simp only [zero_add]
    ring
  have g_mono : MonotoneOn (fun h => v * h - mom N K w 1 h / mom N K w 0 h) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun h _ => (dg h).continuousAt.continuousWithinAt) (fun h _ => (dg h).differentiableAt.differentiableWithinAt) fun h hh => ?_
    rw [interior_Ici, Set.mem_Ioi] at hh
    rw [(dg h).deriv]
    exact sub_nonneg.mpr (phi_le h hh.le)
  have g_nonneg : ∀ h : ℝ, 0 ≤ h → 0 ≤ v * h - mom N K w 1 h / mom N K w 0 h := by
    intro h hh
    have := g_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hh) hh
    simpa [m1] using this
  -- the logarithm of the sum over states lies below the parabola
  have dl : ∀ h, HasDerivAt (fun h => h ^ 2 / 2 * v - Real.log (mom N K w 0 h)) (v * h - mom N K w 1 h / mom N K w 0 h) h := by
    intro h
    have h1 := ((((hasDerivAt_id h).pow 2).div_const 2).mul_const v).sub ((hd 0 h).log (hp h).ne')
    refine h1.congr_deriv ?_
    simp only [id, zero_add]
    push_cast
    ring
  have l_mono : MonotoneOn (fun h => h ^ 2 / 2 * v - Real.log (mom N K w 0 h)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun h _ => (dl h).continuousAt.continuousWithinAt) (fun h _ => (dl h).differentiableAt.differentiableWithinAt) fun h hh => ?_
    rw [interior_Ici, Set.mem_Ioi] at hh
    rw [(dl h).deriv]
    exact g_nonneg h hh.le
  intro h hh
  have := l_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hh) hh
  beta_reduce at this
  have h2 : Real.log (mom N K w 0 h) ≤ Real.log (mom N K w 0 0) + h ^ 2 / 2 * v := by
    have e0 : (0 : ℝ) ^ 2 / 2 * v = 0 := by ring
    rw [e0] at this
    linarith
  calc mom N K w 0 h = Real.exp (Real.log (mom N K w 0 h)) := (Real.exp_log (hp h)).symm
    _ ≤ Real.exp (Real.log (mom N K w 0 0) + h ^ 2 / 2 * v) := Real.exp_le_exp.mpr h2
    _ = mom N K w 0 0 * Real.exp (h ^ 2 / 2 * v) := by rw [Real.exp_add, Real.exp_log (hp 0)]

end gauss

/-! ### 4. Sharper limits from the fourth moment, by the circle theorem of Lee and Yang -/
open Polynomial
section analysis

/-- the inequality for one zero: `w ↦ (log (1 + x w) - x w) / w²` grows with `w` -/
theorem one_zero (w m x : ℝ) (hw : 0 < w) (hm : w ≤ m) (hx : 0 ≤ x) : Real.log (1 + x * w) ≤ x * w + w ^ 2 / m ^ 2 * (Real.log (1 + x * m) - x * m) := by
  have hm0 : 0 < m := lt_of_lt_of_le hw hm
  have d : ∀ x : ℝ, 0 ≤ x → HasDerivAt (fun x => x * w - Real.log (1 + x * w) + w ^ 2 / m ^ 2 * (Real.log (1 + x * m) - x * m))
      (w - w / (1 + x * w) + w ^ 2 / m ^ 2 * (m / (1 + x * m) - m)) x := by
    intro x hx
    have a1 : (1 + x * w) ≠ 0 := by positivity
    have a2 : (1 + x * m) ≠ 0 := by positivity
    have l1 := (((hasDerivAt_id x).mul_const w).const_add 1).log a1
    have l2 := (((hasDerivAt_id x).mul_const m).const_add 1).log a2
    refine ((((hasDerivAt_id x).mul_const w).sub l1).add ((l2.sub ((hasDerivAt_id x).mul_const m)).const_mul (w ^ 2 / m ^ 2))).congr_deriv ?_
    simp only [id, one_mul]
  have mono : MonotoneOn (fun x => x * w - Real.log (1 + x * w) + w ^ 2 / m ^ 2 * (Real.log (1 + x * m) - x * m)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x hx => (d x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) fun x hx => ?_
    · rw [interior_Ici, Set.mem_Ioi] at hx
      exact (d x hx.le).differentiableAt.differentiableWithinAt
    · rw [interior_Ici, Set.mem_Ioi] at hx
      rw [(d x hx.le).deriv]
      have a1 : 0 < 1 + x * w := by positivity
      have a2 : 0 < 1 + x * m := by positivity
      have e : w - w / (1 + x * w) + w ^ 2 / m ^ 2 * (m / (1 + x * m) - m) = x ^ 2 * w ^ 2 * (m - w) / ((1 + x * w) * (1 + x * m)) := by
        field_simp
        ring
      rw [e]
      exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hm)) (by positivity)
  have := mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [zero_mul, add_zero, Real.log_one, sub_zero, mul_zero] at this
  linarith

/-- many zeros: with the first two power sums fixed the product is largest when two zeros carry the whole second sum -/
theorem many_zeros (W : Multiset ℝ) (A m x : ℝ) (hm : 0 < m) (hx : 0 ≤ x) (h0 : ∀ w ∈ W, 0 < w ∧ w ≤ m) (h1 : W.sum = A) (h2 : (W.map fun w => w ^ 2).sum = 2 * m ^ 2) :
    (W.map fun w => 1 + x * w).prod ≤ ((1 + x * m) * Real.exp (x * (A / 2 - m))) ^ 2 := by
  have key : ∀ W : Multiset ℝ, (∀ w ∈ W, 0 < w ∧ w ≤ m) →
      0 < (W.map fun w => 1 + x * w).prod ∧ Real.log (W.map fun w => 1 + x * w).prod ≤ x * W.sum + (W.map fun w => w ^ 2).sum / m ^ 2 * (Real.log (1 + x * m) - x * m) := by
    intro W
    induction W using Multiset.induction_on with
    | empty => intro _; simp
    | cons w W ih =>
      intro h
      obtain ⟨p, l⟩ := ih fun v hv => h v (Multiset.mem_cons_of_mem hv)
      obtain ⟨w0, wm⟩ := h w (Multiset.mem_cons_self w W)
      have a : 0 < 1 + x * w := by positivity
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
      refine ⟨mul_pos a p, ?_⟩
      rw [Real.log_mul a.ne' p.ne']
      have := one_zero w m x w0 wm hx
      have e : (w ^ 2 + (W.map fun w => w ^ 2).sum) / m ^ 2 * (Real.log (1 + x * m) - x * m) = w ^ 2 / m ^ 2 * (Real.log (1 + x * m) - x * m) + (W.map fun w => w ^ 2).sum / m ^ 2 * (Real.log (1 + x * m) - x * m) := by ring
      rw [e]
      linarith
  obtain ⟨p, l⟩ := key W h0
  have a : 0 < 1 + x * m := by positivity
  rw [h1, h2, mul_div_assoc, div_self (pow_ne_zero 2 hm.ne'), mul_one] at l
  calc (W.map fun w => 1 + x * w).prod = Real.exp (Real.log (W.map fun w => 1 + x * w).prod) := (Real.exp_log p).symm
    _ ≤ Real.exp (x * A + 2 * (Real.log (1 + x * m) - x * m)) := Real.exp_le_exp.mpr l
    _ = ((1 + x * m) * Real.exp (x * (A / 2 - m))) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_log a, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_log a]
      congr 1
      push_cast
      ring

/-- value and first two derivatives at zero of the product over the zeros -/
theorem power_sums (W : Multiset ℝ) : (W.map fun w => (1 + C w * X : ℝ[X])).prod.eval 0 = 1 ∧ (W.map fun w => (1 + C w * X : ℝ[X])).prod.derivative.eval 0 = W.sum ∧
    (W.map fun w => (1 + C w * X : ℝ[X])).prod.derivative.derivative.eval 0 = W.sum ^ 2 - (W.map fun w => w ^ 2).sum := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons w W ih =>
    obtain ⟨a, b, c⟩ := ih
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, derivative_mul, derivative_add, derivative_one, derivative_C, derivative_X, derivative_zero, eval_add, eval_mul, eval_one, eval_C, eval_X, eval_zero, a, b, c]
    refine ⟨by ring, by ring, by ring⟩

theorem eval_zeros (W : Multiset ℝ) (x : ℝ) : (W.map fun w => (1 + C w * X : ℝ[X])).prod.eval x = (W.map fun w => 1 + x * w).prod := by
  rw [eval_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun w _ => ?_
  simp only [Function.comp, eval_add, eval_one, eval_mul, eval_C, eval_X]
  ring

/-- a polynomial in `sinh² h`: four derivatives -/
theorem sinh_derivs (q : ℝ[X]) :
    (∀ h, HasDerivAt (fun h => q.eval (Real.sinh h ^ 2)) (q.derivative.eval (Real.sinh h ^ 2) * (2 * Real.sinh h * Real.cosh h)) h) ∧
    (∀ h, HasDerivAt (fun h => q.derivative.eval (Real.sinh h ^ 2) * (2 * Real.sinh h * Real.cosh h))
      (q.derivative.derivative.eval (Real.sinh h ^ 2) * (2 * Real.sinh h * Real.cosh h) ^ 2 + q.derivative.eval (Real.sinh h ^ 2) * (2 * (Real.cosh h ^ 2 + Real.sinh h ^ 2))) h) ∧
    (∀ h, HasDerivAt (fun h => q.derivative.derivative.eval (Real.sinh h ^ 2) * (2 * Real.sinh h * Real.cosh h) ^ 2 + q.derivative.eval (Real.sinh h ^ 2) * (2 * (Real.cosh h ^ 2 + Real.sinh h ^ 2)))
      (q.derivative.derivative.derivative.eval (Real.sinh h ^ 2) * (2 * Real.sinh h * Real.cosh h) ^ 3 + 3 * q.derivative.derivative.eval (Real.sinh h ^ 2) * (2 * Real.sinh h * Real.cosh h) * (2 * (Real.cosh h ^ 2 + Real.sinh h ^ 2))
        + q.derivative.eval (Real.sinh h ^ 2) * (8 * Real.sinh h * Real.cosh h)) h) ∧
    HasDerivAt (fun h => q.derivative.derivative.derivative.eval (Real.sinh h ^ 2) * (2 * Real.sinh h * Real.cosh h) ^ 3 + 3 * q.derivative.derivative.eval (Real.sinh h ^ 2) * (2 * Real.sinh h * Real.cosh h) * (2 * (Real.cosh h ^ 2 + Real.sinh h ^ 2))
        + q.derivative.eval (Real.sinh h ^ 2) * (8 * Real.sinh h * Real.cosh h)) (12 * q.derivative.derivative.eval 0 + 8 * q.derivative.eval 0) 0 := by
  have ds : ∀ h : ℝ, HasDerivAt (fun h => Real.sinh h ^ 2) (2 * Real.sinh h * Real.cosh h) h := fun h => ((Real.hasDerivAt_sinh h).pow 2).congr_deriv (by push_cast; ring)
  have dq : ∀ (p : ℝ[X]) (h : ℝ), HasDerivAt (fun h => p.eval (Real.sinh h ^ 2)) (p.derivative.eval (Real.sinh h ^ 2) * (2 * Real.sinh h * Real.cosh h)) h :=
    fun p h => HasDerivAt.comp (h₂ := fun y => p.eval y) h (p.hasDerivAt (Real.sinh h ^ 2)) (ds h)
  have du : ∀ h : ℝ, HasDerivAt (fun h => 2 * Real.sinh h * Real.cosh h) (2 * (Real.cosh h ^ 2 + Real.sinh h ^ 2)) h := fun h =>
    (((Real.hasDerivAt_sinh h).const_mul 2).mul (Real.hasDerivAt_cosh h)).congr_deriv (by ring)
  have dv : ∀ h : ℝ, HasDerivAt (fun h => 2 * (Real.cosh h ^ 2 + Real.sinh h ^ 2)) (8 * Real.sinh h * Real.cosh h) h := fun h =>
    ((((Real.hasDerivAt_cosh h).pow 2).add ((Real.hasDerivAt_sinh h).pow 2)).const_mul 2).congr_deriv (by push_cast; ring)
  refine ⟨dq q, fun h => ?_, fun h => ?_, ?_⟩
  · exact ((dq q.derivative h).mul (du h)).congr_deriv (by ring)
  · exact (((dq q.derivative.derivative h).mul ((du h).pow 2)).add ((dq q.derivative h).mul (dv h))).congr_deriv (by push_cast; simp only [Pi.pow_apply]; ring)
  · have d8 : HasDerivAt (fun h : ℝ => 8 * Real.sinh h * Real.cosh h) 8 0 :=
      (((Real.hasDerivAt_sinh 0).const_mul 8).mul (Real.hasDerivAt_cosh 0)).congr_deriv (by simp)
    refine ((((dq q.derivative.derivative.derivative 0).mul ((du 0).pow 3)).add ((((dq q.derivative.derivative 0).const_mul 3).mul (du 0)).mul (dv 0))).add ((dq q.derivative 0).mul d8)).congr_deriv ?_
    simp
    ring

end analysis

section circle
variable (N : Net) (K : N.E → ℝ)

/-- the sum over all states in a field `h`, as a polynomial in `t = tanh h` -/
noncomputable def fieldPoly : ℂ[X] :=
  ∑ σ : N.V → ℤˣ, C (∏ e, (1 + ((Real.tanh (K e) : ℝ) : ℂ) * (LeeYang.spin σ (N.a e) * LeeYang.spin σ (N.b e)))) * ∏ v, (1 + C (LeeYang.spin σ v) * X)

theorem fieldPoly_eval (t : ℂ) : (fieldPoly N K).eval t = LeeYang.inField N.a N.b (fun e => Real.tanh (K e)) t := by
  unfold fieldPoly LeeYang.inField
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [eval_mul, eval_C, eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [eval_add, eval_one, eval_mul, eval_C, eval_X]
  ring

theorem fieldPoly_degree : (fieldPoly N K).natDegree ≤ Fintype.card N.V := by
  unfold fieldPoly
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ 1 fun v _ => ?_).trans (by simp)
  refine (natDegree_add_le _ _).trans ?_
  rw [natDegree_one]
  exact max_le (Nat.zero_le _) ((natDegree_C_mul_le _ _).trans natDegree_X_le)

/-- the magnet in a real field, written with the polynomial -/
theorem mom_field (h : ℝ) : ((mom N K (fun _ => 1) 0 h : ℝ) : ℂ) =
    ((∏ e, Real.cosh (K e) : ℝ) : ℂ) * ((Real.cosh h : ℝ) : ℂ) ^ Fintype.card N.V * (fieldPoly N K).eval ((Real.tanh h : ℝ) : ℂ) := by
  have ex : ∀ (J : ℝ) (x : ℝ), (x = 1 ∨ x = -1) → Real.exp (J * x) = Real.cosh J * (1 + Real.tanh J * x) := by
    intro J x hx
    rw [exp_sign J x hx, Real.tanh_eq_sinh_div_cosh]
    have := (Real.cosh_pos J).ne'
    field_simp
  rw [fieldPoly_eval]
  unfold mom num LeeYang.inField
  rw [Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have e1 : Real.exp (h * smag N (fun _ => 1) σ) = Real.cosh h ^ Fintype.card N.V * ∏ v, (1 + Real.tanh h * sp (σ v)) := by
    unfold smag
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [one_mul]
    exact ex h _ (sp_cases _)
  have e2 : ∏ e, Real.exp (K e * (sp (σ (N.a e)) * sp (σ (N.b e)))) = (∏ e, Real.cosh (K e)) * ∏ e, (1 + Real.tanh (K e) * (sp (σ (N.a e)) * sp (σ (N.b e)))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ex _ _ ?_
    rcases sp_cases (σ (N.a e)) with h1 | h1 <;> rcases sp_cases (σ (N.b e)) with h2 | h2 <;> simp [h1, h2]
  beta_reduce
  rw [pow_zero, one_mul, e1, e2]
  push_cast
  have s : ∀ v, ((sp (σ v) : ℝ) : ℂ) = LeeYang.spin σ v := by intro v; simp [sp, LeeYang.spin]
  simp only [s]
  ring

theorem fieldPoly_neg (t : ℂ) : (fieldPoly N K).eval (-t) = (fieldPoly N K).eval t := by
  rw [fieldPoly_eval, fieldPoly_eval, LeeYang.inField_neg]

theorem fieldPoly_zero : (fieldPoly N K).eval 0 ≠ 0 := by
  intro h
  have := mom_field N K 0
  rw [Real.tanh_zero, Complex.ofReal_zero, h, mul_zero] at this
  exact (mom_pos N K (fun _ => 1) 0).ne' (Complex.ofReal_eq_zero.mp this)

theorem fieldPoly_ne : fieldPoly N K ≠ 0 := fun h => fieldPoly_zero N K (by rw [h, eval_zero])

/-- a zero `z` of the polynomial is `i y` with a real `y ≠ 0`, and `-z` is a zero too -/
theorem root_facts (hK : ∀ e, 0 ≤ K e) (z : ℂ) (hz : z ∈ (fieldPoly N K).roots) : z.re = 0 ∧ z.im ≠ 0 ∧ -z ∈ (fieldPoly N K).roots ∧ -z ≠ z := by
  have hz0 : (fieldPoly N K).eval z = 0 := (mem_roots'.mp hz).2
  have re0 : z.re = 0 := by
    rw [fieldPoly_eval] at hz0
    exact LeeYang.lee_yang N.a N.b (fun e => Real.tanh (K e)) (fun e => by rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (Real.sinh_nonneg_iff.mpr (hK e)) (Real.cosh_pos _).le) (fun e => (Real.tanh_lt_one _).le) z hz0
  have ne : z ≠ 0 := by
    intro h; rw [h] at hz0; exact fieldPoly_zero N K hz0
  have im0 : z.im ≠ 0 := fun h => ne (Complex.ext re0 h)
  refine ⟨re0, im0, mem_roots'.mpr ⟨fieldPoly_ne N K, by rw [IsRoot.def, fieldPoly_neg, hz0]⟩, fun h => im0 ?_⟩
  have := congrArg Complex.im h
  rw [Complex.neg_im] at this
  linarith

/-- what a zero contributes -/
noncomputable def wt (z : ℂ) : ℝ := 1 + 1 / z.im ^ 2
/-- the numbers `1 / sin² (θ / 2)` of all zeros `exp (i θ)`; the zeros at infinite `t` count 1 -/
noncomputable def weights : Multiset ℝ := (fieldPoly N K).roots.map wt + Multiset.replicate (Fintype.card N.V - Multiset.card (fieldPoly N K).roots) 1

theorem roots_card : Multiset.card (fieldPoly N K).roots ≤ Fintype.card N.V := (card_roots' _).trans (fieldPoly_degree N K)

theorem weights_card : Multiset.card (weights N K) = Fintype.card N.V := by
  unfold weights
  rw [Multiset.card_add, Multiset.card_map, Multiset.card_replicate]
  have := roots_card N K
  omega

theorem one_le_wt (z : ℂ) : 1 ≤ wt z := by
  unfold wt
  have : 0 ≤ 1 / z.im ^ 2 := by positivity
  linarith

theorem one_le_weights : ∀ w ∈ weights N K, 1 ≤ w := by
  intro w hw
  unfold weights at hw
  rcases Multiset.mem_add.mp hw with h | h
  · obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp h; exact one_le_wt z
  · exact (Multiset.eq_of_mem_replicate h).ge

/-- every number occurs with a partner that is at least as large, so twice its square is at most the sum of all squares -/
theorem weights_pair (hK : ∀ e, 0 ≤ K e) (h2 : 2 ≤ Fintype.card N.V) : ∀ w ∈ weights N K, 2 * w ^ 2 ≤ ((weights N K).map fun w => w ^ 2).sum := by
  classical
  intro w hw
  have hw' := hw
  unfold weights at hw'
  rcases Multiset.mem_add.mp hw' with h | h
  · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp h
    obtain ⟨_, _, hn, hne⟩ := root_facts N K hK z hz
    have e1 : (fieldPoly N K).roots = z ::ₘ (-z) ::ₘ ((fieldPoly N K).roots.erase z).erase (-z) := by
      rw [Multiset.cons_erase ((Multiset.mem_erase_of_ne hne).mpr hn), Multiset.cons_erase hz]
    have e2 : wt (-z) = wt z := by unfold wt; rw [Complex.neg_im, neg_sq]
    unfold weights
    rw [e1]
    simp only [Multiset.map_add, Multiset.map_cons, Multiset.sum_add, Multiset.sum_cons, Multiset.map_map, e2]
    have p1 : 0 ≤ ((((fieldPoly N K).roots.erase z).erase (-z)).map ((fun w => w ^ 2) ∘ wt)).sum := Multiset.sum_nonneg fun x hx => by
      obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx; exact sq_nonneg _
    have p2 : ∀ k : ℕ, 0 ≤ ((Multiset.replicate k (1 : ℝ)).map fun w => w ^ 2).sum := fun k => Multiset.sum_nonneg fun x hx => by
      obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx; exact sq_nonneg _
    have := p2 (Fintype.card N.V - (Multiset.card (((fieldPoly N K).roots.erase z).erase (-z)) + 1 + 1))
    simp only [Multiset.card_cons]
    linarith
  · rw [Multiset.eq_of_mem_replicate h]
    have : (Multiset.card ((weights N K).map fun w => w ^ 2) : ℕ) • (1 : ℝ) ≤ ((weights N K).map fun w => w ^ 2).sum := by
      refine Multiset.card_nsmul_le_sum fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
      exact one_le_pow₀ (one_le_weights N K y hy)
    rw [Multiset.card_map, weights_card, nsmul_eq_mul, mul_one] at this
    have : (2 : ℝ) ≤ Fintype.card N.V := by exact_mod_cast h2
    linarith

/-- **The magnet in a field as a product over its zeros.** -/
theorem product (hK : ∀ e, 0 ≤ K e) (h : ℝ) : mom N K (fun _ => 1) 0 h ^ 2 = mom N K (fun _ => 1) 0 0 ^ 2 * ((weights N K).map fun w => 1 + Real.sinh h ^ 2 * w).prod := by
  set P := fieldPoly N K with hP
  set R := P.roots with hR
  set n := Fintype.card N.V with hn
  have hc : Real.cosh h ≠ 0 := (Real.cosh_pos h).ne'
  have sp1 : P.Splits := IsAlgClosed.splits P
  -- the product over the roots, once at `t` and once at zero
  have m1 : P.eval ((Real.tanh h : ℝ) : ℂ) ^ 2 = P.leadingCoeff ^ 2 * (R.map fun z => (((Real.tanh h : ℝ) : ℂ) - z) * (-((Real.tanh h : ℝ) : ℂ) - z)).prod := by
    rw [sq, Multiset.prod_map_mul]
    nth_rewrite 2 [← fieldPoly_neg N K]
    rw [← hP, sp1.eval_eq_prod_roots, sp1.eval_eq_prod_roots]
    ring
  have m0 : P.eval 0 ^ 2 = P.leadingCoeff ^ 2 * (R.map fun z => (0 - z) * (0 - z)).prod := by
    rw [sq, Multiset.prod_map_mul, sp1.eval_eq_prod_roots]
    ring
  have c2 : ((Real.cosh h : ℝ) : ℂ) ^ 2 = 1 + ((Real.sinh h : ℝ) : ℂ) ^ 2 := by
    have := Real.cosh_sq h
    exact_mod_cast (by rw [this]; ring : Real.cosh h ^ 2 = 1 + Real.sinh h ^ 2)
  have key : (((Real.cosh h : ℝ) : ℂ) ^ 2) ^ (Multiset.card R) * (R.map fun z => (((Real.tanh h : ℝ) : ℂ) - z) * (-((Real.tanh h : ℝ) : ℂ) - z)).prod =
      (R.map fun z => (0 - z) * (0 - z)).prod * (R.map fun z => ((1 + Real.sinh h ^ 2 * wt z : ℝ) : ℂ)).prod := by
    rw [← Multiset.prod_map_mul, ← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
    congr 1
    refine Multiset.map_congr rfl fun z hz => ?_
    obtain ⟨re0, im0, _, _⟩ := root_facts N K hK z hz
    have hz' : z = Complex.I * (z.im : ℂ) := by
      apply Complex.ext <;> simp [re0]
    have him : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr im0
    have hcc : ((Real.cosh h : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    have ht : ((Real.tanh h : ℝ) : ℂ) = ((Real.sinh h : ℝ) : ℂ) / ((Real.cosh h : ℝ) : ℂ) := by rw [Real.tanh_eq_sinh_div_cosh]; push_cast; rfl
    have hz2 : z ^ 2 = -(z.im : ℂ) ^ 2 := by
      nth_rewrite 1 [hz']
      rw [mul_pow, Complex.I_sq]; ring
    have r1 : (((Real.tanh h : ℝ) : ℂ) - z) * (-((Real.tanh h : ℝ) : ℂ) - z) = z ^ 2 - ((Real.tanh h : ℝ) : ℂ) ^ 2 := by ring
    have r2 : (0 - z) * (0 - z) = z ^ 2 := by ring
    rw [r1, r2, hz2, ht]
    have k1 : ((Real.cosh h : ℝ) : ℂ) ^ 2 * (((Real.sinh h : ℝ) : ℂ) / ((Real.cosh h : ℝ) : ℂ)) ^ 2 = ((Real.sinh h : ℝ) : ℂ) ^ 2 := by
      rw [div_pow]; exact mul_div_cancel₀ _ (pow_ne_zero 2 hcc)
    have k2 : (z.im : ℂ) ^ 2 * (1 / (z.im : ℂ) ^ 2) = 1 := mul_one_div_cancel (pow_ne_zero 2 him)
    have k3 : ((1 + Real.sinh h ^ 2 * wt z : ℝ) : ℂ) = 1 + ((Real.sinh h : ℝ) : ℂ) ^ 2 * (1 + 1 / (z.im : ℂ) ^ 2) := by
      unfold wt; rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one]
    rw [k3]
    linear_combination (-(z.im : ℂ) ^ 2) * c2 - k1 + ((Real.sinh h : ℝ) : ℂ) ^ 2 * k2
  have w1 : ((((weights N K).map fun w => 1 + Real.sinh h ^ 2 * w).prod : ℝ) : ℂ) = (R.map fun z => ((1 + Real.sinh h ^ 2 * wt z : ℝ) : ℂ)).prod * (((Real.cosh h : ℝ) : ℂ) ^ 2) ^ (n - Multiset.card R) := by
    unfold weights
    rw [Multiset.map_add, Multiset.prod_add, Multiset.map_map, Multiset.map_replicate, Multiset.prod_replicate, Complex.ofReal_mul, Complex.ofReal_pow, c2, ← Complex.ofRealHom_eq_coe, map_multiset_prod, Multiset.map_map]
    simp only [hR, hP, hn]
    simp [Function.comp_def]
  have fin : ((mom N K (fun _ => 1) 0 h ^ 2 : ℝ) : ℂ) = ((mom N K (fun _ => 1) 0 0 ^ 2 * ((weights N K).map fun w => 1 + Real.sinh h ^ 2 * w).prod : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, w1, Complex.ofReal_pow, Complex.ofReal_pow, mom_field, mom_field, Real.tanh_zero, Real.cosh_zero, Complex.ofReal_zero, Complex.ofReal_one, one_pow, mul_one, ← hP, mul_pow, mul_pow, mul_pow, m1, m0]
    have hcard : (((Real.cosh h : ℝ) : ℂ) ^ n) ^ 2 = (((Real.cosh h : ℝ) : ℂ) ^ 2) ^ (n - Multiset.card R) * (((Real.cosh h : ℝ) : ℂ) ^ 2) ^ (Multiset.card R) := by
      rw [← pow_add, Nat.sub_add_cancel (roots_card N K), ← pow_mul, ← pow_mul, mul_comm]
    rw [← hn, hcard]
    linear_combination (((∏ e, Real.cosh (K e) : ℝ) : ℂ) ^ 2 * (((Real.cosh h : ℝ) : ℂ) ^ 2) ^ (n - Multiset.card R) * P.leadingCoeff ^ 2) * key
  exact_mod_cast fin

end circle

section upper
variable (N : Net) (K : N.E → ℝ)

/-- the sum of the numbers and of their squares, from the second and the fourth moment of the magnetization -/
theorem weights_moments (hK : ∀ e, 0 ≤ K e) :
    (weights N K).sum = mom N K (fun _ => 1) 2 0 / mom N K (fun _ => 1) 0 0 ∧
    ((weights N K).map fun w => w ^ 2).sum = (4 * (mom N K (fun _ => 1) 2 0 / mom N K (fun _ => 1) 0 0) + 3 * (mom N K (fun _ => 1) 2 0 / mom N K (fun _ => 1) 0 0) ^ 2 - mom N K (fun _ => 1) 4 0 / mom N K (fun _ => 1) 0 0) / 6 := by
  set M := mom N K (fun _ => 1) with hM
  have hp : 0 < M 0 0 := mom_pos N K _ 0
  have hd : ∀ n h, HasDerivAt (M n) (M (n + 1) h) h := mom_deriv N K _
  have o1 : M 1 0 = 0 := mom_odd_zero N K _ 1 odd_one
  have o3 : M 3 0 = 0 := mom_odd_zero N K _ 3 (by decide)
  set q := ((weights N K).map fun w => (1 + C w * X : ℝ[X])).prod with hq
  obtain ⟨q0, q1, q2⟩ := power_sums (weights N K)
  rw [← hq] at q0 q1 q2
  obtain ⟨d1, d2, d3, d4⟩ := sinh_derivs q
  -- the two sides of the product formula, as functions of the field
  have E0 : (fun h => M 0 h ^ 2) = fun h => M 0 0 ^ 2 * q.eval (Real.sinh h ^ 2) := by
    funext h
    rw [hq, eval_zeros]
    exact product N K hK h
  have f1 : ∀ h, HasDerivAt (fun h => M 0 h ^ 2) (2 * M 0 h * M 1 h) h := fun h => ((hd 0 h).pow 2).congr_deriv (by push_cast; ring)
  have f2 : ∀ h, HasDerivAt (fun h => 2 * M 0 h * M 1 h) (2 * M 1 h ^ 2 + 2 * M 0 h * M 2 h) h := fun h => (((hd 0 h).const_mul 2).mul (hd 1 h)).congr_deriv (by simp only [zero_add, Nat.reduceAdd]; ring)
  have f3 : ∀ h, HasDerivAt (fun h => 2 * M 1 h ^ 2 + 2 * M 0 h * M 2 h) (6 * M 1 h * M 2 h + 2 * M 0 h * M 3 h) h := fun h =>
    ((((hd 1 h).pow 2).const_mul 2).add (((hd 0 h).const_mul 2).mul (hd 2 h))).congr_deriv (by simp only [zero_add, Nat.reduceAdd]; push_cast; ring)
  have f4 : ∀ h, HasDerivAt (fun h => 6 * M 1 h * M 2 h + 2 * M 0 h * M 3 h) (6 * M 2 h ^ 2 + 8 * M 1 h * M 3 h + 2 * M 0 h * M 4 h) h := fun h =>
    ((((hd 1 h).const_mul 6).mul (hd 2 h)).add (((hd 0 h).const_mul 2).mul (hd 3 h))).congr_deriv (by simp only [zero_add, Nat.reduceAdd]; ring)
  -- equal functions have equal derivatives, four times
  have step : ∀ {F G F' G' : ℝ → ℝ}, (F = fun h => M 0 0 ^ 2 * G h) → (∀ h, HasDerivAt F (F' h) h) → (∀ h, HasDerivAt G (G' h) h) → F' = fun h => M 0 0 ^ 2 * G' h := by
    intro F G F' G' e a b
    funext h
    have := a h
    rw [e] at this
    exact this.unique ((b h).const_mul _)
  have E1 := step E0 f1 d1
  have E2 := step E1 f2 d2
  have E3 := step E2 f3 d3
  have E4 : 6 * M 2 0 ^ 2 + 8 * M 1 0 * M 3 0 + 2 * M 0 0 * M 4 0 = M 0 0 ^ 2 * (12 * q.derivative.derivative.eval 0 + 8 * q.derivative.eval 0) := by
    have := f4 0
    rw [E3] at this
    exact this.unique (d4.const_mul _)
  have E2' := congrFun E2 0
  simp only [Real.sinh_zero, Real.cosh_zero, o1] at E2'
  have a2 : M 2 0 / M 0 0 = (weights N K).sum := by
    rw [div_eq_iff hp.ne', ← q1]
    have : M 0 0 * (M 2 0) = M 0 0 * (eval 0 (derivative q) * M 0 0) := by
      norm_num at E2'
      linarith
    exact mul_left_cancel₀ hp.ne' this
  refine ⟨a2.symm, ?_⟩
  rw [o1, o3, q1, q2, ← a2] at E4
  have a4 : M 4 0 / M 0 0 = 6 * ((M 2 0 / M 0 0) ^ 2 - ((weights N K).map fun w => w ^ 2).sum) + 4 * (M 2 0 / M 0 0) - 3 * (M 2 0 / M 0 0) ^ 2 := by
    rw [div_eq_iff hp.ne']
    have e : M 2 0 = (M 2 0 / M 0 0) * M 0 0 := (div_mul_cancel₀ _ hp.ne').symm
    have : M 0 0 * M 4 0 = M 0 0 * ((6 * ((M 2 0 / M 0 0) ^ 2 - ((weights N K).map fun w => w ^ 2).sum) + 4 * (M 2 0 / M 0 0) - 3 * (M 2 0 / M 0 0) ^ 2) * M 0 0) := by
      nth_rewrite 1 [e] at E4
      linear_combination E4 / 2
    exact mul_left_cancel₀ hp.ne' this
  rw [a4]
  ring

/-- **The upper limit from the second and the fourth moment.** With `A = ⟨S²⟩`, `B = ⟨S⁴⟩` and `m = √((4 A + 3 A² - B) / 12)`:
`⟨exp (h S)⟩ ≤ (1 + m sinh² h) exp ((A / 2 - m) sinh² h)`. -/
theorem circle_upper (hK : ∀ e, 0 ≤ K e) (h2 : 2 ≤ Fintype.card N.V) (h : ℝ) :
    let A := mom N K (fun _ => 1) 2 0 / mom N K (fun _ => 1) 0 0
    let B := mom N K (fun _ => 1) 4 0 / mom N K (fun _ => 1) 0 0
    let m := √((4 * A + 3 * A ^ 2 - B) / 12)
    mom N K (fun _ => 1) 0 h ≤ mom N K (fun _ => 1) 0 0 * ((1 + Real.sinh h ^ 2 * m) * Real.exp (Real.sinh h ^ 2 * (A / 2 - m))) := by
  intro A B m
  obtain ⟨s1, s2⟩ := weights_moments N K hK
  have pair := weights_pair N K hK h2
  have one := one_le_weights N K
  have hcard := weights_card N K
  -- the sum of the squares is positive
  obtain ⟨w, hw⟩ : ∃ w, w ∈ weights N K := Multiset.card_pos_iff_exists_mem.mp (by omega)
  have hsum : 2 ≤ ((weights N K).map fun w => w ^ 2).sum := by
    have := pair w hw
    have := one_le_pow₀ (n := 2) (one w hw)
    linarith
  have hm2 : 2 * m ^ 2 = ((weights N K).map fun w => w ^ 2).sum := by
    rw [Real.sq_sqrt, s2]
    · ring
    · rw [s2] at hsum; linarith
  have hm : 0 < m := Real.sqrt_pos.mpr (by rw [s2] at hsum; linarith)
  have := many_zeros (weights N K) A m (Real.sinh h ^ 2) hm (sq_nonneg _) (fun w hw => ⟨lt_of_lt_of_le one_pos (one w hw), by
    have := pair w hw
    rw [← hm2] at this
    exact le_of_sq_le_sq (by linarith) hm.le⟩) s1 hm2.symm
  have hp := mom_pos N K (fun _ => 1)
  refine le_of_sq_le_sq ?_ (mul_nonneg (hp 0).le (by positivity))
  rw [product N K hK h, mul_pow]
  exact mul_le_mul_of_nonneg_left this (sq_nonneg _)

end upper

/-! ### 5. The window -/
section window
variable (N : Net) (K : N.E → ℝ)

/-- the total magnetization of a state -/
def total (σ : N.V → ℤˣ) : ℝ := ∑ v, sp (σ v)

theorem total_smag (σ : N.V → ℤˣ) : smag N (fun _ => 1) σ = total N σ := by unfold smag total; simp

theorem mom_total (n : ℕ) : mom N K (fun _ => 1) n 0 = num N K fun σ => total N σ ^ n := by
  unfold mom; congr 1; funext σ; rw [zero_mul, Real.exp_zero, mul_one, total_smag]

theorem mom_total_zero (h : ℝ) : mom N K (fun _ => 1) 0 h = num N K fun σ => Real.exp (h * total N σ) := by
  unfold mom; congr 1; funext σ; rw [pow_zero, one_mul, total_smag]

theorem mom_Z : mom N K (fun _ => 1) 0 0 = Z N K := by
  rw [mom_total, ← num_one]; simp only [pow_zero]

/-- the mean of the exponential is the mean of the hyperbolic cosine, since up and down count the same -/
theorem mean_cosh (h : ℝ) : num N K (fun σ => Real.exp (h * total N σ)) = num N K fun σ => Real.cosh (h * total N σ) := by
  have e := mom_flip N K (fun _ => 1) 0 h
  rw [pow_zero, one_mul, mom_total_zero, mom_total_zero] at e
  have : num N K (fun σ => Real.cosh (h * total N σ)) = (num N K (fun σ => Real.exp (h * total N σ)) + num N K fun σ => Real.exp (-h * total N σ)) / 2 := by
    unfold num
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    beta_reduce
    rw [Real.cosh_eq, neg_mul]; ring
  rw [this, e]; ring

/-- **The window.** On every finite network with couplings `K ≥ 0` and at least two atoms, at every temperature: the second moment `A` and the fourth moment `B`
of the magnetization `S` enclose the whole function `⟨exp (h S)⟩`, for every field `h`. -/
theorem window (hK : ∀ e, 0 ≤ K e) (h2 : 2 ≤ Fintype.card N.V) (h : ℝ) :
    let A := mean N K fun σ => total N σ ^ 2
    let B := mean N K fun σ => total N σ ^ 4
    let f := mean N K fun σ => Real.exp (h * total N σ)
    let m := √((4 * A + 3 * A ^ 2 - B) / 12)
    0 < A ∧ A ^ 2 ≤ B ∧
    Real.cosh (h * √A) ≤ 1 + A ^ 2 / B * (Real.cosh (h * √(B / A)) - 1) ∧
    1 + A ^ 2 / B * (Real.cosh (h * √(B / A)) - 1) ≤ f ∧
    f ≤ (1 + Real.sinh h ^ 2 * m) * Real.exp (Real.sinh h ^ 2 * (A / 2 - m)) ∧
    f ≤ Real.exp (h ^ 2 / 2 * A) := by
  intro A B f m
  have hZ := Z_pos N K
  let p : (N.V → ℤˣ) → ℝ := fun σ => (∏ e, Real.exp (K e * (sp (σ (N.a e)) * sp (σ (N.b e))))) / Z N K
  have mp : ∀ F : (N.V → ℤˣ) → ℝ, mean N K F = ∑ σ, p σ * F σ := by
    intro F
    unfold mean num
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun σ _ => by simp only [p]; ring
  have p0 : ∀ σ, 0 < p σ := fun σ => div_pos (Finset.prod_pos fun _ _ => Real.exp_pos _) hZ
  have p1 : ∑ σ, p σ = 1 := by
    have : mean N K (fun _ => 1) = 1 := by unfold mean; rw [num_one, div_self hZ.ne']
    rw [mp] at this
    simpa using this
  have hA : 0 < A := by
    show 0 < mean N K fun σ => total N σ ^ 2
    rw [mp]
    let up : N.V → ℤˣ := fun _ => 1
    have t1 : total N up = Fintype.card N.V := by unfold total; simp [up]
    have t2 : (0 : ℝ) < Fintype.card N.V := Nat.cast_pos.mpr (lt_of_lt_of_le two_pos h2)
    have t3 : 0 < p up * total N up ^ 2 := mul_pos (p0 up) (by rw [t1]; exact pow_pos t2 2)
    have t4 : p up * total N up ^ 2 ≤ ∑ σ, p σ * total N σ ^ 2 :=
      Finset.single_le_sum (f := fun σ : N.V → ℤˣ => p σ * total N σ ^ 2) (fun σ _ => mul_nonneg (p0 σ).le (sq_nonneg _)) (Finset.mem_univ up)
    exact lt_of_lt_of_le t3 t4
  have hAB : A ^ 2 ≤ B := by
    have : 0 ≤ ∑ σ, p σ * (total N σ ^ 2 - A) ^ 2 := Finset.sum_nonneg fun σ _ => mul_nonneg (p0 σ).le (sq_nonneg _)
    have e : ∑ σ, p σ * (total N σ ^ 2 - A) ^ 2 = B - 2 * A * A + A ^ 2 * 1 := by
      have a1 : A = ∑ σ, p σ * total N σ ^ 2 := mp _
      have b1 : B = ∑ σ, p σ * total N σ ^ 4 := mp _
      nth_rewrite 3 [a1]
      rw [b1, ← p1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun σ _ => by ring
    rw [e] at this
    linarith
  have hB : 0 < B := lt_of_lt_of_le (pow_pos hA 2) hAB
  have ma : mom N K (fun _ => 1) 2 0 / mom N K (fun _ => 1) 0 0 = A := by rw [mom_total, mom_Z]; rfl
  have mb : mom N K (fun _ => 1) 4 0 / mom N K (fun _ => 1) 0 0 = B := by rw [mom_total, mom_Z]; rfl
  have mf : mom N K (fun _ => 1) 0 h = mom N K (fun _ => 1) 0 0 * f := by
    rw [mom_total_zero, mom_Z]; show _ = Z N K * (_ / Z N K); rw [mul_div_cancel₀ _ hZ.ne']
  have hM := mom_pos N K (fun _ => 1) 0
  refine ⟨hA, hAB, lower_ge_cosh A B h hA hB hAB, ?_, ?_, ?_⟩
  · have := cosh_lower p (total N) (fun σ => (p0 σ).le) p1 (by rw [← mp]; exact hA) h
    rw [← mp, ← mp, ← mp] at this
    refine this.trans_eq ?_
    show _ / _ = _ / _
    rw [mean_cosh]
  · have := circle_upper N K hK h2 h
    simp only [ma, mb] at this
    rw [mf] at this
    exact le_of_mul_le_mul_left this hM
  · have := gauss_upper N K (fun _ => 1) hK (fun _ => zero_le_one) h
    rw [ma, mf] at this
    exact le_of_mul_le_mul_left this hM

end window

/-! ### 6. The functions of rings with two levels -/
/-- a ring of `M` layers with the two levels `exp (-a/2 ± ρ)` -/
theorem ring_two_levels (M : ℕ) (a ρ : ℝ) : Real.exp (-a / 2 + ρ) ^ M + Real.exp (-a / 2 - ρ) ^ M = 2 * Real.exp (-(M * a / 2)) * Real.cosh (M * ρ) := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.cosh_eq]
  have e1 : (M : ℝ) * (-a / 2 + ρ) = -(M * a / 2) + M * ρ := by ring
  have e2 : (M : ℝ) * (-a / 2 - ρ) = -(M * a / 2) + -(M * ρ) := by ring
  rw [e1, e2, Real.exp_add, Real.exp_add]
  ring

/-- the zeros of the ring function `cosh √(μ² + ξ²)`: exactly the points `ξ² = -(μ² + π² (k + 1/2)²)` -/
theorem ring_zeros (μ ξ r : ℂ) (hr : r ^ 2 = μ ^ 2 + ξ ^ 2) : Complex.cosh r = 0 ↔ ∃ k : ℤ, ξ ^ 2 = -(μ ^ 2 + (Real.pi * (k + 1 / 2)) ^ 2) := by
  have hc : Complex.cosh r = Complex.cos (r * Complex.I) := (Complex.cos_mul_I r).symm
  rw [hc, Complex.cos_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : (r * Complex.I) ^ 2 = ((2 * k + 1) * Real.pi / 2) ^ 2 := by rw [hk]
    rw [mul_pow, Complex.I_sq] at h1
    linear_combination -h1 - hr
  · rintro ⟨k, hk⟩
    have h1 : (r * Complex.I) ^ 2 = ((2 * k + 1) * Real.pi / 2) ^ 2 := by
      rw [mul_pow, Complex.I_sq, hr, hk]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h
    · exact ⟨k, h⟩
    · refine ⟨-k - 1, ?_⟩
      rw [h]; push_cast; ring


/-! ### 7. The lower limit from the circle theorem, and the limit of large magnets -/
open Filter Topology
section lower
/-- the inequality for one zero, from the other side: `w ↦ log (1 + x w) / w` is convex, so it lies above its tangent at `u` -/
theorem one_zero_lower (w u x : ℝ) (hw : 0 < w) (hu : 0 < u) (hx : 0 ≤ x) :
    w / u * Real.log (1 + x * u) + w * (w - u) * (x / (u * (1 + x * u)) - Real.log (1 + x * u) / u ^ 2) ≤ Real.log (1 + x * w) := by
  have d : ∀ x : ℝ, 0 ≤ x → HasDerivAt (fun x => Real.log (1 + x * w) - (w / u * Real.log (1 + x * u) + w * (w - u) * (x / (u * (1 + x * u)) - Real.log (1 + x * u) / u ^ 2)))
      (w * x ^ 2 * (w - u) ^ 2 / ((1 + x * u) ^ 2 * (1 + x * w))) x := by
    intro x hx
    have a1 : (1 + x * w) ≠ 0 := by positivity
    have a2 : (1 + x * u) ≠ 0 := by positivity
    have a3 : u * (1 + x * u) ≠ 0 := by positivity
    have l1 := (((hasDerivAt_id x).mul_const w).const_add 1).log a1
    have l0 := ((hasDerivAt_id x).mul_const u).const_add 1
    have l2 := l0.log a2
    have l3 := (hasDerivAt_id x).div (l0.const_mul u) a3
    refine (l1.sub ((l2.const_mul (w / u)).add ((l3.sub (l2.div_const (u ^ 2))).const_mul (w * (w - u))))).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have mono : MonotoneOn (fun x => Real.log (1 + x * w) - (w / u * Real.log (1 + x * u) + w * (w - u) * (x / (u * (1 + x * u)) - Real.log (1 + x * u) / u ^ 2))) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x hx => (d x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) fun x hx => ?_
    · rw [interior_Ici, Set.mem_Ioi] at hx
      exact (d x hx.le).differentiableAt.differentiableWithinAt
    · rw [interior_Ici, Set.mem_Ioi] at hx
      rw [(d x hx.le).deriv]
      positivity
  have := mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [zero_mul, add_zero, Real.log_one, mul_zero, zero_div, sub_zero] at this
  linarith

/-- many zeros: with the first two power sums fixed the product is at least what equal zeros give -/
theorem many_zeros_lower (W : Multiset ℝ) (A V x : ℝ) (hA : 0 < A) (hV : 0 < V) (hx : 0 ≤ x) (h0 : ∀ w ∈ W, 0 < w) (h1 : W.sum = A) (h2 : (W.map fun w => w ^ 2).sum = V) :
    Real.exp (A ^ 2 / V * Real.log (1 + x * (V / A))) ≤ (W.map fun w => 1 + x * w).prod := by
  have hu : 0 < V / A := div_pos hV hA
  set u := V / A with hudef
  have key : ∀ W : Multiset ℝ, (∀ w ∈ W, 0 < w) →
      0 < (W.map fun w => 1 + x * w).prod ∧
      W.sum / u * Real.log (1 + x * u) + ((W.map fun w => w ^ 2).sum - u * W.sum) * (x / (u * (1 + x * u)) - Real.log (1 + x * u) / u ^ 2) ≤ Real.log (W.map fun w => 1 + x * w).prod := by
    intro W
    induction W using Multiset.induction_on with
    | empty => intro _; simp
    | cons w W ih =>
      intro h
      obtain ⟨p, l⟩ := ih fun v hv => h v (Multiset.mem_cons_of_mem hv)
      have w0 := h w (Multiset.mem_cons_self w W)
      have a : 0 < 1 + x * w := by positivity
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
      refine ⟨mul_pos a p, ?_⟩
      rw [Real.log_mul a.ne' p.ne']
      have := one_zero_lower w u x w0 hu hx
      refine le_trans (le_of_eq ?_) (add_le_add this l)
      ring
  obtain ⟨p, l⟩ := key W h0
  have e : V - u * A = 0 := by rw [hudef]; field_simp; ring
  rw [h1, h2, e, zero_mul, add_zero] at l
  have e2 : A / u = A ^ 2 / V := by rw [hudef]; field_simp
  rw [e2] at l
  calc Real.exp (A ^ 2 / V * Real.log (1 + x * u)) ≤ Real.exp (Real.log (W.map fun w => 1 + x * w).prod) := Real.exp_le_exp.mpr l
    _ = _ := Real.exp_log p

variable (N : Net) (K : N.E → ℝ)

/-- the number under the root: `V = (4 A + 3 A² - B) / 6` is the sum of the squares of the weights of the zeros; it is at least 2 -/
theorem two_le_squares (hK : ∀ e, 0 ≤ K e) (h2 : 2 ≤ Fintype.card N.V) : 2 ≤ ((weights N K).map fun w => w ^ 2).sum := by
  have hcard := weights_card N K
  obtain ⟨w, hw⟩ : ∃ w, w ∈ weights N K := Multiset.card_pos_iff_exists_mem.mp (by omega)
  have := weights_pair N K hK h2 w hw
  have := one_le_pow₀ (n := 2) (one_le_weights N K w hw)
  linarith

/-- **The lower limit from the circle theorem.** With `V = (4 A + 3 A² - B) / 6`: `(1 + sinh² h V / A) ^ (A² / (2 V)) ≤ ⟨exp (h S)⟩`. -/
theorem circle_lower (hK : ∀ e, 0 ≤ K e) (h2 : 2 ≤ Fintype.card N.V) (h : ℝ) :
    let A := mean N K fun σ => total N σ ^ 2
    let B := mean N K fun σ => total N σ ^ 4
    let V := (4 * A + 3 * A ^ 2 - B) / 6
    2 ≤ V ∧ Real.exp (A ^ 2 / (2 * V) * Real.log (1 + Real.sinh h ^ 2 * (V / A))) ≤ mean N K fun σ => Real.exp (h * total N σ) := by
  intro A B V
  have hZ := Z_pos N K
  have ma : mom N K (fun _ => 1) 2 0 / mom N K (fun _ => 1) 0 0 = A := by rw [mom_total, mom_Z]; rfl
  have mb : mom N K (fun _ => 1) 4 0 / mom N K (fun _ => 1) 0 0 = B := by rw [mom_total, mom_Z]; rfl
  have mf : mom N K (fun _ => 1) 0 h = mom N K (fun _ => 1) 0 0 * mean N K fun σ => Real.exp (h * total N σ) := by
    rw [mom_total_zero, mom_Z]; show _ = Z N K * (_ / Z N K); rw [mul_div_cancel₀ _ hZ.ne']
  obtain ⟨s1, s2⟩ := weights_moments N K hK
  rw [ma] at s1
  rw [ma, mb] at s2
  have hV := two_le_squares N K hK h2
  rw [s2] at hV
  have hA : 0 < A := (window N K hK h2 h).1
  have pos : ∀ w ∈ weights N K, 0 < w := fun w hw => lt_of_lt_of_le one_pos (one_le_weights N K w hw)
  have := many_zeros_lower (weights N K) A V (Real.sinh h ^ 2) hA (show (0 : ℝ) < V from lt_of_lt_of_le two_pos hV) (sq_nonneg _) pos s1 s2
  have pr := product N K hK h
  have hp := mom_pos N K (fun _ => 1) 0
  have fpos : 0 < mean N K fun σ => Real.exp (h * total N σ) := by
    have := mom_pos N K (fun _ => 1) h
    rw [mf] at this
    exact pos_of_mul_pos_right this hp.le
  refine ⟨hV, le_of_sq_le_sq ?_ fpos.le⟩
  rw [mf, mul_pow] at pr
  rw [mul_left_cancel₀ (pow_ne_zero 2 hp.ne') pr, ← Real.exp_nat_mul]
  refine le_trans (le_of_eq ?_) this
  congr 1
  push_cast
  field_simp

end lower

section limit
/-- `a_n sinh² (t / √a_n) → t²` when `a_n → ∞` -/
theorem sinh_limit {A : ℕ → ℝ} (hA : Tendsto A atTop atTop) (t : ℝ) : Tendsto (fun n => Real.sinh (t / √(A n)) ^ 2 * A n) atTop (𝓝 (t ^ 2)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have r : Tendsto (fun n => √(A n)) atTop atTop := Real.tendsto_sqrt_atTop.comp hA
  have y : Tendsto (fun n => t / √(A n)) atTop (𝓝 0) := r.const_div_atTop t
  have pos : ∀ᶠ n in atTop, 0 < A n := hA.eventually_gt_atTop 0
  have y' : Tendsto (fun n => t / √(A n)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨y, pos.mono fun n hn => ?_⟩
    exact div_ne_zero ht (Real.sqrt_ne_zero'.mpr hn)
  have s := (Real.hasDerivAt_sinh 0).tendsto_slope_zero.comp y'
  simp only [zero_add, Real.sinh_zero, sub_zero, Real.cosh_zero, smul_eq_mul] at s
  have s2 := (s.const_mul t).pow 2
  rw [mul_one] at s2
  refine s2.congr' (pos.mono fun n hn => ?_)
  have h1 : √(A n) ≠ 0 := Real.sqrt_ne_zero'.mpr hn
  simp only [Function.comp]
  have h2 : A n = √(A n) ^ 2 := (Real.sq_sqrt hn.le).symm
  nth_rewrite 4 [h2]
  field_simp

/-- **The window in the limit of large magnets.** Take any sequence of finite networks with couplings that are not negative, at any temperatures. If the second moment `A` grows without limit,
if the ratio `⟨S⁴⟩ / ⟨S²⟩²` tends to a number `q < 3` and if `⟨exp (t S / √A)⟩` tends to `F`, then `q` alone encloses `F`. -/
theorem window_limit (N : ℕ → Net) (K : ∀ n, (N n).E → ℝ) (hK : ∀ n e, 0 ≤ K n e) (h2 : ∀ n, 2 ≤ Fintype.card (N n).V) (q t F : ℝ) (hq3 : q < 3)
    (hA : Tendsto (fun n => mean (N n) (K n) fun σ => total (N n) σ ^ 2) atTop atTop)
    (hq : Tendsto (fun n => (mean (N n) (K n) fun σ => total (N n) σ ^ 4) / (mean (N n) (K n) fun σ => total (N n) σ ^ 2) ^ 2) atTop (𝓝 q))
    (hF : Tendsto (fun n => mean (N n) (K n) fun σ => Real.exp (t / √(mean (N n) (K n) fun σ => total (N n) σ ^ 2) * total (N n) σ)) atTop (𝓝 F)) :
    1 ≤ q ∧ 1 + (Real.cosh (t * √q) - 1) / q ≤ F ∧ Real.exp (1 / (4 * ((3 - q) / 12)) * Real.log (1 + 2 * ((3 - q) / 12) * t ^ 2)) ≤ F ∧
    F ≤ (1 + √((3 - q) / 12) * t ^ 2) * Real.exp ((1 / 2 - √((3 - q) / 12)) * t ^ 2) ∧ F ≤ Real.exp (t ^ 2 / 2) := by
  set A : ℕ → ℝ := fun n => mean (N n) (K n) fun σ => total (N n) σ ^ 2 with hAdef
  set B : ℕ → ℝ := fun n => mean (N n) (K n) fun σ => total (N n) σ ^ 4 with hBdef
  have W := fun n => window (N n) (K n) (hK n) (h2 n) (t / √(A n))
  have pos : ∀ n, 0 < A n := fun n => (W n).1
  have q1 : 1 ≤ q := ge_of_tendsto' hq fun n => by
    rw [le_div_iff₀ (pow_pos (pos n) 2), one_mul]; exact (W n).2.1
  have qpos : 0 < q := lt_of_lt_of_le one_pos q1
  have sl := sinh_limit hA t
  have inv : Tendsto (fun n => (A n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hA
  -- the number under the root, divided by `A²`
  have und : Tendsto (fun n => (4 * (A n)⁻¹ + 3 - B n / A n ^ 2) / 12) atTop (𝓝 ((3 - q) / 12)) := by
    have := (((inv.const_mul 4).add_const 3).sub hq).div_const 12
    simpa using this
  have root : Tendsto (fun n => √((4 * (A n)⁻¹ + 3 - B n / A n ^ 2) / 12)) atTop (𝓝 (√((3 - q) / 12))) := und.sqrt
  have hm : ∀ n, √((4 * A n + 3 * A n ^ 2 - B n) / 12) = A n * √((4 * (A n)⁻¹ + 3 - B n / A n ^ 2) / 12) := by
    intro n
    have := (pos n).ne'
    have e : (4 * A n + 3 * A n ^ 2 - B n) / 12 = A n ^ 2 * ((4 * (A n)⁻¹ + 3 - B n / A n ^ 2) / 12) := by field_simp
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pos n).le]
  refine ⟨q1, ?_, ?_, ?_, ?_⟩
  · -- lower limit from positive probabilities
    have l1 : Tendsto (fun n => 1 + (B n / A n ^ 2)⁻¹ * (Real.cosh (t * √(B n / A n ^ 2)) - 1)) atTop (𝓝 (1 + q⁻¹ * (Real.cosh (t * √q) - 1))) :=
      ((hq.inv₀ qpos.ne').mul (((Real.continuous_cosh.tendsto _).comp (hq.sqrt.const_mul t)).sub_const 1)).const_add 1
    have := le_of_tendsto_of_tendsto' l1 hF fun n => by
      refine le_trans (le_of_eq ?_) (W n).2.2.2.1
      have p := pos n
      have e1 : t / √(A n) * √(B n / A n) = t * √(B n / A n ^ 2) := by
        have : √(B n / A n ^ 2) = √(B n / A n) / √(A n) := by
          rw [show B n / A n ^ 2 = B n / A n / A n by rw [sq, div_div], Real.sqrt_div' _ p.le]
        rw [this]; ring
      show _ = 1 + A n ^ 2 / B n * (Real.cosh (t / √(A n) * √(B n / A n)) - 1)
      rw [e1, inv_div]
    rwa [inv_mul_eq_div] at this
  · -- lower limit from the circle theorem
    have s0 : (0 : ℝ) < (3 - q) / 12 := by linarith
    have C := fun n => circle_lower (N n) (K n) (hK n) (h2 n) (t / √(A n))
    have und6 : Tendsto (fun n => (4 * (A n)⁻¹ + 3 - B n / A n ^ 2) / 6) atTop (𝓝 (2 * ((3 - q) / 12))) := by
      have := und.const_mul 2
      refine this.congr fun n => by ring
    have a1 : Tendsto (fun n => 1 + Real.sinh (t / √(A n)) ^ 2 * A n * ((4 * (A n)⁻¹ + 3 - B n / A n ^ 2) / 6)) atTop (𝓝 (1 + t ^ 2 * (2 * ((3 - q) / 12)))) := (sl.mul und6).const_add 1
    have a2 := a1.log (by positivity : 1 + t ^ 2 * (2 * ((3 - q) / 12)) ≠ 0)
    have a3 : Tendsto (fun n => (2 * ((4 * (A n)⁻¹ + 3 - B n / A n ^ 2) / 6))⁻¹) atTop (𝓝 ((2 * (2 * ((3 - q) / 12)))⁻¹)) := (und6.const_mul 2).inv₀ (by positivity)
    have a4 := (Real.continuous_exp.tendsto _).comp (a3.mul a2)
    have := le_of_tendsto_of_tendsto' a4 hF fun n => by
      refine le_trans (le_of_eq ?_) (C n).2
      have p := (pos n).ne'
      have v : (4 * A n + 3 * A n ^ 2 - B n) / 6 = A n ^ 2 * ((4 * (A n)⁻¹ + 3 - B n / A n ^ 2) / 6) := by field_simp
      have v0 : (4 * (A n)⁻¹ + 3 - B n / A n ^ 2) / 6 ≠ 0 := by
        have h2V := (C n).1
        intro h0
        rw [show (4 * (mean (N n) (K n) fun σ => total (N n) σ ^ 2) + 3 * (mean (N n) (K n) fun σ => total (N n) σ ^ 2) ^ 2 - mean (N n) (K n) fun σ => total (N n) σ ^ 4) / 6 = (4 * A n + 3 * A n ^ 2 - B n) / 6 from rfl, v, h0, mul_zero] at h2V
        linarith
      show Real.exp _ = Real.exp (A n ^ 2 / (2 * ((4 * A n + 3 * A n ^ 2 - B n) / 6)) * Real.log (1 + Real.sinh (t / √(A n)) ^ 2 * ((4 * A n + 3 * A n ^ 2 - B n) / 6 / A n)))
      rw [v]
      congr 1
      have e1 : A n ^ 2 / (2 * (A n ^ 2 * ((4 * (A n)⁻¹ + 3 - B n / A n ^ 2) / 6))) = (2 * ((4 * (A n)⁻¹ + 3 - B n / A n ^ 2) / 6))⁻¹ := by
        rw [mul_left_comm, div_mul_eq_div_div, div_self (pow_ne_zero 2 p), one_div]
      have e2 : A n ^ 2 * ((4 * (A n)⁻¹ + 3 - B n / A n ^ 2) / 6) / A n = A n * ((4 * (A n)⁻¹ + 3 - B n / A n ^ 2) / 6) := by
        rw [sq, mul_assoc, mul_div_cancel_left₀ _ p]
      beta_reduce
      rw [e1, e2, mul_assoc]
    refine le_trans (le_of_eq ?_) this
    congr 1
    have : 1 / (4 * ((3 - q) / 12)) = (2 * (2 * ((3 - q) / 12)))⁻¹ := by rw [one_div]; congr 1; ring
    rw [this]
    congr 2
    ring
  · -- upper limit from the circle theorem
    have a1 := ((sl.mul root).const_add 1).mul ((Real.continuous_exp.tendsto _).comp (sl.mul (root.const_sub (1 / 2))))
    have := le_of_tendsto_of_tendsto' hF a1 fun n => by
      refine ((W n).2.2.2.2.1).trans (le_of_eq ?_)
      show (1 + Real.sinh (t / √(A n)) ^ 2 * √((4 * A n + 3 * A n ^ 2 - B n) / 12)) * Real.exp (Real.sinh (t / √(A n)) ^ 2 * (A n / 2 - √((4 * A n + 3 * A n ^ 2 - B n) / 12))) = _
      rw [hm n]
      simp only [Function.comp]
      congr 1
      · ring
      · congr 1; ring
    refine this.trans (le_of_eq ?_)
    congr 1
    · ring
    · congr 1; ring
  · refine le_of_tendsto' hF fun n => ((W n).2.2.2.2.2).trans (le_of_eq ?_)
    show Real.exp ((t / √(A n)) ^ 2 / 2 * A n) = _
    rw [div_pow, Real.sq_sqrt (pos n).le]
    congr 1
    have := (pos n).ne'
    field_simp

end limit
end Magnet

#print axioms Magnet.ghs
#print axioms Magnet.gauss_upper
#print axioms Magnet.product
#print axioms Magnet.weights_moments
#print axioms Magnet.window
#print axioms Magnet.circle_lower
#print axioms Magnet.window_limit
#print axioms Magnet.ring_two_levels
#print axioms Magnet.ring_zeros
