import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positivity in the disc variable

Lean proof for the paper "Convergence of the numerical conformal bootstrap for four identical scalars"
by Dang Van Viet, Dresden, Germany, 30 December 2026.  Made with Claude, an AI model by Anthropic.

This file proves the core of Lemma 13, on which the speed of convergence in one dimension (Theorem 11) rests.
Put `ξ = (1 - v)/(1 + v)`.

* `mehler`: Mehler's formula for the Hermite functions at two equal arguments.  For `X ≥ 0` and `|v| < 1`
  `(1 - v²)^(-1/2) exp (2 X v/(1 + v)) = ∑ h_k² v^k`, where `h_k = H_k(√X)/√(2^k k!)` are the normalised Hermite
  polynomials at `√X`, given by their recursion.  Proof: both sides obey the same differential equation, and its
  recursion for the coefficients is the recursion of the squares `h_k²`.
* `kernel_pos`: so all Taylor coefficients in `v` of `(1 - v²)^(-1/2) exp (-X ξ)` are `≥ 0`.
* `mixture`: the same for `∫ (1 - v²)^(-1/2) exp (-X ξ) dμ(X)` with any positive measure `μ` on `X ≥ 0` for which
  these integrals exist.
* `factor_pos`: the same for `ξ^(-b)`, `b ≥ 0`.  `Pos.mul`, `Pos.add`, `Pos.smul`: products, sums and factors `≥ 0`.
* `core`: all Taylor coefficients of `(1 - v²)^(-1/2) ξ^(-b) ∫ exp (-X ξ) dμ(X)` are `≥ 0`.

Not in this file: the integral of Bessel functions that gives the Legendre function `Q` such a measure, the recursion of the
blocks, and the rest of the proof of Theorem 11.
-/

open Complex Metric Set Filter Topology

noncomputable section

namespace Positivity

/-- normalised Hermite polynomials at the place `√X`: `h_k = H_k(√X) / √(2^k k!)`, by their recursion -/
def h (X : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => √(2 * X)
  | (k + 2) => (√(2 * X) * h X (k + 1) - √(k + 1) * h X k) / √(k + 2)

/-- the generating function on the unit disc -/
def Phi (X : ℝ) (v : ℂ) : ℂ := (1 - v ^ 2) ^ (-(1 / 2) : ℂ) * exp (2 * X * v / (1 + v))

/-! ### the squares of the `h_k` -/

lemma a_step (X : ℝ) (hX : 0 ≤ X) (k : ℕ) :
    ((k : ℝ) + 2) * h X (k + 2) ^ 2 = 2 * X * h X (k + 1) ^ 2
      - 2 * (√(2 * X) * √(k + 1) * h X (k + 1) * h X k) + (k + 1) * h X k ^ 2 := by
  have h1 : √((k : ℝ) + 2) ^ 2 = k + 2 := Real.sq_sqrt (by positivity)
  have h2 : √((k : ℝ) + 1) ^ 2 = k + 1 := Real.sq_sqrt (by positivity)
  have h3 : √(2 * X) ^ 2 = 2 * X := Real.sq_sqrt (by positivity)
  have h0 : √((k : ℝ) + 2) ≠ 0 := by positivity
  have hk : √((k : ℝ) + 2) * h X (k + 2) = √(2 * X) * h X (k + 1) - √(k + 1) * h X k := by
    rw [h]; field_simp
  calc ((k : ℝ) + 2) * h X (k + 2) ^ 2 = (√((k : ℝ) + 2) * h X (k + 2)) ^ 2 := by rw [mul_pow, h1]
    _ = (√(2 * X) * h X (k + 1) - √(k + 1) * h X k) ^ 2 := by rw [hk]
    _ = _ := by linear_combination h X (k + 1) ^ 2 * h3 + h X k ^ 2 * h2

lemma b_step (X : ℝ) (hX : 0 ≤ X) (k : ℕ) :
    √(2 * X) * √((k : ℝ) + 2) * h X (k + 2) * h X (k + 1)
      = 2 * X * h X (k + 1) ^ 2 - √(2 * X) * √(k + 1) * h X (k + 1) * h X k := by
  have h3 : √(2 * X) ^ 2 = 2 * X := Real.sq_sqrt (by positivity)
  have h0 : √((k : ℝ) + 2) ≠ 0 := by positivity
  have hk : √((k : ℝ) + 2) * h X (k + 2) = √(2 * X) * h X (k + 1) - √(k + 1) * h X k := by
    rw [h]; field_simp
  linear_combination √(2 * X) * h X (k + 1) * hk + h X (k + 1) ^ 2 * h3

/-- the recursion with four terms for the squares -/
lemma a_rec (X : ℝ) (hX : 0 ≤ X) (k : ℕ) :
    ((k : ℝ) + 3) * h X (k + 3) ^ 2 = (2 * X - (k + 2)) * h X (k + 2) ^ 2
      + ((k + 2) - 2 * X) * h X (k + 1) ^ 2 + (k + 1) * h X k ^ 2 := by
  have e1 := a_step X hX (k + 1)
  have e2 := a_step X hX k
  have e3 := b_step X hX k
  push_cast at e1
  have s1 : √((k : ℝ) + 1 + 1) = √((k : ℝ) + 2) := by ring_nf
  rw [s1] at e1
  have e1' : ((k : ℝ) + 3) * h X (k + 3) ^ 2 = 2 * X * h X (k + 2) ^ 2
      - 2 * (√(2 * X) * √(k + 2) * h X (k + 2) * h X (k + 1)) + (k + 2) * h X (k + 1) ^ 2 := by
    have : (k : ℝ) + 1 + 2 = k + 3 := by ring
    rw [this] at e1
    have t : (k : ℝ) + 1 + 1 = k + 2 := by ring
    rw [t] at e1
    exact e1
  linear_combination e1' + e2 - 2 * e3

lemma a_zero (X : ℝ) : h X 0 ^ 2 = 1 := by simp [h]
lemma a_one (X : ℝ) (hX : 0 ≤ X) : h X 1 ^ 2 = 2 * X := by
  simp only [h]; exact Real.sq_sqrt (by positivity)
lemma a_two (X : ℝ) (hX : 0 ≤ X) : h X 2 ^ 2 = (2 * X - 1) ^ 2 / 2 := by
  have h3 : √(2 * X) * √(2 * X) = 2 * X := Real.mul_self_sqrt (by positivity)
  have e : h X 2 = (2 * X - 1) / √2 := by
    have e0 : h X 2 = (√(2 * X) * √(2 * X) - √(((0 : ℕ) : ℝ) + 1) * 1) / √(((0 : ℕ) : ℝ) + 2) := rfl
    rw [e0, h3]
    norm_num
  rw [e, div_pow, Real.sq_sqrt (by norm_num)]

/-! ### the generating function -/

lemma hs_congr {E : Type*} [AddCommMonoid E] [TopologicalSpace E] {f g : ℕ → E} {a b : E}
    (hh : HasSum f a) (hf : ∀ n, g n = f n) (hb : b = a) : HasSum g b := by
  have : g = f := funext hf
  rw [this, hb]
  exact hh

lemma one_add_ne {v : ℂ} (hv : ‖v‖ < 1) : (1 : ℂ) + v ≠ 0 := by
  intro h0
  have : v = -1 := by linear_combination h0
  rw [this, norm_neg, norm_one] at hv
  exact lt_irrefl _ hv

lemma one_sub_ne {v : ℂ} (hv : ‖v‖ < 1) : (1 : ℂ) - v ≠ 0 := by
  intro h0
  have : v = 1 := by linear_combination -h0
  rw [this, norm_one] at hv
  exact lt_irrefl _ hv

lemma slit {v : ℂ} (hv : ‖v‖ < 1) : (1 - v ^ 2 : ℂ) ∈ Complex.slitPlane := by
  left
  have h1 : (v ^ 2).re ≤ ‖v ^ 2‖ := Complex.re_le_norm _
  have h2 : ‖v ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hv two_ne_zero
  rw [Complex.sub_re, Complex.one_re]; linarith

lemma phi_deriv (X : ℝ) {v : ℂ} (hv : ‖v‖ < 1) :
    HasDerivAt (Phi X) ((v / (1 - v ^ 2) + 2 * X / (1 + v) ^ 2) * Phi X v) v := by
  have hn := one_add_ne hv
  have hs := slit hv
  have h0 : (1 - v ^ 2 : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hs
  have d1 : HasDerivAt (fun v : ℂ => 1 - v ^ 2) (-(2 * v)) v := by
    simpa using ((hasDerivAt_pow 2 v).const_sub 1)
  have d2 := d1.cpow_const (c := (-(1 / 2) : ℂ)) hs
  have d3 : HasDerivAt (fun v : ℂ => 2 * X * v / (1 + v)) ((2 * X) / (1 + v) ^ 2) v := by
    have := ((hasDerivAt_id' v).const_mul (2 * (X : ℂ))).div ((hasDerivAt_id' v).const_add 1) hn
    refine HasDerivAt.congr_deriv this ?_
    field_simp
    ring
  have d4 := d3.cexp
  have d5 := d2.mul d4
  have hc : (1 - v ^ 2 : ℂ) ^ (-(1 / 2) - 1 : ℂ) = (1 - v ^ 2) ^ (-(1 / 2) : ℂ) / (1 - v ^ 2) := by
    rw [Complex.cpow_sub _ _ h0, Complex.cpow_one]
  rw [hc] at d5
  have d6 : HasDerivAt (Phi X) _ v := d5
  refine d6.congr_deriv ?_
  unfold Phi
  field_simp

lemma phi_ode (X : ℝ) {v : ℂ} (hv : ‖v‖ < 1) :
    (1 + v - v ^ 2 - v ^ 3) * deriv (Phi X) v = (2 * X + (1 - 2 * X) * v + v ^ 2) * Phi X v := by
  rw [(phi_deriv X hv).deriv]
  have hn := one_add_ne hv
  have hm := one_sub_ne hv
  have h0 : (1 - v ^ 2 : ℂ) = (1 - v) * (1 + v) := by ring
  rw [h0]
  field_simp
  ring

/-- Taylor coefficients of the generating function -/
def c (X : ℝ) (n : ℕ) : ℂ := ((n.factorial : ℂ))⁻¹ * iteratedDeriv n (Phi X) 0

lemma phi_diff (X : ℝ) : DifferentiableOn ℂ (Phi X) (ball 0 1) := fun v hv =>
  (phi_deriv X (by simpa using hv)).differentiableAt.differentiableWithinAt

lemma phi_sum (X : ℝ) {v : ℂ} (hv : ‖v‖ < 1) : HasSum (fun n => c X n * v ^ n) (Phi X v) := by
  have := Complex.hasSum_taylorSeries_on_ball (phi_diff X) (z := v) (by simpa using hv)
  refine hs_congr this (fun n => ?_) rfl
  simp only [c, sub_zero, smul_eq_mul]
  ring

lemma dphi_sum (X : ℝ) {v : ℂ} (hv : ‖v‖ < 1) :
    HasSum (fun n : ℕ => ((n : ℂ) + 1) * c X (n + 1) * v ^ n) (deriv (Phi X) v) := by
  have hd : DifferentiableOn ℂ (deriv (Phi X)) (ball 0 1) := (phi_diff X).deriv isOpen_ball
  have := Complex.hasSum_taylorSeries_on_ball hd (z := v) (by simpa using hv)
  refine hs_congr this (fun n => ?_) rfl
  rw [← iteratedDeriv_succ']
  have hf : ((n.factorial : ℂ)) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  simp only [c, sub_zero, smul_eq_mul, Nat.factorial_succ]
  push_cast
  field_simp

/-- multiplication by the variable -/
def shift (f : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | (n + 1) => f n

lemma shift_sum {f : ℕ → ℂ} {v s : ℂ} (hf : HasSum (fun n => f n * v ^ n) s) :
    HasSum (fun n => shift f n * v ^ n) (v * s) := by
  have h1 : HasSum (fun n => shift f (n + 1) * v ^ (n + 1)) (v * s) := by
    have := hf.mul_left v
    refine hs_congr this (fun n => ?_) rfl
    simp only [shift, pow_succ]
    ring
  have := (hasSum_nat_add_iff (f := fun n => shift f n * v ^ n) 1).1 h1
  simpa [shift] using this

lemma coeff_zero {e : ℕ → ℂ} (he : ∀ v : ℂ, ‖v‖ < 1 → HasSum (fun n => e n * v ^ n) 0) (n : ℕ) :
    e n = 0 := by
  have hp : HasFPowerSeriesAt (0 : ℂ → ℂ) (FormalMultilinearSeries.ofScalars ℂ e) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with v hv
    have := he v (by simpa using hv)
    simpa [FormalMultilinearSeries.coeff_ofScalars, mul_comm, smul_eq_mul] using this
  have h2 : (FormalMultilinearSeries.ofScalars ℂ e).coeff n
      = (0 : FormalMultilinearSeries ℂ ℂ ℂ).coeff n := by rw [hp.eq_zero]
  rw [FormalMultilinearSeries.coeff_ofScalars] at h2
  rw [h2]
  rfl

/-- the differential equation, read off order by order -/
lemma order (X : ℝ) (n : ℕ) :
    (fun n : ℕ => ((n : ℂ) + 1) * c X (n + 1)) n + shift (fun n : ℕ => ((n : ℂ) + 1) * c X (n + 1)) n
      - shift (shift (fun n : ℕ => ((n : ℂ) + 1) * c X (n + 1))) n
      - shift (shift (shift (fun n : ℕ => ((n : ℂ) + 1) * c X (n + 1)))) n
      - (2 * X * c X n + (1 - 2 * X) * shift (c X) n + shift (shift (c X)) n) = 0 := by
  revert n
  refine coeff_zero (fun v hv => ?_)
  have D := dphi_sum X hv
  have S := phi_sum X hv
  have D1 := shift_sum D
  have D2 := shift_sum D1
  have D3 := shift_sum D2
  have S1 := shift_sum S
  have S2 := shift_sum S1
  have T := (((D.add D1).sub D2).sub D3).sub
    (((S.mul_left (2 * (X : ℂ))).add (S1.mul_left (1 - 2 * (X : ℂ)))).add S2)
  refine hs_congr T (fun n => by ring) ?_
  have := phi_ode X hv
  linear_combination -this

lemma c_rec (X : ℝ) (k : ℕ) :
    ((k : ℂ) + 3) * c X (k + 3) = (2 * X - (k + 2)) * c X (k + 2)
      + ((k + 2) - 2 * X) * c X (k + 1) + (k + 1) * c X k := by
  have := order X (k + 2)
  cases k with
  | zero =>
    simp only [shift] at this
    push_cast at this ⊢
    linear_combination this
  | succ m =>
    simp only [shift] at this
    push_cast at this ⊢
    linear_combination this

lemma c_zero (X : ℝ) : c X 0 = 1 := by simp [c, Phi]
lemma c_one (X : ℝ) : c X 1 = 2 * X := by
  have := order X 0
  simp only [shift, c_zero] at this
  push_cast at this
  linear_combination this
lemma c_two (X : ℝ) : c X 2 = (2 * X - 1) ^ 2 / 2 := by
  have := order X 1
  simp only [shift, c_zero] at this
  push_cast at this
  have h1 := c_one X
  rw [h1] at this
  linear_combination this / 2

/-- the Taylor coefficients are the squares `h_k²` -/
lemma c_eq (X : ℝ) (hX : 0 ≤ X) (n : ℕ) : c X n = ((h X n ^ 2 : ℝ) : ℂ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rw [c_zero, a_zero]; simp
    | 1, _ => rw [c_one, a_one X hX]; push_cast; ring
    | 2, _ => rw [c_two, a_two X hX]; push_cast; ring
    | (k + 3), ih =>
      have r := c_rec X k
      rw [ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)] at r
      have q := congrArg (fun x : ℝ => (x : ℂ)) (a_rec X hX k)
      push_cast at q r
      have hk : ((k : ℂ) + 3) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (k + 2))
      apply mul_left_cancel₀ hk
      push_cast
      linear_combination r - q

/-- **Mehler's formula at two equal arguments.** -/
theorem mehler (X : ℝ) (hX : 0 ≤ X) {v : ℝ} (hv : |v| < 1) :
    HasSum (fun n => h X n ^ 2 * v ^ n)
      ((1 - v ^ 2) ^ (-(1 / 2) : ℝ) * Real.exp (2 * X * v / (1 + v))) := by
  have hv' : ‖(v : ℂ)‖ < 1 := by simpa using hv
  have S := phi_sum X hv'
  have h1 : 0 ≤ 1 - v ^ 2 := by nlinarith [abs_lt.1 hv, sq_abs v]
  have e : Phi X v = (((1 - v ^ 2) ^ (-(1 / 2) : ℝ) * Real.exp (2 * X * v / (1 + v)) : ℝ) : ℂ) := by
    unfold Phi
    push_cast
    rw [Complex.ofReal_cpow h1]
    push_cast
    rfl
  rw [e] at S
  have S' : HasSum (fun n => ((h X n ^ 2 * v ^ n : ℝ) : ℂ))
      (((1 - v ^ 2) ^ (-(1 / 2) : ℝ) * Real.exp (2 * X * v / (1 + v)) : ℝ) : ℂ) := by
    refine hs_congr S (fun n => ?_) rfl
    rw [c_eq X hX n]; push_cast; ring
  exact_mod_cast S'

/-! ### functions with coefficients `≥ 0` -/

/-- `f` has on `(-1, 1)` a power series with all coefficients `≥ 0` -/
def Pos (f : ℝ → ℝ) : Prop := ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧
  ∀ v : ℝ, |v| < 1 → HasSum (fun n => a n * v ^ n) (f v)

/-- the kernel `(1 - v²)^(-1/2) exp (-X ξ)`, `ξ = (1 - v)/(1 + v)` -/
def K (X v : ℝ) : ℝ := (1 - v ^ 2) ^ (-(1 / 2) : ℝ) * Real.exp (-X * ((1 - v) / (1 + v)))

/-- its coefficients -/
def a (X : ℝ) (n : ℕ) : ℝ := Real.exp (-X) * h X n ^ 2

lemma a_nonneg (X : ℝ) (n : ℕ) : 0 ≤ a X n := by unfold a; positivity

lemma kernel (X : ℝ) (hX : 0 ≤ X) {v : ℝ} (hv : |v| < 1) :
    HasSum (fun n => a X n * v ^ n) (K X v) := by
  have hn : 1 + v ≠ 0 := by linarith [(abs_lt.1 hv).1]
  have := (mehler X hX hv).mul_left (Real.exp (-X))
  refine hs_congr this (fun n => by unfold a; ring) ?_
  unfold K
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- **All Taylor coefficients in `v` of `(1 - v²)^(-1/2) exp (-X ξ)` are `≥ 0`.** -/
theorem kernel_pos (X : ℝ) (hX : 0 ≤ X) : Pos (K X) :=
  ⟨a X, a_nonneg X, fun _ hv => kernel X hX hv⟩

lemma h_cont (n : ℕ) : Continuous (fun X => h X n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => exact continuous_const
    | 1, _ =>
      have : (fun X => h X 1) = fun X => √(2 * X) := rfl
      rw [this]; fun_prop
    | (k + 2), ih =>
      have h1 := ih (k + 1) (by omega)
      have h2 := ih k (by omega)
      have e : (fun X => h X (k + 2))
          = fun X => (√(2 * X) * h X (k + 1) - √((k : ℝ) + 1) * h X k) / √((k : ℝ) + 2) := rfl
      rw [e]
      fun_prop

lemma a_cont (n : ℕ) : Continuous (fun X => a X n) := by
  have := h_cont n
  unfold a
  fun_prop

open MeasureTheory

/-- **Mixtures.**  An integral over `X ≥ 0` with any positive measure keeps the coefficients `≥ 0`. -/
theorem mixture (μ : Measure ℝ) (hμ : ∀ᵐ X ∂μ, 0 ≤ X)
    (hi : ∀ v : ℝ, |v| < 1 → Integrable (fun X => K X v) μ) : Pos (fun v => ∫ X, K X v ∂μ) := by
  have term : ∀ (n : ℕ) (r : ℝ), 0 ≤ r → r < 1 → ∀ᵐ X ∂μ, a X n * r ^ n ≤ K X r := by
    intro n r h0 h1
    filter_upwards [hμ] with X hX
    have S := kernel X hX (v := r) (by rwa [abs_of_nonneg h0])
    exact le_hasSum S n (fun m _ => mul_nonneg (a_nonneg X m) (pow_nonneg h0 m))
  have hin : ∀ n, Integrable (fun X => a X n) μ := by
    intro n
    refine Integrable.mono' ((hi (1 / 2) (by norm_num [abs_of_pos])).const_mul (2 ^ n))
      (a_cont n).aestronglyMeasurable ?_
    filter_upwards [term n (1 / 2) (by norm_num) (by norm_num)] with X hX
    rw [Real.norm_of_nonneg (a_nonneg X n)]
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    calc a X n = 2 ^ n * (a X n * (1 / 2) ^ n) := by
          rw [one_div, inv_pow]; field_simp
      _ ≤ 2 ^ n * K X (1 / 2) := mul_le_mul_of_nonneg_left hX h2.le
  refine ⟨fun n => ∫ X, a X n ∂μ, fun n => integral_nonneg (fun X => a_nonneg X n), fun v hv => ?_⟩
  have hr0 : 0 ≤ |v| := abs_nonneg v
  have hin' : ∀ n, Integrable (fun X => a X n * v ^ n) μ := fun n => (hin n).mul_const _
  have hin'' : ∀ n, Integrable (fun X => a X n * |v| ^ n) μ := fun n => (hin n).mul_const _
  have nrm : ∀ n X, ‖a X n * v ^ n‖ = a X n * |v| ^ n := by
    intro n X
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (a_nonneg X n)]
  have hs : Summable (fun n => ∫ X, ‖a X n * v ^ n‖ ∂μ) := by
    refine summable_of_sum_le (c := ∫ X, K X |v| ∂μ)
      (fun n => integral_nonneg (fun X => norm_nonneg _)) (fun u => ?_)
    have e : ∑ n ∈ u, ∫ X, ‖a X n * v ^ n‖ ∂μ = ∫ X, ∑ n ∈ u, a X n * |v| ^ n ∂μ := by
      rw [integral_finsetSum u (fun n _ => hin'' n)]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      exact integral_congr_ae (Filter.Eventually.of_forall (fun X => nrm n X))
    rw [e]
    refine integral_mono_ae (integrable_finsetSum u (fun n _ => hin'' n))
      (hi |v| (by rwa [abs_abs])) ?_
    filter_upwards [hμ] with X hX
    have S := kernel X hX (v := |v|) (by rwa [abs_abs])
    exact sum_le_hasSum u (fun m _ => mul_nonneg (a_nonneg X m) (pow_nonneg hr0 m)) S
  have H := hasSum_integral_of_summable_integral_norm hin' hs
  refine hs_congr H (fun n => ?_) ?_
  · exact (integral_mul_const (v ^ n) (fun X => a X n)).symm
  · refine integral_congr_ae ?_
    filter_upwards [hμ] with X hX
    exact (kernel X hX hv).tsum_eq.symm

lemma Pos.abs_summable {f : ℝ → ℝ} {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n)
    (hf : ∀ v : ℝ, |v| < 1 → HasSum (fun n => b n * v ^ n) (f v)) {v : ℝ} (hv : |v| < 1) :
    Summable (fun n => ‖b n * v ^ n‖) := by
  have := (hf |v| (by rwa [abs_abs])).summable
  refine this.congr (fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hb n)]

/-- products keep the coefficients `≥ 0` -/
theorem Pos.mul {f g : ℝ → ℝ} (hf : Pos f) (hg : Pos g) : Pos (fun v => f v * g v) := by
  obtain ⟨b, hb, hfb⟩ := hf
  obtain ⟨d, hd, hgd⟩ := hg
  refine ⟨fun n => ∑ p ∈ Finset.antidiagonal n, b p.1 * d p.2,
    fun n => Finset.sum_nonneg (fun p _ => mul_nonneg (hb _) (hd _)), fun v hv => ?_⟩
  have s1 := Pos.abs_summable hb hfb hv
  have s2 := Pos.abs_summable hd hgd hv
  have s3 := summable_norm_sum_mul_antidiagonal_of_summable_norm s1 s2
  have t := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm s1 s2
  rw [(hfb v hv).tsum_eq, (hgd v hv).tsum_eq] at t
  have H := s3.of_norm.hasSum
  rw [← t] at H
  refine hs_congr H (fun n => ?_) rfl
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [← Finset.mem_antidiagonal.1 hp, pow_add]
  ring

/-- sums keep the coefficients `≥ 0` -/
theorem Pos.add {f g : ℝ → ℝ} (hf : Pos f) (hg : Pos g) : Pos (fun v => f v + g v) := by
  obtain ⟨b, hb, hfb⟩ := hf
  obtain ⟨d, hd, hgd⟩ := hg
  exact ⟨fun n => b n + d n, fun n => add_nonneg (hb n) (hd n), fun v hv =>
    hs_congr ((hfb v hv).add (hgd v hv)) (fun n => by ring) rfl⟩

/-- so does a factor `≥ 0` -/
theorem Pos.smul {f : ℝ → ℝ} (hf : Pos f) {r : ℝ} (hr : 0 ≤ r) : Pos (fun v => r * f v) := by
  obtain ⟨b, hb, hfb⟩ := hf
  exact ⟨fun n => r * b n, fun n => mul_nonneg hr (hb n), fun v hv =>
    hs_congr ((hfb v hv).mul_left r) (fun n => by ring) rfl⟩

/-! ### the factor `ξ^(-b) = ((1 + v)/(1 - v))^b` -/

/-- its coefficients, by their recursion -/
def p (b : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2 * b
  | (k + 2) => (2 * b * p b (k + 1) + k * p b k) / (k + 2)

lemma p_nonneg (b : ℝ) (hb : 0 ≤ b) (n : ℕ) : 0 ≤ p b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [p]
    | 1, _ => simp only [p]; positivity
    | (k + 2), ih =>
      have h1 := ih (k + 1) (by omega)
      have h2 := ih k (by omega)
      simp only [p]
      positivity

/-- the factor on the unit disc -/
def Psi (b : ℝ) (v : ℂ) : ℂ := (1 + v) ^ (b : ℂ) * (1 - v) ^ (-(b : ℂ))

lemma slit_add {v : ℂ} (hv : ‖v‖ < 1) : (1 + v : ℂ) ∈ Complex.slitPlane := by
  left
  have := Complex.abs_re_le_norm v
  rw [Complex.add_re, Complex.one_re]
  linarith [(abs_le.1 this).1]

lemma slit_sub {v : ℂ} (hv : ‖v‖ < 1) : (1 - v : ℂ) ∈ Complex.slitPlane := by
  left
  have := Complex.abs_re_le_norm v
  rw [Complex.sub_re, Complex.one_re]
  linarith [(abs_le.1 this).2]

lemma psi_deriv (b : ℝ) {v : ℂ} (hv : ‖v‖ < 1) :
    HasDerivAt (Psi b) (2 * b / (1 - v ^ 2) * Psi b v) v := by
  have hp := slit_add hv
  have hm := slit_sub hv
  have hp0 := Complex.slitPlane_ne_zero hp
  have hm0 := Complex.slitPlane_ne_zero hm
  have d1 : HasDerivAt (fun v : ℂ => 1 + v) 1 v := (hasDerivAt_id' v).const_add 1
  have d2 : HasDerivAt (fun v : ℂ => 1 - v) (-1) v := (hasDerivAt_id' v).const_sub 1
  have e1 := d1.cpow_const (c := (b : ℂ)) hp
  have e2 := d2.cpow_const (c := (-(b : ℂ))) hm
  have e3 := e1.mul e2
  rw [Complex.cpow_sub _ _ hp0, Complex.cpow_sub _ _ hm0, Complex.cpow_one, Complex.cpow_one] at e3
  have e4 : HasDerivAt (Psi b) _ v := e3
  refine e4.congr_deriv ?_
  unfold Psi
  have h0 : (1 - v ^ 2 : ℂ) = (1 - v) * (1 + v) := by ring
  rw [h0]
  field_simp
  ring

/-- Taylor coefficients of the factor -/
def q (b : ℝ) (n : ℕ) : ℂ := ((n.factorial : ℂ))⁻¹ * iteratedDeriv n (Psi b) 0

lemma psi_diff (b : ℝ) : DifferentiableOn ℂ (Psi b) (ball 0 1) := fun v hv =>
  (psi_deriv b (by simpa using hv)).differentiableAt.differentiableWithinAt

lemma psi_sum (b : ℝ) {v : ℂ} (hv : ‖v‖ < 1) : HasSum (fun n => q b n * v ^ n) (Psi b v) := by
  have := Complex.hasSum_taylorSeries_on_ball (psi_diff b) (z := v) (by simpa using hv)
  refine hs_congr this (fun n => ?_) rfl
  simp only [q, sub_zero, smul_eq_mul]
  ring

lemma dpsi_sum (b : ℝ) {v : ℂ} (hv : ‖v‖ < 1) :
    HasSum (fun n : ℕ => ((n : ℂ) + 1) * q b (n + 1) * v ^ n) (deriv (Psi b) v) := by
  have hd : DifferentiableOn ℂ (deriv (Psi b)) (ball 0 1) := (psi_diff b).deriv isOpen_ball
  have := Complex.hasSum_taylorSeries_on_ball hd (z := v) (by simpa using hv)
  refine hs_congr this (fun n => ?_) rfl
  rw [← iteratedDeriv_succ']
  have hf : ((n.factorial : ℂ)) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  simp only [q, sub_zero, smul_eq_mul, Nat.factorial_succ]
  push_cast
  field_simp

lemma q_order (b : ℝ) (n : ℕ) :
    (fun n : ℕ => ((n : ℂ) + 1) * q b (n + 1)) n
      - shift (shift (fun n : ℕ => ((n : ℂ) + 1) * q b (n + 1))) n - 2 * b * q b n = 0 := by
  revert n
  refine coeff_zero (fun v hv => ?_)
  have D := dpsi_sum b hv
  have D2 := shift_sum (shift_sum D)
  have S := (psi_sum b hv).mul_left (2 * (b : ℂ))
  have T := (D.sub D2).sub S
  refine hs_congr T (fun n => by ring) ?_
  rw [(psi_deriv b hv).deriv]
  have h0 : (1 - v ^ 2 : ℂ) ≠ 0 := Complex.slitPlane_ne_zero (slit hv)
  field_simp
  ring

lemma q_eq (b : ℝ) (n : ℕ) : q b n = ((p b n : ℝ) : ℂ) := by
  have q0 : q b 0 = 1 := by simp [q, Psi]
  have q1 : q b 1 = 2 * b := by
    have := q_order b 0
    simp only [shift, q0] at this
    push_cast at this
    linear_combination this
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rw [q0]; simp [p]
    | 1, _ => rw [q1]; simp [p]
    | (k + 2), ih =>
      have r := q_order b (k + 1)
      have h1 := ih (k + 1) (by omega)
      have h2 := ih k (by omega)
      have hk : ((k : ℂ) + 2) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (k + 1))
      have e : ((k : ℂ) + 2) * q b (k + 2) = 2 * b * q b (k + 1) + k * q b k := by
        cases k with
        | zero =>
          simp only [shift] at r
          push_cast at r ⊢
          linear_combination r
        | succ m =>
          simp only [shift] at r
          push_cast at r ⊢
          linear_combination r
      apply mul_left_cancel₀ hk
      rw [e, h1, h2]
      simp only [p]
      push_cast
      field_simp

/-- the factor `((1 + v)/(1 - v))^b`, `b ≥ 0`, has coefficients `≥ 0` -/
theorem factor_pos (b : ℝ) (hb : 0 ≤ b) : Pos (fun v => ((1 + v) / (1 - v)) ^ b) := by
  refine ⟨p b, p_nonneg b hb, fun v hv => ?_⟩
  have hv' : ‖(v : ℂ)‖ < 1 := by simpa using hv
  have S := psi_sum b hv'
  have h1 : 0 < 1 + v := by linarith [(abs_lt.1 hv).1]
  have h2 : 0 < 1 - v := by linarith [(abs_lt.1 hv).2]
  have e : Psi b v = ((((1 + v) / (1 - v)) ^ b : ℝ) : ℂ) := by
    unfold Psi
    rw [Real.div_rpow h1.le h2.le, div_eq_mul_inv, ← Real.rpow_neg h2.le]
    push_cast
    rw [Complex.ofReal_cpow h1.le, Complex.ofReal_cpow h2.le]
    push_cast
    rfl
  rw [e] at S
  have S' : HasSum (fun n => ((p b n * v ^ n : ℝ) : ℂ)) ((((1 + v) / (1 - v)) ^ b : ℝ) : ℂ) := by
    refine hs_congr S (fun n => ?_) rfl
    rw [q_eq b n]; push_cast; ring
  exact_mod_cast S'

/-- **The core of Lemma 13.**  Let `μ` be a positive measure on `X ≥ 0` (in the paper: the measure
that the Legendre function `Q` has by its Bessel integral, `X = 2u`).  Then for every `b ≥ 0` all
Taylor coefficients in `v` of
`(1 - v²)^(-1/2) ξ^(-b) ∫ exp (-X ξ) dμ(X)`, `ξ = (1 - v)/(1 + v)`, are `≥ 0`. -/
theorem core (μ : Measure ℝ) (hμ : ∀ᵐ X ∂μ, 0 ≤ X)
    (hi : ∀ v : ℝ, |v| < 1 → Integrable (fun X => K X v) μ) (b : ℝ) (hb : 0 ≤ b) :
    Pos (fun v => ((1 + v) / (1 - v)) ^ b * ∫ X, K X v ∂μ) :=
  (factor_pos b hb).mul (mixture μ hμ hi)

end Positivity

#print axioms Positivity.mehler
#print axioms Positivity.mixture
#print axioms Positivity.factor_pos
#print axioms Positivity.core
