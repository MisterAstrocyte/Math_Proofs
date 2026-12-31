import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Cores of "from scaling to conformal for typical views" (agent conformal, 31 December 2026).  Made with Claude, an AI model by Anthropic.
1. `falls_to_zero`: a strength that tends to zero under repeated zooming is zero for almost every view (Step 5 of Theorem 1).
2. `drift_zero`: a finite quantity whose increments under the zoom are bounded above by something integrable has no drift
   (tool (T2), mean value: this fixes the size of the stress tensor to exactly 3).
3. `running_size`: the size read off from the two-point function can only fall when one zooms out (algebra).
4. `half_turns`: no axial vector is invariant under the half turns.
5. `vector_identity`: the identity behind the lemma on vector fields (`r³ N` does not increase).
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace Typical

theorem falls_to_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → Ω}
    (hZ : MeasurePreserving Z μ μ) {Q : Ω → ℝ} (hQ : Measurable Q) (h0 : ∀ x, 0 ≤ Q x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => Q (Z^[n] x)) atTop (𝓝 0)) : ∀ᵐ x ∂μ, Q x = 0 := by
  have hg : Measurable fun x => min (Q x) 1 := hQ.min measurable_const
  have g0 : ∀ x, 0 ≤ min (Q x) 1 := fun x => le_min (h0 x) zero_le_one
  have gb : ∀ x, ‖min (Q x) 1‖ ≤ 1 := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (g0 x)]; exact min_le_right _ _
  have i1 : Integrable (fun x => min (Q x) 1) μ :=
    Integrable.of_bound hg.aestronglyMeasurable 1 (Eventually.of_forall gb)
  -- the mean is not changed by zooming
  have e : ∀ n : ℕ, ∫ x, min (Q (Z^[n] x)) 1 ∂μ = ∫ x, min (Q x) 1 ∂μ := by
    intro n
    have hn := hZ.iterate n
    have := integral_map (μ := μ) hn.measurable.aemeasurable (f := fun x => min (Q x) 1) hg.aestronglyMeasurable
    rw [hn.map_eq] at this
    exact this.symm
  -- and it tends to zero
  have dc := tendsto_integral_of_dominated_convergence (μ := μ) (F := fun (n : ℕ) x => min (Q (Z^[n] x)) 1)
    (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ)) (fun n => (hg.comp (hZ.iterate n).measurable).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun x => gb _) (by
      filter_upwards [hlim] with x hx
      have := hx.min (tendsto_const_nhds (x := (1 : ℝ)))
      simpa using this)
  simp only [e, integral_zero] at dc
  have z : ∫ x, min (Q x) 1 ∂μ = 0 := tendsto_nhds_unique tendsto_const_nhds dc
  have := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall g0) i1).1 z
  filter_upwards [this] with x hx
  have hx' : min (Q x) 1 = 0 := hx
  rcases min_choice (Q x) 1 with h | h
  · rw [h] at hx'; exact hx'
  · rw [h] at hx'; norm_num at hx'

/-- truncation at height `M` -/
def tr (M : ℕ) (y : ℝ) : ℝ := max (min y M) (-M)

lemma tr_bound (M : ℕ) (y : ℝ) : |tr M y| ≤ M := by
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  unfold tr
  rw [abs_le]
  exact ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩

lemma tr_eq {M : ℕ} {y : ℝ} (h : |y| ≤ M) : tr M y = y := by
  rw [abs_le] at h
  unfold tr
  rw [min_eq_left h.2, max_eq_left h.1]

lemma tr_diff_le (M : ℕ) (u v : ℝ) : tr M u - tr M v ≤ max (u - v) 0 := by
  unfold tr
  rcases le_total u (M : ℝ) with h1 | h1 <;> rcases le_total v (M : ℝ) with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, h1, h2] <;>
    rcases max_cases u (-(M : ℝ)) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
    rcases max_cases v (-(M : ℝ)) with ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;>
    rcases max_cases (u - v) 0 with ⟨h5, h5'⟩ | ⟨h5, h5'⟩ <;>
    rcases max_cases (M : ℝ) (-(M : ℝ)) with ⟨h6, h6'⟩ | ⟨h6, h6'⟩ <;>
    linarith [Nat.cast_nonneg (α := ℝ) M]

lemma tr_abs_diff_le (M : ℕ) (u v : ℝ) : |tr M u - tr M v| ≤ |u - v| := by
  rw [abs_le]
  have h1 := tr_diff_le M u v
  have h2 := tr_diff_le M v u
  have h3 : max (u - v) 0 ≤ |u - v| := max_le (le_abs_self _) (abs_nonneg _)
  have h4 : max (v - u) 0 ≤ |u - v| := max_le (by rw [abs_sub_comm]; exact le_abs_self _) (abs_nonneg _)
  constructor <;> linarith

lemma tr_measurable (M : ℕ) : Measurable (tr M) := by
  unfold tr
  exact (measurable_id.min measurable_const).max measurable_const

theorem drift_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → Ω}
    (hZ : MeasurePreserving Z μ μ) {F : Ω → ℝ} (hF : Measurable F)
    (hp : Integrable (fun x => max (F (Z x) - F x) 0) μ) :
    Integrable (fun x => F (Z x) - F x) μ ∧ ∫ x, (F (Z x) - F x) ∂μ = 0 := by
  have hFZ : Measurable fun x => F (Z x) := hF.comp hZ.measurable
  have hG : ∀ M : ℕ, Measurable fun x => tr M (F x) := fun M => (tr_measurable M).comp hF
  have hGZ : ∀ M : ℕ, Measurable fun x => tr M (F (Z x)) := fun M => (tr_measurable M).comp hFZ
  have i1 : ∀ M : ℕ, Integrable (fun x => tr M (F x)) μ := fun M =>
    Integrable.of_bound (hG M).aestronglyMeasurable (M : ℝ) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact tr_bound M _)
  have i2 : ∀ M : ℕ, Integrable (fun x => tr M (F (Z x))) μ := fun M =>
    Integrable.of_bound (hGZ M).aestronglyMeasurable (M : ℝ) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact tr_bound M _)
  have id : ∀ M : ℕ, Integrable (fun x => tr M (F (Z x)) - tr M (F x)) μ := fun M => (i2 M).sub (i1 M)
  have z : ∀ M : ℕ, ∫ x, (tr M (F (Z x)) - tr M (F x)) ∂μ = 0 := by
    intro M
    have e : ∫ x, tr M (F (Z x)) ∂μ = ∫ x, tr M (F x) ∂μ := by
      have := integral_map (μ := μ) hZ.measurable.aemeasurable (f := fun x => tr M (F x)) (hG M).aestronglyMeasurable
      rw [hZ.map_eq] at this
      exact this.symm
    rw [integral_sub (i2 M) (i1 M), e, sub_self]
  -- the truncated increments are bounded in the mean
  have bd : ∀ M : ℕ, ∫ x, |tr M (F (Z x)) - tr M (F x)| ∂μ ≤ 2 * ∫ x, max (F (Z x) - F x) 0 ∂μ := by
    intro M
    have h1 : ∫ x, |tr M (F (Z x)) - tr M (F x)| ∂μ
        ≤ ∫ x, (2 * max (F (Z x) - F x) 0 - (tr M (F (Z x)) - tr M (F x))) ∂μ := by
      refine integral_mono (id M).abs ((hp.const_mul 2).sub (id M)) fun x => ?_
      have h := tr_diff_le M (F (Z x)) (F x)
      have h0 : 0 ≤ max (F (Z x) - F x) 0 := le_max_right _ _
      show |tr M (F (Z x)) - tr M (F x)| ≤ 2 * max (F (Z x) - F x) 0 - (tr M (F (Z x)) - tr M (F x))
      rw [abs_le]
      constructor <;> linarith
    rw [integral_sub (hp.const_mul 2) (id M), z M, sub_zero, integral_const_mul] at h1
    exact h1
  have lim : ∀ x, Tendsto (fun M : ℕ => tr M (F (Z x)) - tr M (F x)) atTop (𝓝 (F (Z x) - F x)) := by
    intro x
    obtain ⟨K, hK⟩ := exists_nat_ge (max |F (Z x)| |F x|)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop K] with M hM
    have hM' : (K : ℝ) ≤ M := by exact_mod_cast hM
    rw [tr_eq ((le_max_left _ _).trans (hK.trans hM')), tr_eq ((le_max_right _ _).trans (hK.trans hM'))]
  have hint : Integrable (fun x => F (Z x) - F x) μ := by
    refine ⟨(hFZ.sub hF).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs]
    have fatou := lintegral_liminf_le (μ := μ) (u := (atTop : Filter ℕ)) (f := fun (M : ℕ) x => ENNReal.ofReal |tr M (F (Z x)) - tr M (F x)|)
      (fun M => (continuous_abs.measurable.comp ((hGZ M).sub (hG M))).ennreal_ofReal)
    have e1 : ∀ x, liminf (fun M : ℕ => ENNReal.ofReal |tr M (F (Z x)) - tr M (F x)|) atTop = ENNReal.ofReal |F (Z x) - F x| :=
      fun x => ((ENNReal.continuous_ofReal.tendsto _).comp (lim x).abs).liminf_eq
    simp only [e1] at fatou
    refine lt_of_le_of_lt fatou ?_
    refine lt_of_le_of_lt (b := ENNReal.ofReal (2 * ∫ x, max (F (Z x) - F x) 0 ∂μ)) ?_ ENNReal.ofReal_lt_top
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨M, hM⟩ := hb.exists
    refine hM.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (id M).abs (Eventually.of_forall fun x => abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (bd M)
  refine ⟨hint, ?_⟩
  have dc := tendsto_integral_of_dominated_convergence (μ := μ) (F := fun (M : ℕ) x => tr M (F (Z x)) - tr M (F x))
    (f := fun x => F (Z x) - F x) (fun x => |F (Z x) - F x|) (fun M => (id M).aestronglyMeasurable) hint.abs
    (fun M => Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact tr_abs_diff_le M _ _)
    (Eventually.of_forall lim)
  simp only [z] at dc
  exact (tendsto_nhds_unique dc tendsto_const_nhds)

/-- Algebra of Theorem 2: `S1 = r S'`, `S2 = r (r S')'`.  The Ward identities `S1 = -2A`, `r A' = -C - B`, `r A' = -2C` and mirror positivity
`A² ≤ S B` give `S1² ≤ S S2`, that is, `log S` is convex in `log r`. -/
theorem running_size (S A B C S1 S2 A1 : ℝ) (h1 : S1 = -2 * A) (h2 : S2 = -2 * A1) (h3 : A1 = -C - B) (h4 : A1 = -2 * C)
    (h5 : A ^ 2 ≤ S * B) : S1 ^ 2 ≤ S * S2 := by
  have hBC : B = C := by linarith
  subst h1 h2
  have : S * (-2 * A1) = 4 * (S * B) := by rw [h4, hBC]; ring
  rw [this]; nlinarith

/-- A linear function of an axial vector that is invariant under the half turns about the three axes is zero. -/
theorem half_turns (c : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (h1 : ∀ a b d, c ![a, -b, -d] = c ![a, b, d]) (h2 : ∀ a b d, c ![-a, b, -d] = c ![a, b, d])
    (h3 : ∀ a b d, c ![-a, -b, d] = c ![a, b, d]) (a b d : ℝ) : c ![a, b, d] = 0 := by
  have s : c ![a, b, d] + c ![a, -b, -d] + c ![-a, b, -d] + c ![-a, -b, d] = 0 := by
    rw [← map_add, ← map_add, ← map_add, ← map_zero c]
    congr 1
    ext i
    fin_cases i <;> simp
  rw [h1, h2, h3] at s
  linarith

/-- The identity behind the lemma on vector fields.  `a, c` are the two functions in the two-point function `a δ + c n n`, `a', c'` their derivatives,
`J` the integral with derivative `-c / r`, `h₁ = r (a + J)`, `h₂ = -r (a + c - 2 J)`.  Then `(r³ (a - c))' = r² (2 h₁ + h₂)' - 2 r h₂`. -/
theorem vector_identity (r a c a' c' J : ℝ) (hr : r ≠ 0) :
    3 * r ^ 2 * (a - c) + r ^ 3 * (a' - c')
      = r ^ 2 * (2 * ((a + J) + r * (a' - c / r)) + (-(a + c - 2 * J) - r * (a' + c' - 2 * (-(c / r))))) - 2 * r * (-(r * (a + c - 2 * J))) := by
  field_simp
  ring

end Typical

#print axioms Typical.vector_identity
#print axioms Typical.falls_to_zero
#print axioms Typical.drift_zero
#print axioms Typical.running_size
#print axioms Typical.half_turns
