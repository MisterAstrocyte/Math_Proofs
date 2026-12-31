import Mathlib.Analysis.Complex.Polynomial.Basic

/-
  One formula between two and three dimensions, for Lean 4 with Mathlib (checked with version 4.33.0 of both). 27 December 2026.

  The solvable neighbour of the cubic magnet with three couplings has the free energy ln 2 + Σ ln cosh K_i + ½ ∫ ln D, with
     D = Σ over the eight signs ε of  Π (1 + ε_i cos p_i) / 2 · P(ε_1 T_1, ε_2 T_2, ε_3 T_3)²,     P = 1 - (a + b + c) - (ab + bc + ca) - (4√2 - 5) abc.
    `Neighbour.corner_least`  Among the eight corners the one with all signs + is the lowest, if all T_i ≥ 0.
    `Neighbour.D_bound`       So D ≥ P(T)² for every p, as long as P(T) > 0. In this region the logarithm has no singular point.
    `Neighbour.plane`         For T_3 = 0 the function D is Onsager's: (1 + T_1²)(1 + T_2²) - 2 T_1 (1 - T_2²) cos p_1 - 2 T_2 (1 - T_1²) cos p_2.
    `Neighbour.cubic_point`   For T_1 = T_2 = T_3 = T ≥ 0, P(T) = 0 exactly at T = 1 / (1 + 2√2).

  There is no `sorry`. Made with Claude, an AI model by Anthropic.
-/
namespace Neighbour
/-- the number 4√2 - 5 -/
noncomputable def g : ℝ := 4 * Real.sqrt 2 - 5
theorem sq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
theorem g_pos : 0 < g := by
  unfold g; have := sq2; have h := Real.sqrt_nonneg 2; nlinarith
noncomputable def P (a b c : ℝ) : ℝ := 1 - (a + b + c) - (a * b + b * c + c * a) - g * (a * b * c)
/-- a sign -/
def sg (e : Bool) : ℝ := if e then 1 else -1

theorem corner_least (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (e f h : Bool) : P a b c ≤ P (sg e * a) (sg f * b) (sg h * c) := by
  have hg := g_pos.le
  have h1 := mul_nonneg ha hb; have h2 := mul_nonneg hb hc; have h3 := mul_nonneg hc ha
  have h4 := mul_nonneg hg (mul_nonneg h1 hc)
  unfold P
  cases e <;> cases f <;> cases h <;> simp only [sg, if_true, if_false, Bool.false_eq_true] <;> nlinarith

noncomputable def D (a b c x y z : ℝ) : ℝ :=
  ∑ e : Bool, ∑ f : Bool, ∑ h : Bool, (1 + sg e * x) / 2 * ((1 + sg f * y) / 2) * ((1 + sg h * z) / 2) * P (sg e * a) (sg f * b) (sg h * c) ^ 2

theorem D_bound (a b c x y z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (hP : 0 < P a b c) :
    P a b c ^ 2 ≤ D a b c x y z := by
  have w : ∀ (e : Bool) (u : ℝ), |u| ≤ 1 → 0 ≤ (1 + sg e * u) / 2 := by
    intro e u hu; have := abs_le.mp hu; cases e <;> simp only [sg, if_true, if_false, Bool.false_eq_true] <;> linarith
  have t : ∀ e f h : Bool, (1 + sg e * x) / 2 * ((1 + sg f * y) / 2) * ((1 + sg h * z) / 2) * P a b c ^ 2
      ≤ (1 + sg e * x) / 2 * ((1 + sg f * y) / 2) * ((1 + sg h * z) / 2) * P (sg e * a) (sg f * b) (sg h * c) ^ 2 := by
    intro e f h
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (w e x hx) (w f y hy)) (w h z hz))
    exact pow_le_pow_left₀ hP.le (corner_least a b c ha hb hc e f h) 2
  have s : P a b c ^ 2 = ∑ e : Bool, ∑ f : Bool, ∑ h : Bool, (1 + sg e * x) / 2 * ((1 + sg f * y) / 2) * ((1 + sg h * z) / 2) * P a b c ^ 2 := by
    simp only [Fintype.sum_bool, sg, if_true, if_false, Bool.false_eq_true]; ring
  rw [s]; unfold D
  exact Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun h _ => t e f h

theorem plane (a b x y z : ℝ) : D a b 0 x y z = (1 + a ^ 2) * (1 + b ^ 2) - 2 * a * (1 - b ^ 2) * x - 2 * b * (1 - a ^ 2) * y := by
  unfold D P; simp only [Fintype.sum_bool, sg, if_true, if_false, Bool.false_eq_true]; ring

theorem cubic_point (T : ℝ) (hT : 0 ≤ T) : P T T T = 0 ↔ T = 1 / (1 + 2 * Real.sqrt 2) := by
  have h2 := sq2; have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have f : P T T T = (1 - (1 + 2 * Real.sqrt 2) * T) * (1 + (Real.sqrt 2 - 1) * T) ^ 2 := by
    unfold P g
    linear_combination (2*T^3*Real.sqrt 2 - 3*T^3 + 3*T^2) * h2
  have h1 : 1 < Real.sqrt 2 := by nlinarith
  have hq : 0 < 1 + (Real.sqrt 2 - 1) * T := by nlinarith
  have hp : (1 + 2 * Real.sqrt 2) ≠ 0 := by positivity
  rw [f, mul_eq_zero, or_iff_left (pow_ne_zero 2 hq.ne'), eq_div_iff hp]
  constructor <;> intro h <;> linarith
end Neighbour
#print axioms Neighbour.D_bound
#print axioms Neighbour.plane
#print axioms Neighbour.cubic_point
