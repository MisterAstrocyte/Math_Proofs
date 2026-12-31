import Walls
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-
  Limits for the universal amplitude ratios of the Ising magnet, for Lean 4 with Mathlib (checked with version 4.33.0 of both). 27 December 2026.
  This file needs Covering.lean and Walls.lean.

  THE THEOREMS   (networks with atoms V and bonds E, a spin 1 or -1 on every atom, strengths ≥ 0 on the bonds)
  1. Films.  lnC N K n and lnA N K n are the logarithms of the partition functions of a ring of n copies of the network N, without and with a wall.
    `Magnet.share_window`     The number  (lnC (2n) - lnC n - lnA n) / (lnC (2n) - lnA (2n))  lies between 0 and 1. It is 0 for free bosons and 1 for free
                              fermions (`share_bosons`, `share_fermions`).
    `Magnet.film_lower`, `Magnet.film_upper`, `Magnet.film_tension`   limits for the price lnC - lnA of a wall at every temperature.
    `Magnet.critical_film`    If the excess per area of the ring of m layers is a / m ^ s and the one with a wall is -b / m ^ s, for m and for 2 m layers, then
                              b / a lies between 1 - 2 ^ (-s) and 1 / (1 - 2 ^ (-s)).
  2. The specific heat.
    `Magnet.hot_cold`         The last step of the theorem on the hot and the cold side: if all zeros lie on the cold side, the amplitude is at least as large there.
  3. The cold side.
    `Magnet.cold_side`, `Magnet.cold_curvature`   the inequalities between the amplitudes of specific heat, magnetization, critical isotherm and susceptibility.
  4. Four spins.
    `Magnet.lebowitz`         the inequality of J. L. Lebowitz (1974), with the proof of R. S. Ellis and J. L. Monroe (1975).
    `Magnet.ginibre_four`     a case of the inequality of J. Ginibre (1970).
    `Magnet.four_spins`       Both together: what the correlation of four spins lacks compared with free particles lies between 0 and twice the smallest of the three
                              products of pair correlations.

  WHAT A READER HAS TO CHECK: the definitions `lnC`, `lnA`, `num`, `mean`, `corr2`, `corr4`, those of the two other files, and the statements of these theorems.

  NOT PROVED HERE, only on paper: that flat networks reach the upper end of the window for films; how the zeros of the partition function determine the
  amplitudes of the specific heat (`hot_cold` starts from the resulting formula); that the limits in `critical_film` exist.
  There is no `sorry`. The last lines print the axioms: only propext, Classical.choice and Quot.sound. Made with Claude, an AI model by Anthropic.
-/

namespace Magnet
open Finset Filter Topology

/-! ### 1. The price of a wall in a film -/
/-- the logarithm of the partition function of the ring of `n` copies of `N` -/
noncomputable def lnC (N : Net) (K : ℝ) (n : ℕ) : ℝ := Real.log (Zc (ring N n) K)
/-- the same for the ring with a wall -/
noncomputable def lnA (N : Net) (K : ℝ) (n : ℕ) : ℝ := Real.log (Za N n K)

theorem film_first (N : Net) (K : ℝ) (hK : 0 ≤ K) (n : ℕ) : lnA N K (2 * n) ≤ lnC N K n + lnA N K n := by
  unfold lnA lnC
  rw [← Real.log_mul (Zc_pos _ _).ne' (Za_pos _ _ _).ne']
  exact Real.log_le_log (Za_pos _ _ _) (ring_wall N n K hK)

theorem film_second (N : Net) (K : ℝ) (hK : 0 ≤ K) (n : ℕ) : lnC N K n + lnA N K n ≤ lnC N K (2 * n) := by
  unfold lnA lnC
  rw [← Real.log_mul (Zc_pos _ _).ne' (Za_pos _ _ _).ne']
  exact Real.log_le_log (mul_pos (Zc_pos _ _) (Za_pos _ _ _)) (ring_two_walls N n K hK)

/-- **The window for a ring and its double.** The logarithm of `Z · Z_wall` lies between those of the doubled ring with and without a wall. This is its place, 0 at the upper and 1 at the lower one. -/
theorem share_window (N : Net) (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    0 ≤ (lnC N K (2 * n) - lnC N K n - lnA N K n) / (lnC N K (2 * n) - lnA N K (2 * n)) ∧ (lnC N K (2 * n) - lnC N K n - lnA N K n) / (lnC N K (2 * n) - lnA N K (2 * n)) ≤ 1 := by
  have h1 := film_first N K hK n
  have h2 := film_second N K hK n
  exact ⟨div_nonneg (by linarith) (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩

/-- The price of a wall is `lnC - lnA`. `c` is any number; the application is `c` = atoms per layer times the free energy per atom, so that `lnC n - c n` is the excess of the ring.
    **Lower limit** (reached by free bosons): the price is at least twice the excess minus the excess of the doubled ring. -/
theorem film_lower (N : Net) (K : ℝ) (hK : 0 ≤ K) (c : ℝ) (n : ℕ) :
    2 * (lnC N K n - c * n) - (lnC N K (2 * n) - c * (2 * n : ℕ)) ≤ lnC N K n - lnA N K n := by
  have := film_second N K hK n
  push_cast
  linarith

/-- **Upper limit** (reached by flat networks): the price in a ring of `n` layers, compared with the price in the ring of `2 ^ k n` layers. -/
theorem film_upper (N : Net) (K : ℝ) (hK : 0 ≤ K) (c : ℝ) (n k : ℕ) :
    lnC N K n - lnA N K n ≤ (lnC N K (2 ^ k * n) - lnA N K (2 ^ k * n)) - (lnC N K (2 ^ k * n) - c * (2 ^ k * n : ℕ))
      + (lnC N K n - c * n) + ∑ j ∈ range k, (lnC N K (2 ^ j * n) - c * (2 ^ j * n : ℕ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h := film_first N K hK (2 ^ k * n)
    have e : 2 * (2 ^ k * n) = 2 ^ (k + 1) * n := by ring
    rw [e] at h
    push_cast at ih ⊢
    have e2 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [e2]
    linarith

/-- The upper limit for a ring that grows without end: if the price tends to `σ` and the excess `F j` of the ring of `2 ^ j n` layers is summable, the price is at most `σ + F 0 + ∑ F j`. -/
theorem film_tension (N : Net) (K : ℝ) (hK : 0 ≤ K) (c : ℝ) (n : ℕ) (σ : ℝ)
    (hσ : Tendsto (fun k => lnC N K (2 ^ k * n) - lnA N K (2 ^ k * n)) atTop (𝓝 σ))
    (hF : Summable fun j : ℕ => lnC N K (2 ^ j * n) - c * (2 ^ j * n : ℕ)) :
    lnC N K n - lnA N K n ≤ σ + (lnC N K n - c * n) + ∑' j : ℕ, (lnC N K (2 ^ j * n) - c * (2 ^ j * n : ℕ)) := by
  have h1 := hF.tendsto_atTop_zero
  have h2 := hF.hasSum.tendsto_sum_nat
  have h3 := ((hσ.sub h1).add_const (lnC N K n - c * n)).add h2
  rw [sub_zero] at h3
  exact ge_of_tendsto' h3 fun k => film_upper N K hK c n k

/-- **The window for the two amplitudes of a critical film.** Networks `N i` with areas `A i` grow; `a / m ^ s` is the excess per area of the ring of `m` layers and `-b / m ^ s` that of the ring
    with a wall, for `m` and for `2 m` layers. Then `b / a` lies between `1 - 2 ^ (-s)` and `1 / (1 - 2 ^ (-s))`. In `d` dimensions `s = d - 1`. -/
theorem critical_film {ι : Type} {l : Filter ι} [l.NeBot] (N : ι → Net) (A c : ι → ℝ) (hA : ∀ i, 0 < A i) (K : ℝ) (hK : 0 ≤ K) (m : ℕ) (hm : 0 < m) (s a b : ℝ)
    (h1 : Tendsto (fun i => (lnC (N i) K m - c i * m) / A i) l (𝓝 (a / (m : ℝ) ^ s)))
    (h2 : Tendsto (fun i => (lnC (N i) K (2 * m) - c i * (2 * m)) / A i) l (𝓝 (a / (2 * m : ℝ) ^ s)))
    (h3 : Tendsto (fun i => (lnA (N i) K m - c i * m) / A i) l (𝓝 (-b / (m : ℝ) ^ s)))
    (h4 : Tendsto (fun i => (lnA (N i) K (2 * m) - c i * (2 * m)) / A i) l (𝓝 (-b / (2 * m : ℝ) ^ s))) :
    a * (1 - 2 ^ (-s)) ≤ b ∧ b * (1 - 2 ^ (-s)) ≤ a := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hp : (0 : ℝ) < (m : ℝ) ^ s := Real.rpow_pos_of_pos hm' s
  have e : ∀ x : ℝ, x / (2 * m : ℝ) ^ s = x * 2 ^ (-s) / (m : ℝ) ^ s := by
    intro x
    rw [Real.mul_rpow (by norm_num) hm'.le, Real.rpow_neg (by norm_num)]
    field_simp
  rw [e] at h2 h4
  constructor
  · have h := le_of_tendsto_of_tendsto' (h1.add h3) h2 fun i => by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by have := film_second (N i) K hK m; linarith) (hA i).le
    rw [← add_div, div_le_div_iff_of_pos_right hp] at h
    linarith
  · have h := le_of_tendsto_of_tendsto' h4 (h1.add h3) fun i => by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by have := film_first (N i) K hK m; linarith) (hA i).le
    rw [← add_div, div_le_div_iff_of_pos_right hp] at h
    linarith

/-- Both ends are reached by free particles: `u i` is the factor of the particle state `i` for one turn around the ring. Bosons: `Z = ∏ 1 / (1 - u)`, with a wall `∏ 1 / (1 + u)`. -/
theorem bosons_lower {ι : Type} [Fintype ι] (u : ι → ℝ) : (∏ i, (1 - u i)⁻¹) * ∏ i, (1 + u i)⁻¹ = ∏ i, (1 - u i ^ 2)⁻¹ := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [← mul_inv]; congr 1; ring
/-- Fermions: `Z = ∏ (1 + u)`, with a wall `∏ (1 - u)`; the doubled ring with a wall is `∏ (1 - u ^ 2)`. -/
theorem fermions_upper {ι : Type} [Fintype ι] (u : ι → ℝ) : (∏ i, (1 + u i)) * ∏ i, (1 - u i) = ∏ i, (1 - u i ^ 2) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by ring

/-- the place in the window for free bosons, all `0 ≤ u i < 1` -/
theorem share_bosons {ι : Type} [Fintype ι] (u : ι → ℝ) (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i < 1) :
    Real.log (∏ i, (1 - u i ^ 2)⁻¹) - Real.log (∏ i, (1 - u i)⁻¹) - Real.log (∏ i, (1 + u i)⁻¹) = 0 := by
  have p1 : ∏ i, (1 - u i)⁻¹ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (by linarith [h1 i])
  have p2 : ∏ i, (1 + u i)⁻¹ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (by linarith [h0 i])
  rw [← bosons_lower, Real.log_mul p1 p2]; ring
/-- the place in the window for free fermions -/
theorem share_fermions {ι : Type} [Fintype ι] (u : ι → ℝ) (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i < 1) :
    Real.log (∏ i, (1 + u i ^ 2)) - Real.log (∏ i, (1 + u i)) - Real.log (∏ i, (1 - u i)) = Real.log (∏ i, (1 + u i ^ 2)) - Real.log (∏ i, (1 - u i ^ 2)) := by
  have p1 : ∏ i, (1 - u i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by linarith [h1 i]
  have p2 : ∏ i, (1 + u i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by linarith [h0 i]
  rw [← fermions_upper, Real.log_mul p2 p1]; ring

/-! ### 2. The hot and the cold side of the specific heat -/
/-- **Hot and cold.** Near the critical point the singular part of the free energy is `cm |k| ^ (2 - α)` on the cold side and `cp |k| ^ (2 - α)` on the hot side.
    In the plane of complex couplings `g φ |k| ^ (2 - α)` is its real part in the direction `φ`, measured from the cold side. Every zero of the partition function in a direction `φ'` adds
    `sin ((2 - α) (φ - φ')) / (2 - α)` to `g φ` for `φ > φ'`. `μ` is the distribution of the directions of the zeros. If all zeros lie on the cold side, `μ` lives on `[0, π / 2]`,
    and the hypothesis `h` is the equality of both descriptions in the direction `π / 2`. Then the amplitude on the cold side is at least the one on the hot side. -/
theorem hot_cold (α cp cm : ℝ) (h0 : 0 ≤ α) (h1 : α < 1) (μ : MeasureTheory.Measure ℝ) (hμ : ∀ᵐ φ ∂μ, 0 ≤ φ ∧ φ ≤ Real.pi / 2)
    (h : cp * Real.cos ((2 - α) * (Real.pi / 2)) = cm * Real.cos ((2 - α) * (Real.pi / 2)) + (∫ φ, Real.sin ((2 - α) * (Real.pi / 2 - φ)) ∂μ) / (2 - α)) :
    cp ≤ cm ∧ (cp = cm ↔ ∫ φ, Real.sin ((2 - α) * (Real.pi / 2 - φ)) ∂μ = 0) := by
  have hp := Real.pi_pos
  have hc : Real.cos ((2 - α) * (Real.pi / 2)) = - Real.cos (Real.pi * α / 2) := by
    rw [show (2 - α) * (Real.pi / 2) = Real.pi - Real.pi * α / 2 by ring, Real.cos_pi_sub]
  have hpos : 0 < Real.cos (Real.pi * α / 2) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have hI : 0 ≤ ∫ φ, Real.sin ((2 - α) * (Real.pi / 2 - φ)) ∂μ := by
    refine MeasureTheory.integral_nonneg_of_ae ?_
    filter_upwards [hμ] with φ hφ
    refine Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by linarith) (by linarith [hφ.2])) ?_
    nlinarith [hφ.1, hφ.2]
  have h2 : (0 : ℝ) < 2 - α := by linarith
  set I := ∫ φ, Real.sin ((2 - α) * (Real.pi / 2 - φ)) ∂μ with hIdef
  rw [hc] at h
  have key : (cm - cp) * Real.cos (Real.pi * α / 2) = I / (2 - α) := by linarith
  refine ⟨?_, ⟨fun e => ?_, fun e => ?_⟩⟩
  · by_contra hlt
    push Not at hlt
    have : (cm - cp) * Real.cos (Real.pi * α / 2) < 0 := mul_neg_of_neg_of_pos (by linarith) hpos
    have : 0 ≤ I / (2 - α) := div_nonneg hI h2.le
    linarith
  · rw [e, sub_self, zero_mul] at key
    have := (div_eq_zero_iff.1 key.symm).resolve_right h2.ne'
    exact this
  · rw [e, zero_div] at key
    have := (mul_eq_zero.1 key).resolve_right hpos.ne'
    linarith

/-! ### 3. Specific heat, magnetization and critical isotherm on the cold side -/
/-- **The tangent plane of a convex function.** `c τ ^ (2 - α)` is the singular free energy at the distance `τ` below the critical temperature, `B τ ^ β` the magnetization there, and
    `D M ^ δ` the field that makes the magnetization `M` at the critical temperature. The free energy is convex, so at the critical temperature it lies above its tangent plane on the cold side;
    `H` is this statement for `τ = 1` and the field `D B ^ δ` (by scaling it says the same for every `τ`). -/
theorem cold_side (α δ B D c : ℝ) (hδ : 0 < δ) (hB : 0 < B) (hD : 0 < D)
    (H : c - (2 - α) * c + (D * B ^ δ) * B ≤ δ / (δ + 1) * D ^ (-(1 / δ)) * (D * B ^ δ) ^ (1 + 1 / δ)) :
    D * B ^ (δ + 1) / (δ + 1) ≤ (1 - α) * c := by
  have hBd : (0 : ℝ) < B ^ δ := Real.rpow_pos_of_pos hB δ
  have e1 : (D * B ^ δ) ^ (1 + 1 / δ) = D ^ (1 + 1 / δ) * B ^ (δ + 1) := by
    rw [Real.mul_rpow hD.le hBd.le, ← Real.rpow_mul hB.le]
    congr 2
    field_simp
  have e2 : D ^ (-(1 / δ)) * D ^ (1 + 1 / δ) = D := by
    rw [← Real.rpow_add hD]
    have : -(1 / δ) + (1 + 1 / δ) = 1 := by ring
    rw [this, Real.rpow_one]
  have e3 : (D * B ^ δ) * B = D * B ^ (δ + 1) := by rw [Real.rpow_add hB, Real.rpow_one]; ring
  rw [e1, e3] at H
  have e4 : δ / (δ + 1) * D ^ (-(1 / δ)) * (D ^ (1 + 1 / δ) * B ^ (δ + 1)) = δ / (δ + 1) * (D * B ^ (δ + 1)) := by
    calc _ = δ / (δ + 1) * (D ^ (-(1 / δ)) * D ^ (1 + 1 / δ)) * B ^ (δ + 1) := by ring
      _ = _ := by rw [e2]; ring
  rw [e4] at H
  have h5 : δ / (δ + 1) * (D * B ^ (δ + 1)) = D * B ^ (δ + 1) - D * B ^ (δ + 1) / (δ + 1) := by field_simp; ring
  rw [h5] at H
  linarith

/-- The same for the curvature of the free energy (Rushbrooke): `A`, `Γ` and `b = β B` are the amplitudes of its second derivatives. -/
theorem cold_curvature (A Γ b : ℝ) (hΓ : 0 < Γ) (H : ∀ x y : ℝ, 0 ≤ A * x ^ 2 - 2 * b * (x * y) + Γ * y ^ 2) : b ^ 2 ≤ A * Γ := by
  have h := H Γ b
  have : 0 ≤ Γ * (A * Γ - b ^ 2) := by nlinarith
  by_contra hlt
  push Not at hlt
  nlinarith [mul_neg_of_pos_of_neg hΓ (by linarith : A * Γ - b ^ 2 < 0)]

/-! ### 4. Four spins -/
/-- the sum over all states with the function `w` in front -/
noncomputable def num (N : Net) (K : N.E → ℝ) (w : (N.V → ℤˣ) → ℝ) : ℝ := ∑ σ : N.V → ℤˣ, w σ * ∏ e, Real.exp (K e * (sp (σ (N.a e)) * sp (σ (N.b e))))
/-- the mean value of `w` -/
noncomputable def mean (N : Net) (K : N.E → ℝ) (w : (N.V → ℤˣ) → ℝ) : ℝ := num N K w / Z N K

/-- **Griffiths' first inequality** -/
theorem griffiths_one {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (a b : E → V) (w : (V → ℤˣ) → ℝ) (hw : ∀ σ ρ, w (σ * ρ) = w σ * w ρ)
    (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) : 0 ≤ ∑ σ : V → ℤˣ, w σ * ∏ e, Real.exp (J e * (sp (σ (a e)) * sp (σ (b e)))) := by
  have h1 : ∀ σ : V → ℤˣ, w σ * ∏ e, Real.exp (J e * (sp (σ (a e)) * sp (σ (b e)))) =
      ∑ t ∈ (Finset.univ : Finset E).powerset, ((∏ e ∈ t, Real.cosh (J e)) * ∏ e ∈ univ \ t, Real.sinh (J e)) * (w σ * ∏ e ∈ univ \ t, (sp (σ (a e)) * sp (σ (b e)))) := by
    intro σ
    have : ∀ e ∈ (Finset.univ : Finset E), Real.exp (J e * (sp (σ (a e)) * sp (σ (b e)))) = Real.cosh (J e) + Real.sinh (J e) * (sp (σ (a e)) * sp (σ (b e))) := by
      intro e _
      rw [exp_sign]
      · ring
      · rw [← sp_mul]; exact sp_cases _
    rw [Finset.prod_congr rfl this, Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_comm]
  refine Finset.sum_nonneg fun t _ => ?_
  rw [← Finset.mul_sum]
  refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun e _ => (Real.cosh_pos _).le) (Finset.prod_nonneg fun e _ => sinh_nonneg (hJ e))) (char_nonneg _ fun σ ρ => ?_)
  rw [hw, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun e _ => by simp only [Pi.mul_apply, sp_mul]; ring

theorem num_mul (N : Net) (K : N.E → ℝ) (f g : (N.V → ℤˣ) → ℝ) : num N K f * num N K g =
    ∑ α : N.V → ℤˣ, ∑ σ : N.V → ℤˣ, f σ * g (α * σ) * ∏ e, Real.exp (K e * (1 + sp (α (N.a e)) * sp (α (N.b e))) * (sp (σ (N.a e)) * sp (σ (N.b e)))) := by
  unfold num
  rw [Finset.sum_mul_sum, Finset.sum_comm (s := (Finset.univ : Finset (N.V → ℤˣ))) (t := (Finset.univ : Finset (N.V → ℤˣ)))
    (f := fun α σ => f σ * g (α * σ) * ∏ e, Real.exp (K e * (1 + sp (α (N.a e)) * sp (α (N.b e))) * (sp (σ (N.a e)) * sp (σ (N.b e)))))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulRight σ)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← Real.exp_add]
  congr 1
  simp only [Equiv.coe_mulRight, Pi.mul_apply, sp_mul]
  ring

/-- **Griffiths' second inequality** for products of spins `u` and `w` -/
theorem griffiths_two (N : Net) (K : N.E → ℝ) (hK : ∀ e, 0 ≤ K e) (u w : (N.V → ℤˣ) → ℝ) (hu : ∀ σ ρ, u (σ * ρ) = u σ * u ρ) (hw : ∀ σ ρ, w (σ * ρ) = w σ * w ρ)
    (hw1 : ∀ σ, w σ ≤ 1) : mean N K u * mean N K w ≤ mean N K fun σ => u σ * w σ := by
  have hZ : 0 < Z N K := Z_pos N K
  have hone : num N K (fun _ => 1) = Z N K := by unfold num Z; simp
  have key : num N K u * num N K w ≤ num N K (fun σ => u σ * w σ) * num N K fun _ => 1 := by
    rw [num_mul, num_mul]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [← sub_nonneg, ← Finset.sum_sub_distrib]
    have : ∀ σ ∈ (Finset.univ : Finset (N.V → ℤˣ)), u σ * w σ * 1 * ∏ e, Real.exp (K e * (1 + sp (α (N.a e)) * sp (α (N.b e))) * (sp (σ (N.a e)) * sp (σ (N.b e)))) -
        u σ * w (α * σ) * ∏ e, Real.exp (K e * (1 + sp (α (N.a e)) * sp (α (N.b e))) * (sp (σ (N.a e)) * sp (σ (N.b e)))) =
        (1 - w α) * (u σ * w σ * ∏ e, Real.exp (K e * (1 + sp (α (N.a e)) * sp (α (N.b e))) * (sp (σ (N.a e)) * sp (σ (N.b e))))) := by
      intro σ _
      rw [hw]; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    refine mul_nonneg (by linarith [hw1 α]) (griffiths_one N.a N.b (fun σ => u σ * w σ) (fun σ ρ => by rw [hu, hw]; ring) _ fun e => mul_nonneg (hK e) ?_)
    rw [← sp_mul]
    rcases sp_cases (α (N.a e) * α (N.b e)) with h | h <;> (rw [h]; norm_num)
  rw [hone] at key
  unfold mean
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hZ hZ) hZ]
  calc num N K u * num N K w * Z N K ≤ num N K (fun σ => u σ * w σ) * Z N K * Z N K := mul_le_mul_of_nonneg_right key hZ.le
    _ = _ := by ring

/-- the correlation of two atoms -/
noncomputable def corr2 (N : Net) (K : N.E → ℝ) (x y : N.V) : ℝ := mean N K fun σ => sp (σ x) * sp (σ y)
/-- the correlation of four atoms -/
noncomputable def corr4 (N : Net) (K : N.E → ℝ) (x y z t : N.V) : ℝ := mean N K fun σ => sp (σ x) * sp (σ y) * (sp (σ z) * sp (σ t))

/-! ### Lebowitz' inequality: four copies of the magnet, turned -/
/-- the spins of one atom in two copies, and in four copies -/
abbrev Two := ℤˣ × ℤˣ
abbrev Four := Two × Two
/-- sum and difference of the two copies -/
def tt (p : Two) : ℝ := sp p.1 + sp p.2
def qq (p : Two) : ℝ := sp p.1 - sp p.2
/-- the four copies, turned -/
noncomputable def turn (j : Fin 4) (ω : Four) : ℝ :=
  match j with
  | 0 => (tt ω.1 + tt ω.2) / 2
  | 1 => (tt ω.1 - tt ω.2) / 2
  | 2 => (qq ω.1 + qq ω.2) / 2
  | 3 => (qq ω.2 - qq ω.1) / 2
def inner2 (p q : Two) : ℝ := sp p.1 * sp q.1 + sp p.2 * sp q.2
def inner4 (ω ρ : Four) : ℝ := inner2 ω.1 ρ.1 + inner2 ω.2 ρ.2

theorem turn_inner (ω ρ : Four) : inner4 ω ρ = ∑ j, turn j ω * turn j ρ := by
  simp only [Fin.sum_univ_four, turn, inner4, inner2, tt, qq]; ring

theorem sum_sign (f : ℤˣ → ℝ) : ∑ x, f x = f 1 + f (-1) := by
  rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from by decide, Finset.sum_pair (by decide)]

/-- all moments of the turned spins of one atom are at least zero -/
theorem moments (n : Fin 4 → ℕ) : 0 ≤ ∑ ω : Four, ∏ j, turn j ω ^ n j := by
  simp only [Fintype.sum_prod_type, sum_sign, Fin.prod_univ_four, turn, tt, qq, sp_one, sp_neg_one]
  norm_num
  rcases Nat.even_or_odd (n 0) with h0 | h0 <;> rcases Nat.even_or_odd (n 1) with h1 | h1 <;> rcases Nat.even_or_odd (n 2) with h2 | h2 <;>
    rcases Nat.even_or_odd (n 3) with h3 | h3 <;> simp only [h0.neg_pow, h1.neg_pow, h2.neg_pow, h3.neg_pow, one_pow] <;> ring_nf <;> positivity

section cone
variable {V : Type} [Fintype V] [DecidableEq V]

/-- `f` stays positive in the mean when it is multiplied by any product of turned spins -/
def Good (f : (V → Four) → ℝ) : Prop := ∀ n : V → Fin 4 → ℕ, 0 ≤ ∑ τ : V → Four, (∏ v, ∏ j, turn j (τ v) ^ n v j) * f τ

theorem good_one : Good (V := V) fun _ => 1 := by
  intro n
  simp only [mul_one]
  have := (Finset.prod_univ_sum (fun _ : V => (Finset.univ : Finset Four)) fun v ω => ∏ j, turn j ω ^ n v j)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  exact Finset.prod_nonneg fun v _ => moments _

theorem good_turn {f : (V → Four) → ℝ} (hf : Good f) (j : Fin 4) (p : V) : Good fun τ => f τ * turn j (τ p) := by
  intro n
  have h := hf fun v i => n v i + if v = p ∧ i = j then 1 else 0
  refine h.trans_eq (Finset.sum_congr rfl fun τ _ => ?_)
  have e : ∏ v, ∏ i, turn i (τ v) ^ (if v = p ∧ i = j then 1 else 0) = turn j (τ p) := by
    rw [Finset.prod_eq_single p, Finset.prod_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · simp
    · intro v _ hv; simp [hv]
    · simp
  simp only [pow_add, Finset.prod_mul_distrib, e]
  ring

theorem good_add {f g : (V → Four) → ℝ} (hf : Good f) (hg : Good g) : Good fun τ => f τ + g τ := by
  intro n
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_nonneg (hf n) (hg n)

theorem good_inner {f : (V → Four) → ℝ} (hf : Good f) (p q : V) : Good fun τ => f τ * inner4 (τ p) (τ q) := by
  have h := good_add (good_add (good_add (good_turn (good_turn hf 0 p) 0 q) (good_turn (good_turn hf 1 p) 1 q)) (good_turn (good_turn hf 2 p) 2 q))
    (good_turn (good_turn hf 3 p) 3 q)
  intro n
  refine (h n).trans_eq (Finset.sum_congr rfl fun τ _ => ?_)
  beta_reduce
  rw [turn_inner, Fin.sum_univ_four]
  ring

theorem good_pow {f : (V → Four) → ℝ} (hf : Good f) (p q : V) (m : ℕ) : Good fun τ => f τ * inner4 (τ p) (τ q) ^ m := by
  induction m with
  | zero => simpa using hf
  | succ m ih =>
    intro n
    refine (good_inner ih p q n).trans_eq (Finset.sum_congr rfl fun τ _ => ?_)
    ring

theorem good_exp {f : (V → Four) → ℝ} (hf : Good f) (p q : V) {K : ℝ} (hK : 0 ≤ K) : Good fun τ => f τ * Real.exp (K * inner4 (τ p) (τ q)) := by
  intro n
  have h : ∀ τ ∈ (Finset.univ : Finset (V → Four)), HasSum (fun m : ℕ => (∏ v, ∏ j, turn j (τ v) ^ n v j) * (f τ * ((K * inner4 (τ p) (τ q)) ^ m / (m.factorial : ℝ))))
      ((∏ v, ∏ j, turn j (τ v) ^ n v j) * (f τ * Real.exp (K * inner4 (τ p) (τ q)))) := by
    intro τ _
    rw [Real.exp_eq_exp_ℝ]
    exact ((NormedSpace.expSeries_div_hasSum_exp (K * inner4 (τ p) (τ q))).mul_left _).mul_left _
  refine (hasSum_sum h).nonneg fun m => ?_
  have : ∑ τ : V → Four, (∏ v, ∏ j, turn j (τ v) ^ n v j) * (f τ * ((K * inner4 (τ p) (τ q)) ^ m / (m.factorial : ℝ))) =
      K ^ m / (m.factorial : ℝ) * ∑ τ : V → Four, (∏ v, ∏ j, turn j (τ v) ^ n v j) * (f τ * inner4 (τ p) (τ q) ^ m) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by rw [mul_pow]; ring
  rw [this]
  exact mul_nonneg (by positivity) (good_pow hf p q m n)

theorem good_bonds {E : Type} [Fintype E] [DecidableEq E] (a b : E → V) (K : E → ℝ) (hK : ∀ e, 0 ≤ K e) :
    Good fun τ : V → Four => ∏ e, Real.exp (K e * inner4 (τ (a e)) (τ (b e))) := by
  suffices h : ∀ s : Finset E, Good fun τ : V → Four => ∏ e ∈ s, Real.exp (K e * inner4 (τ (a e)) (τ (b e))) from h univ
  intro s
  induction s using Finset.induction with
  | empty => simpa using good_one
  | insert e s he ih =>
    intro n
    refine (good_exp ih (a e) (b e) (hK e) n).trans_eq (Finset.sum_congr rfl fun τ _ => ?_)
    beta_reduce
    rw [Finset.prod_insert he]
    ring

end cone

section copies
variable (N : Net) (K : N.E → ℝ)

/-- the sum over all states of two copies, and of four copies, with a function in front -/
noncomputable def two (F : (N.V → Two) → ℝ) : ℝ := ∑ τ, F τ * ∏ e, Real.exp (K e * inner2 (τ (N.a e)) (τ (N.b e)))
noncomputable def quad (F : (N.V → Four) → ℝ) : ℝ := ∑ τ, F τ * ∏ e, Real.exp (K e * inner4 (τ (N.a e)) (τ (N.b e)))

theorem two_prod (f g : (N.V → ℤˣ) → ℝ) : two N K (fun τ => f (fun v => (τ v).1) * g fun v => (τ v).2) = num N K f * num N K g := by
  unfold two num
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← (Equiv.arrowProdEquivProdArrow N.V (fun _ => ℤˣ) fun _ => ℤˣ).sum_comp]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← Real.exp_add]
  congr 1
  simp only [inner2, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk]
  ring

theorem four_prod (f g : (N.V → Two) → ℝ) : quad N K (fun τ => f (fun v => (τ v).1) * g fun v => (τ v).2) = two N K f * two N K g := by
  unfold quad two
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← (Equiv.arrowProdEquivProdArrow N.V (fun _ => Two) fun _ => Two).sum_comp]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← Real.exp_add]
  congr 1
  simp only [inner4, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk]
  ring

theorem num_odd (u : N.V) : num N K (fun σ => sp (σ u)) = 0 := by
  have h : num N K (fun σ => sp (σ u)) = -num N K fun σ => sp (σ u) := by
    unfold num
    rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp (Equiv.mulLeft (fun _ => -1 : N.V → ℤˣ))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Equiv.coe_mulLeft, Pi.mul_apply, sp_mul, sp_neg_one]
    have : ∀ x y : ℝ, -1 * x * (-1 * y) = x * y := fun x y => by ring
    simp only [this]
    ring
  linarith

theorem num_one : num N K (fun _ => 1) = Z N K := by unfold num Z; simp

/-- the sum over all states with two spins in front, and with four -/
noncomputable def s2 (u v : N.V) : ℝ := num N K fun σ => sp (σ u) * sp (σ v)
noncomputable def s4 (x y z t : N.V) : ℝ := num N K fun σ => sp (σ x) * sp (σ y) * (sp (σ z) * sp (σ t))

theorem two_one : two N K (fun _ => 1) = Z N K * Z N K := by
  rw [← num_one, ← two_prod]; simp

theorem two_t (u : N.V) : two N K (fun τ => tt (τ u)) = 0 := by
  let pr : ((N.V → ℤˣ) → ℝ) → ((N.V → ℤˣ) → ℝ) → ℝ := fun f g => two N K fun τ => f (fun v => (τ v).1) * g fun v => (τ v).2
  have hp : ∀ f g, pr f g = num N K f * num N K g := fun f g => two_prod N K f g
  have h : two N K (fun τ => tt (τ u)) = pr (fun σ => sp (σ u)) (fun _ => 1) + pr (fun _ => 1) (fun σ => sp (σ u)) := by
    simp only [pr, two, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun τ _ => by simp only [tt]; ring
  rw [h]; simp only [hp, num_odd]; ring

theorem two_q (u : N.V) : two N K (fun τ => qq (τ u)) = 0 := by
  let pr : ((N.V → ℤˣ) → ℝ) → ((N.V → ℤˣ) → ℝ) → ℝ := fun f g => two N K fun τ => f (fun v => (τ v).1) * g fun v => (τ v).2
  have hp : ∀ f g, pr f g = num N K f * num N K g := fun f g => two_prod N K f g
  have h : two N K (fun τ => qq (τ u)) = pr (fun σ => sp (σ u)) (fun _ => 1) - pr (fun _ => 1) (fun σ => sp (σ u)) := by
    simp only [pr, two, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun τ _ => by simp only [qq]; ring
  rw [h]; simp only [hp, num_odd]; ring

/-- the four products of two spins in two copies -/
theorem two_pairs (u v : N.V) (a b c d : ℝ) :
    two N K (fun τ => a * (sp (τ u).1 * sp (τ v).1) + b * (sp (τ u).2 * sp (τ v).2) + c * (sp (τ u).1 * sp (τ v).2) + d * (sp (τ u).2 * sp (τ v).1)) =
      (a + b) * (s2 N K u v * Z N K) := by
  let pr : ((N.V → ℤˣ) → ℝ) → ((N.V → ℤˣ) → ℝ) → ℝ := fun f g => two N K fun τ => f (fun v => (τ v).1) * g fun v => (τ v).2
  have hp : ∀ f g, pr f g = num N K f * num N K g := fun f g => two_prod N K f g
  have h : two N K (fun τ => a * (sp (τ u).1 * sp (τ v).1) + b * (sp (τ u).2 * sp (τ v).2) + c * (sp (τ u).1 * sp (τ v).2) + d * (sp (τ u).2 * sp (τ v).1)) =
      a * pr (fun σ => sp (σ u) * sp (σ v)) (fun _ => 1) + b * pr (fun _ => 1) (fun σ => sp (σ u) * sp (σ v)) + c * pr (fun σ => sp (σ u)) (fun σ => sp (σ v)) +
      d * pr (fun σ => sp (σ v)) (fun σ => sp (σ u)) := by
    simp only [pr, two, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun τ _ => by ring
  rw [h]; simp only [hp, num_odd, num_one]
  unfold s2; ring

theorem two_tt (u v : N.V) : two N K (fun τ => tt (τ u) * tt (τ v)) = 2 * (s2 N K u v * Z N K) := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, ← two_pairs N K u v 1 1 1 1]
  congr 1; funext τ; simp only [tt]; ring
theorem two_qq (u v : N.V) : two N K (fun τ => qq (τ u) * qq (τ v)) = 2 * (s2 N K u v * Z N K) := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, ← two_pairs N K u v 1 1 (-1) (-1)]
  congr 1; funext τ; simp only [qq]; ring
theorem two_tq (u v : N.V) : two N K (fun τ => tt (τ u) * qq (τ v)) = 0 := by
  rw [show (0 : ℝ) = (1 + -1) * (s2 N K u v * Z N K) by ring, ← two_pairs N K u v 1 (-1) (-1) 1]
  congr 1; funext τ; simp only [tt, qq]; ring

/-- the four spins in two copies -/
theorem two_four (x y z t : N.V) : two N K (fun τ => tt (τ x) * tt (τ y) * (qq (τ z) * qq (τ t))) =
    2 * (s4 N K x y z t * Z N K + s2 N K x y * s2 N K z t - s2 N K x z * s2 N K y t - s2 N K x t * s2 N K y z) := by
  have o3 : ∀ p q r : N.V, num N K (fun σ => sp (σ p) * sp (σ q) * sp (σ r)) = 0 := by
    intro p q r
    have h : num N K (fun σ => sp (σ p) * sp (σ q) * sp (σ r)) = -num N K fun σ => sp (σ p) * sp (σ q) * sp (σ r) := by
      unfold num
      rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp (Equiv.mulLeft (fun _ => -1 : N.V → ℤˣ))]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Equiv.coe_mulLeft, Pi.mul_apply, sp_mul, sp_neg_one]
      have : ∀ x y : ℝ, -1 * x * (-1 * y) = x * y := fun x y => by ring
      simp only [this]
      ring
    linarith
  let F : (N.V → ℤˣ) → ℝ := fun σ => sp (σ x) * sp (σ y) * (sp (σ z) * sp (σ t))
  let P : N.V → N.V → (N.V → ℤˣ) → ℝ := fun u v σ => sp (σ u) * sp (σ v)
  let T : N.V → N.V → N.V → (N.V → ℤˣ) → ℝ := fun u v w σ => sp (σ u) * sp (σ v) * sp (σ w)
  let S : N.V → (N.V → ℤˣ) → ℝ := fun u σ => sp (σ u)
  let pr : ((N.V → ℤˣ) → ℝ) → ((N.V → ℤˣ) → ℝ) → ℝ := fun f g => two N K fun τ => f (fun v => (τ v).1) * g fun v => (τ v).2
  have hp : ∀ f g, pr f g = num N K f * num N K g := fun f g => two_prod N K f g
  have h : two N K (fun τ => tt (τ x) * tt (τ y) * (qq (τ z) * qq (τ t))) =
      pr F (fun _ => 1) + pr (fun _ => 1) F + pr (P x y) (P z t) + pr (P z t) (P x y) - pr (P x z) (P y t) - pr (P y t) (P x z) - pr (P x t) (P y z) - pr (P y z) (P x t)
      - pr (T x y z) (S t) - pr (T x y t) (S z) + pr (T x z t) (S y) + pr (T y z t) (S x) + pr (S x) (T y z t) + pr (S y) (T x z t) - pr (S z) (T x y t) - pr (S t) (T x y z) := by
    simp only [pr, two, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, F, P, T, S]
    exact Finset.sum_congr rfl fun τ _ => by simp only [tt, qq]; ring
  rw [h]
  simp only [hp]
  have e1 : ∀ u, num N K (S u) = 0 := fun u => num_odd N K u
  have e3 : ∀ u v w, num N K (T u v w) = 0 := fun u v w => o3 u v w
  rw [e1, e1, e1, e1, num_one]
  change s4 N K x y z t * Z N K + Z N K * s4 N K x y z t + s2 N K x y * s2 N K z t + s2 N K z t * s2 N K x y - s2 N K x z * s2 N K y t - s2 N K y t * s2 N K x z
    - s2 N K x t * s2 N K y z - s2 N K y z * s2 N K x t - _ - _ + _ + _ + _ + _ - _ - _ = _
  ring

/-- the four turned spins in four copies -/
theorem four_turn (x y z t : N.V) : quad N K (fun τ => turn 0 (τ x) * turn 1 (τ y) * (turn 2 (τ z) * turn 3 (τ t))) =
    (Z N K * Z N K) / 4 * (s2 N K x y * s2 N K z t + s2 N K x z * s2 N K y t + s2 N K x t * s2 N K y z - s4 N K x y z t * Z N K) := by
  let pr : ((N.V → Two) → ℝ) → ((N.V → Two) → ℝ) → ℝ := fun f g => quad N K fun τ => f (fun v => (τ v).1) * g fun v => (τ v).2
  have hp : ∀ f g, pr f g = two N K f * two N K g := fun f g => four_prod N K f g
  let a : (N.V → Two) → ℝ := fun τ => tt (τ x)
  let b : (N.V → Two) → ℝ := fun τ => tt (τ y)
  let c : (N.V → Two) → ℝ := fun τ => qq (τ z)
  let d : (N.V → Two) → ℝ := fun τ => qq (τ t)
  have h : quad N K (fun τ => turn 0 (τ x) * turn 1 (τ y) * (turn 2 (τ z) * turn 3 (τ t))) = (1 / 16) * (
      pr (fun τ => a τ * b τ * c τ) d - pr (fun τ => a τ * b τ * (c τ * d τ)) (fun _ => 1) + pr (fun τ => a τ * b τ) (fun τ => c τ * d τ) - pr (fun τ => a τ * b τ * d τ) c
      - pr (fun τ => a τ * c τ) (fun τ => b τ * d τ) + pr (fun τ => a τ * c τ * d τ) b - pr a (fun τ => b τ * c τ * d τ) + pr (fun τ => a τ * d τ) (fun τ => b τ * c τ)
      + pr (fun τ => b τ * c τ) (fun τ => a τ * d τ) - pr (fun τ => b τ * c τ * d τ) a + pr b (fun τ => a τ * c τ * d τ) - pr (fun τ => b τ * d τ) (fun τ => a τ * c τ)
      - pr c (fun τ => a τ * b τ * d τ) + pr (fun τ => c τ * d τ) (fun τ => a τ * b τ) - pr (fun _ => 1) (fun τ => a τ * b τ * (c τ * d τ)) + pr d (fun τ => a τ * b τ * c τ)) := by
    simp only [pr, quad, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, a, b, c, d]
    exact Finset.sum_congr rfl fun τ _ => by simp only [turn]; ring
  have ea : two N K a = 0 := two_t N K x
  have eb : two N K b = 0 := two_t N K y
  have ec : two N K c = 0 := two_q N K z
  have ed : two N K d = 0 := two_q N K t
  have e1 : two N K (fun τ => a τ * c τ) = 0 := two_tq N K x z
  have e2 : two N K (fun τ => a τ * d τ) = 0 := two_tq N K x t
  have e3 : two N K (fun τ => b τ * d τ) = 0 := two_tq N K y t
  have e4 : two N K (fun τ => a τ * b τ) = 2 * (s2 N K x y * Z N K) := two_tt N K x y
  have e5 : two N K (fun τ => c τ * d τ) = 2 * (s2 N K z t * Z N K) := two_qq N K z t
  have e6 : two N K (fun τ => a τ * b τ * (c τ * d τ)) = _ := two_four N K x y z t
  rw [h]
  simp only [hp, ea, eb, ec, ed, e1, e2, e3, e4, e5, e6, two_one]
  ring

/-- **Lebowitz' inequality** (1974) with the proof of Ellis and Monroe: four copies of the magnet, turned. -/
theorem lebowitz (hK : ∀ e, 0 ≤ K e) (x y z t : N.V) :
    corr4 N K x y z t ≤ corr2 N K x y * corr2 N K z t + corr2 N K x z * corr2 N K y t + corr2 N K x t * corr2 N K y z := by
  have hZ := Z_pos N K
  have g := good_turn (good_turn (good_turn (good_turn (good_bonds N.a N.b K hK) 0 x) 1 y) 2 z) 3 t (fun _ _ => 0)
  have h0 : 0 ≤ quad N K fun τ => turn 0 (τ x) * turn 1 (τ y) * (turn 2 (τ z) * turn 3 (τ t)) := by
    refine g.trans_eq (Finset.sum_congr rfl fun τ _ => ?_)
    simp only [pow_zero, Finset.prod_const_one, one_mul]
    ring
  rw [four_turn] at h0
  have h1 : 0 ≤ s2 N K x y * s2 N K z t + s2 N K x z * s2 N K y t + s2 N K x t * s2 N K y z - s4 N K x y z t * Z N K :=
    nonneg_of_mul_nonneg_right h0 (by positivity)
  have e : corr2 N K x y * corr2 N K z t + corr2 N K x z * corr2 N K y t + corr2 N K x t * corr2 N K y z - corr4 N K x y z t =
      (s2 N K x y * s2 N K z t + s2 N K x z * s2 N K y t + s2 N K x t * s2 N K y z - s4 N K x y z t * Z N K) / (Z N K * Z N K) := by
    unfold corr2 corr4 mean s2 s4
    field_simp
  have : 0 ≤ (s2 N K x y * s2 N K z t + s2 N K x z * s2 N K y t + s2 N K x t * s2 N K y z - s4 N K x y z t * Z N K) / (Z N K * Z N K) := div_nonneg h1 (by positivity)
  rw [← e] at this
  linarith

/-- **The upper end** (a case of Ginibre's inequality): what the correlation of four atoms lacks compared with free particles is at most twice each of the three products of pairs. -/
theorem ginibre_four (hK : ∀ e, 0 ≤ K e) (x y z t : N.V) :
    corr2 N K x z * corr2 N K y t + corr2 N K x t * corr2 N K y z ≤ corr4 N K x y z t + corr2 N K x y * corr2 N K z t := by
  have hZ := Z_pos N K
  have key : 0 ≤ s4 N K x y z t * Z N K + s2 N K x y * s2 N K z t - s2 N K x z * s2 N K y t - s2 N K x t * s2 N K y z := by
    unfold s4 s2
    rw [← num_one, num_mul, num_mul, num_mul, num_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun α _ => ?_
    have : ∀ σ ∈ (Finset.univ : Finset (N.V → ℤˣ)), True := fun _ _ => trivial
    have e : (∑ σ : N.V → ℤˣ, sp (σ x) * sp (σ y) * (sp (σ z) * sp (σ t)) * 1 * ∏ e, Real.exp (K e * (1 + sp (α (N.a e)) * sp (α (N.b e))) * (sp (σ (N.a e)) * sp (σ (N.b e))))) +
        (∑ σ : N.V → ℤˣ, sp (σ x) * sp (σ y) * (sp ((α * σ) z) * sp ((α * σ) t)) * ∏ e, Real.exp (K e * (1 + sp (α (N.a e)) * sp (α (N.b e))) * (sp (σ (N.a e)) * sp (σ (N.b e))))) -
        (∑ σ : N.V → ℤˣ, sp (σ x) * sp (σ z) * (sp ((α * σ) y) * sp ((α * σ) t)) * ∏ e, Real.exp (K e * (1 + sp (α (N.a e)) * sp (α (N.b e))) * (sp (σ (N.a e)) * sp (σ (N.b e))))) -
        (∑ σ : N.V → ℤˣ, sp (σ x) * sp (σ t) * (sp ((α * σ) y) * sp ((α * σ) z)) * ∏ e, Real.exp (K e * (1 + sp (α (N.a e)) * sp (α (N.b e))) * (sp (σ (N.a e)) * sp (σ (N.b e))))) =
        (1 + sp (α z) * sp (α t) - sp (α y) * sp (α t) - sp (α y) * sp (α z)) *
          ∑ σ : N.V → ℤˣ, (sp (σ x) * sp (σ y) * (sp (σ z) * sp (σ t))) * ∏ e, Real.exp (K e * (1 + sp (α (N.a e)) * sp (α (N.b e))) * (sp (σ (N.a e)) * sp (σ (N.b e)))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Pi.mul_apply, sp_mul]
      ring
    rw [e]
    refine mul_nonneg ?_ (griffiths_one N.a N.b (fun σ => sp (σ x) * sp (σ y) * (sp (σ z) * sp (σ t))) (fun σ ρ => by simp only [Pi.mul_apply, sp_mul]; ring) _ fun e => mul_nonneg (hK e) ?_)
    · rcases sp_cases (α z) with h1 | h1 <;> rcases sp_cases (α t) with h2 | h2 <;> rcases sp_cases (α y) with h3 | h3 <;> rw [h1, h2, h3] <;> norm_num
    · rcases sp_cases (α (N.a e)) with h1 | h1 <;> rcases sp_cases (α (N.b e)) with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have e : corr4 N K x y z t + corr2 N K x y * corr2 N K z t - corr2 N K x z * corr2 N K y t - corr2 N K x t * corr2 N K y z =
      (s4 N K x y z t * Z N K + s2 N K x y * s2 N K z t - s2 N K x z * s2 N K y t - s2 N K x t * s2 N K y z) / (Z N K * Z N K) := by
    unfold corr2 corr4 mean s2 s4
    field_simp
  have : 0 ≤ (s4 N K x y z t * Z N K + s2 N K x y * s2 N K z t - s2 N K x z * s2 N K y t - s2 N K x t * s2 N K y z) / (Z N K * Z N K) := div_nonneg key (by positivity)
  rw [← e] at this
  linarith

end copies

/-- **The window for four spins.** What the correlation of four atoms lacks compared with three pairs of free particles is at least 0 and at most twice the smallest of the three products of pairs. -/
theorem four_spins (N : Net) (K : N.E → ℝ) (hK : ∀ e, 0 ≤ K e) (x y z t : N.V) :
    0 ≤ corr2 N K x y * corr2 N K z t + corr2 N K x z * corr2 N K y t + corr2 N K x t * corr2 N K y z - corr4 N K x y z t ∧
    corr2 N K x y * corr2 N K z t + corr2 N K x z * corr2 N K y t + corr2 N K x t * corr2 N K y z - corr4 N K x y z t ≤
      2 * min (corr2 N K x y * corr2 N K z t) (min (corr2 N K x z * corr2 N K y t) (corr2 N K x t * corr2 N K y z)) := by
  have s1 : ∀ p q : N.V, corr2 N K p q = corr2 N K q p := fun p q => by unfold corr2; congr 1; funext σ; ring
  have h0 := lebowitz N K hK x y z t
  have h1 := ginibre_four N K hK x y z t
  have h2 := ginibre_four N K hK x z y t
  have h3 := ginibre_four N K hK x t y z
  have e2 : corr4 N K x z y t = corr4 N K x y z t := by unfold corr4; congr 1; funext σ; ring
  have e3 : corr4 N K x t y z = corr4 N K x y z t := by unfold corr4; congr 1; funext σ; ring
  rw [e2, s1 z y] at h2
  rw [e3, s1 t z, s1 t y] at h3
  refine ⟨by linarith, ?_⟩
  rcases min_cases (corr2 N K x y * corr2 N K z t) (min (corr2 N K x z * corr2 N K y t) (corr2 N K x t * corr2 N K y z)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · linarith
  · rcases min_cases (corr2 N K x z * corr2 N K y t) (corr2 N K x t * corr2 N K y z) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h'] <;> linarith

end Magnet

#print axioms Magnet.share_window
#print axioms Magnet.film_lower
#print axioms Magnet.film_upper
#print axioms Magnet.film_tension
#print axioms Magnet.critical_film
#print axioms Magnet.hot_cold
#print axioms Magnet.cold_side
#print axioms Magnet.cold_curvature
#print axioms Magnet.griffiths_two
#print axioms Magnet.lebowitz
#print axioms Magnet.ginibre_four
#print axioms Magnet.four_spins
