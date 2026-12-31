import CircleTheorem

/-
  The weights of the walls on and inside the unit circle. For Lean 4 with Mathlib (checked with version 4.33.0 of both). 28 December 2026.
  CircleTheorem.lean has to be compiled before.

  THE SETTING. A finite network has atoms v and bonds e between a e and b e. Two unequal spins at the ends of a bond e cost the factor u e, 0 ≤ u e ≤ 1
  (in the magnet u = exp(-2K)). The network is surrounded by fixed spins. An atom v that differs from its surroundings costs the factor w v, 0 ≤ w v ≤ 1
  (in the magnet w v = u to the number of bonds that leave the network at v). Every spin down has the factor z = exp(-2h); z may be complex.

    `plus z`    the partition function if all spins outside point up:   an atom that points down has the factor z * w v
    `minus z`   the partition function if all spins outside point down: an atom that points down has the factor z, one that points up the factor w v

  THE THEOREMS
    `plus_ne_zero`    `plus z` is not zero for |z| < 1                              (the circle theorem of Lee and Yang)
    `minus_eq`        `minus z = z ^ n * plus (1 / z)`, n = number of atoms
    `weight_le`       |minus z| ≤ |plus z| for |z| ≤ 1
    `weight_circle`   |minus z| = |plus z| for |z| = 1

  No proof is left out. Made with Claude, an AI model by Anthropic.
-/
set_option linter.unusedSectionVars false
open Polynomial
namespace Weights
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- the factor of all bonds inside the network -/
noncomputable def bonds (a b : E → V) (u : E → ℝ) (σ : V → ℤˣ) : ℝ := ∏ e, if σ (a e) = σ (b e) then 1 else u e
/-- all spins outside point up -/
noncomputable def plus (a b : E → V) (u : E → ℝ) (w : V → ℝ) (z : ℂ) : ℂ :=
  ∑ σ : V → ℤˣ, (bonds a b u σ : ℂ) * ∏ v, if σ v = 1 then 1 else z * (w v : ℂ)
/-- all spins outside point down -/
noncomputable def minus (a b : E → V) (u : E → ℝ) (w : V → ℝ) (z : ℂ) : ℂ :=
  ∑ σ : V → ℤˣ, (bonds a b u σ : ℂ) * ∏ v, if σ v = 1 then (w v : ℂ) else z

variable (a b : E → V) (u : E → ℝ) (w : V → ℝ)

/-- the circle theorem in this form -/
theorem plus_ne_zero (hu : ∀ e, 0 ≤ u e ∧ u e ≤ 1) (hw : ∀ v, 0 ≤ w v ∧ w v ≤ 1) (z : ℂ) (hz : ‖z‖ < 1) : plus a b u w z ≠ 0 := by
  set T : E → ℝ := fun e => (1 - u e) / (1 + u e) with hT
  have p : ∀ e, 0 < 1 + u e := fun e => by linarith [(hu e).1]
  have t0 : ∀ e, 0 ≤ T e := fun e => div_nonneg (by linarith [(hu e).2]) (p e).le
  have t1 : ∀ e, T e ≤ 1 := fun e => by simp only [hT]; rw [div_le_one (p e)]; linarith [(hu e).1]
  have g := LeeYang.good_network a b T t0 t1 (fun v => z * (w v : ℂ)) (fun v => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw v).1]
    calc ‖z‖ * w v ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left (hw v).2 (norm_nonneg _)
      _ < 1 := by linarith)
  have key : LeeYang.Pol (fun σ : V → ℤˣ => ∏ e, (1 + (T e : ℂ) * (LeeYang.spin σ (a e) * LeeYang.spin σ (b e)))) (fun v => z * (w v : ℂ))
      = (∏ e, (1 + (T e : ℂ))) * plus a b u w z := by
    unfold LeeYang.Pol plus
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← mul_assoc]
    congr 1
    unfold bonds
    rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    have pc : (1 + (u e : ℂ)) ≠ 0 := by exact_mod_cast (p e).ne'
    have hTe : (T e : ℂ) = (1 - (u e : ℂ)) / (1 + (u e : ℂ)) := by simp only [hT]; push_cast; ring
    rw [hTe]
    rcases Int.units_eq_one_or (σ (a e)) with h1 | h1 <;> rcases Int.units_eq_one_or (σ (b e)) with h2 | h2 <;>
      simp [LeeYang.spin, h1, h2] <;> field_simp <;> ring
  intro h0
  exact g (by rw [key, h0, mul_zero])

/-- turning all spins around: the two partition functions are images of each other -/
theorem minus_eq (z : ℂ) (hz : z ≠ 0) : minus a b u w z = z ^ Fintype.card V * plus a b u w z⁻¹ := by
  unfold minus plus
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.neg (V → ℤˣ)) _ _ fun σ => ?_
  have hb : bonds a b u ((Equiv.neg (V → ℤˣ)) σ) = bonds a b u σ := by
    unfold bonds
    refine Finset.prod_congr rfl fun e _ => ?_
    simp [neg_inj]
  rw [hb, mul_left_comm]
  congr 1
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rcases Int.units_eq_one_or (σ v) with h | h
  · simp [h, hz]
  · simp [h]

/-- the partition function as a polynomial in z -/
noncomputable def poly : ℂ[X] := ∑ σ : V → ℤˣ, C (bonds a b u σ : ℂ) * ∏ v, if σ v = 1 then 1 else C (w v : ℂ) * X

theorem poly_eval (z : ℂ) : (poly a b u w).eval z = plus a b u w z := by
  unfold poly plus
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [eval_mul, eval_C, eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  split_ifs
  · rw [eval_one]
  · rw [eval_mul, eval_C, eval_X, mul_comm]

theorem poly_degree : (poly a b u w).natDegree ≤ Fintype.card V := by
  unfold poly
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ 1 fun v _ => ?_).trans (by rw [smul_eq_mul, mul_one, Finset.card_univ])
  split_ifs
  · rw [natDegree_one]; exact Nat.zero_le _
  · exact (natDegree_C_mul_le _ _).trans natDegree_X_le

/-- real coefficients -/
theorem minus_conj (z : ℂ) : minus a b u w ((starRingEnd ℂ) z) = (starRingEnd ℂ) (minus a b u w z) := by
  unfold minus
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_mul, map_prod, Complex.conj_ofReal]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  split_ifs
  · rw [Complex.conj_ofReal]
  · rfl

/-- one zero ζ outside the circle: |1 - z̄ ζ| ≤ |z - ζ| for |z| ≤ 1 ≤ |ζ| -/
theorem one_factor (z ζ : ℂ) (hz : ‖z‖ ≤ 1) (h : 1 ≤ ‖ζ‖) : ‖1 - (starRingEnd ℂ) z * ζ‖ ≤ ‖z - ζ‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h1 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (norm_nonneg z) hz 2
    rw [Complex.sq_norm, Complex.normSq_apply] at this; nlinarith
  have h2 : 1 ≤ ζ.re ^ 2 + ζ.im ^ 2 := by
    have := pow_le_pow_left₀ zero_le_one h 2
    rw [Complex.sq_norm, Complex.normSq_apply] at this; nlinarith
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

/-- THE WEIGHT OF A WALL: turning the surroundings around never makes the partition function larger inside the unit circle -/
theorem weight_le (hu : ∀ e, 0 ≤ u e ∧ u e ≤ 1) (hw : ∀ v, 0 ≤ w v ∧ w v ≤ 1) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖minus a b u w z‖ ≤ ‖plus a b u w z‖ := by
  by_cases hz0 : z = 0
  · subst hz0
    have e1 : plus a b u w 0 = 1 := by
      unfold plus
      rw [Finset.sum_eq_single (fun _ => 1)]
      · simp [bonds]
      · intro σ _ hσ
        obtain ⟨v, hv⟩ : ∃ v, σ v ≠ 1 := by by_contra h; push Not at h; exact hσ (funext h)
        rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv]), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have e2 : minus a b u w 0 = ∏ v, (w v : ℂ) := by
      unfold minus
      rw [Finset.sum_eq_single (fun _ => 1)]
      · simp [bonds]
      · intro σ _ hσ
        obtain ⟨v, hv⟩ : ∃ v, σ v ≠ 1 := by by_contra h; push Not at h; exact hσ (funext h)
        rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv]), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [e1, e2, norm_prod, norm_one]
    refine Finset.prod_le_one (fun v _ => norm_nonneg _) fun v _ => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (hw v).1]; exact (hw v).2
  set P := poly a b u w with hP
  have hP0 : P ≠ 0 := by
    intro h
    refine plus_ne_zero a b u w hu hw 0 (by simp) ?_
    rw [← poly_eval, ← hP, h, eval_zero]
  have hs : P.Splits := IsAlgClosed.splits P
  have hc : Multiset.card P.roots = P.natDegree := (splits_iff_card_roots.mp hs)
  have fac : ∀ y : ℂ, P.eval y = P.leadingCoeff * (P.roots.map fun ζ => y - ζ).prod := by
    intro y
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hc]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    simp
  have hr : ∀ ζ ∈ P.roots, 1 ≤ ‖ζ‖ := by
    intro ζ h
    by_contra hlt
    push Not at hlt
    refine plus_ne_zero a b u w hu hw ζ hlt ?_
    rw [← poly_eval]; exact (mem_roots hP0).mp h
  set y := (starRingEnd ℂ) z with hy
  have hy0 : y ≠ 0 := by rw [hy]; simpa using hz0
  have hyn : ‖y‖ = ‖z‖ := by rw [hy]; exact Complex.norm_conj z
  have hd : P.natDegree ≤ Fintype.card V := poly_degree a b u w
  have e1 : ‖minus a b u w z‖ = ‖minus a b u w y‖ := by rw [hy, minus_conj, Complex.norm_conj]
  have e2 : minus a b u w y = y ^ (Fintype.card V - P.natDegree) * (P.leadingCoeff * (P.roots.map fun ζ => 1 - y * ζ).prod) := by
    rw [minus_eq a b u w y hy0, ← poly_eval, ← hP, fac]
    have : (P.roots.map fun ζ => 1 - y * ζ).prod = y ^ P.natDegree * (P.roots.map fun ζ => y⁻¹ - ζ).prod := by
      rw [← hc]
      generalize P.roots = R
      induction R using Multiset.induction_on with
      | empty => simp
      | cons ζ R ih =>
        rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, ih]
        have : (1 - y * ζ : ℂ) = y * (y⁻¹ - ζ) := by rw [mul_sub, mul_inv_cancel₀ hy0]
        rw [this]; ring
    rw [this]
    calc y ^ Fintype.card V * (P.leadingCoeff * (P.roots.map fun ζ => y⁻¹ - ζ).prod)
        = y ^ (Fintype.card V - P.natDegree + P.natDegree) * (P.leadingCoeff * (P.roots.map fun ζ => y⁻¹ - ζ).prod) := by rw [Nat.sub_add_cancel hd]
      _ = _ := by rw [pow_add]; ring
  have prodle : ∀ R : Multiset ℂ, (∀ ζ ∈ R, 1 ≤ ‖ζ‖) → ‖(R.map fun ζ => 1 - y * ζ).prod‖ ≤ ‖(R.map fun ζ => z - ζ).prod‖ := by
    intro R
    induction R using Multiset.induction_on with
    | empty => intro _; simp
    | cons ζ R ih =>
      intro h
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, norm_mul, norm_mul]
      exact mul_le_mul (one_factor z ζ hz (h ζ (Multiset.mem_cons_self _ _))) (ih fun x hx => h x (Multiset.mem_cons_of_mem hx)) (norm_nonneg _) (norm_nonneg _)
  rw [e1, e2, ← poly_eval, ← hP, fac z, norm_mul, norm_mul, norm_mul, norm_pow, hyn]
  calc ‖z‖ ^ (Fintype.card V - P.natDegree) * (‖P.leadingCoeff‖ * ‖(P.roots.map fun ζ => 1 - y * ζ).prod‖)
      ≤ 1 * (‖P.leadingCoeff‖ * ‖(P.roots.map fun ζ => z - ζ).prod‖) :=
        mul_le_mul (pow_le_one₀ (norm_nonneg _) hz) (mul_le_mul_of_nonneg_left (prodle _ hr) (norm_nonneg _)) (by positivity) zero_le_one
    _ = _ := one_mul _

/-- on the unit circle both partition functions have the same modulus -/
theorem weight_circle (hu : ∀ e, 0 ≤ u e ∧ u e ≤ 1) (hw : ∀ v, 0 ≤ w v ∧ w v ≤ 1) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖minus a b u w z‖ = ‖plus a b u w z‖ := by
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; exact zero_ne_one hz
  refine le_antisymm (weight_le a b u w hu hw z hz.le) ?_
  have hi : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz, inv_one]
  have h1 := weight_le a b u w hu hw z⁻¹ hi.le
  rw [minus_eq a b u w z⁻¹ (inv_ne_zero hz0), inv_inv, norm_mul, norm_pow, hi, one_pow, one_mul] at h1
  rwa [minus_eq a b u w z hz0, norm_mul, norm_pow, hz, one_pow, one_mul]

end Weights

#print axioms Weights.plus_ne_zero
#print axioms Weights.minus_eq
#print axioms Weights.weight_le
#print axioms Weights.weight_circle
