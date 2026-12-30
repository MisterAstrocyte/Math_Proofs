import LeeYang
import Mathlib.Analysis.Complex.Polynomial.Basic

/-
  Two theorems for a list of open problems about the Ising model, for Lean 4 with Mathlib (checked with version 4.33.0 of both). 27 December 2026.
  Twin.lean, TwinHaar.lean and LeeYang.lean have to be compiled before.

  THE THEOREMS   (network with atoms V and bonds E, couplings T = tanh K between 0 and 1, t = tanh of the field)
    `Twin.zeros_pairs`       The zeros t = iτ of the magnet in a field and its correlations without a field:  the sum of 1/τ² over all zeros is twice the
                             sum of the correlations of all pairs of atoms.
    `Twin.zeros_quadruples`  The sum of 1/τ⁴ is 2 A² - 4 B, where A is the sum over all pairs and B the sum over all sets of four atoms.
    `Twin.no_early_zero`     So every zero has 1/τ⁴ ≤ A² - 2 B, and
    `Twin.some_early_zero`   some zero has 1/τ² ≥ (A² - 2 B) / A.
    `Twin.loops_and_coins`   Closed loops with weight t = tanh K for each bond, together with independent coins that open a bond with probability t, have the
                             law of the random clusters with p = 1 - exp(-2K).

  There is no `sorry`. The last lines print the axioms: only propext, Classical.choice and Quot.sound. Made with Claude, an AI model by Anthropic.
-/
set_option linter.unusedSectionVars false
namespace Twin
open Polynomial

/-! ### Elementary symmetric functions and sums of powers, up to the fourth -/
/-- the polynomial with constant term 1 and zeros at -1/u -/
noncomputable def prodU (s : Multiset ℂ) : ℂ[X] := (s.map fun u => 1 + C u * X).prod

theorem prodU_cons (u : ℂ) (s : Multiset ℂ) : prodU (u ::ₘ s) = (1 + C u * X) * prodU s := by simp [prodU]

theorem coeff_cons (u : ℂ) (s : Multiset ℂ) (n : ℕ) : (prodU (u ::ₘ s)).coeff (n + 1) = (prodU s).coeff (n + 1) + u * (prodU s).coeff n := by
  rw [prodU_cons, add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul]

theorem coeff_zero' (s : Multiset ℂ) : (prodU s).coeff 0 = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [prodU]
  | cons u s ih => rw [prodU_cons, mul_coeff_zero, ih]; simp

theorem newton (s : Multiset ℂ) :
    (s.map fun u => u ^ 2).sum = (prodU s).coeff 1 ^ 2 - 2 * (prodU s).coeff 2 ∧
    (s.map fun u => u ^ 4).sum = (prodU s).coeff 1 ^ 4 - 4 * (prodU s).coeff 1 ^ 2 * (prodU s).coeff 2 + 2 * (prodU s).coeff 2 ^ 2
      + 4 * (prodU s).coeff 1 * (prodU s).coeff 3 - 4 * (prodU s).coeff 4 := by
  induction s using Multiset.induction_on with
  | empty =>
    have h : ∀ n, (prodU 0).coeff (n + 1) = 0 := by intro n; simp [prodU, coeff_one]
    simp [h 0, h 1, h 2, h 3]
  | cons u s ih =>
    obtain ⟨h2, h4⟩ := ih
    have e1 := coeff_cons u s 0
    have e2 := coeff_cons u s 1
    have e3 := coeff_cons u s 2
    have e4 := coeff_cons u s 3
    rw [coeff_zero'] at e1
    simp only [Nat.reduceAdd] at e1 e2 e3 e4
    constructor
    · rw [Multiset.map_cons, Multiset.sum_cons, h2, e1, e2]; ring
    · rw [Multiset.map_cons, Multiset.sum_cons, h4, e1, e2, e3, e4]; ring

theorem cast_sum (s : Multiset ℂ) (f : ℂ → ℝ) : (((s.map f).sum : ℝ) : ℂ) = (s.map fun r => ((f r : ℝ) : ℂ)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih => rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, Complex.ofReal_add, ih]
theorem neg_sum (s : Multiset ℂ) (g : ℂ → ℂ) : (s.map fun r => -g r).sum = -(s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih => rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, ih]; ring

/-- a polynomial that is not zero at 0, written with its zeros -/
theorem by_zeros (p : ℂ[X]) (h0 : p.coeff 0 ≠ 0) : p = C (p.coeff 0) * prodU (p.roots.map fun r => -r⁻¹) := by
  have hs : p = C p.leadingCoeff * (p.roots.map fun r => X - C r).prod := (IsAlgClosed.splits p).eq_prod_roots
  have hp : p ≠ 0 := by intro h; rw [h] at h0; simp at h0
  have hr : ∀ r ∈ p.roots, r ≠ 0 := by
    intro r hr e
    rw [e, mem_roots hp, IsRoot, ← coeff_zero_eq_eval_zero] at hr; exact h0 hr
  have key : ∀ s : Multiset ℂ, (∀ r ∈ s, r ≠ 0) → (s.map fun r => X - C r).prod = C ((s.map fun r => -r).prod) * prodU (s.map fun r => -r⁻¹) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp [prodU]
    | cons r s ih =>
      intro h
      have hr0 := h r (Multiset.mem_cons_self r s)
      rw [Multiset.map_cons, Multiset.prod_cons, ih fun q hq => h q (Multiset.mem_cons_of_mem hq), Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons,
        prodU_cons, C_mul]
      have : (X - C r : ℂ[X]) = C (-r) * (1 + C (-r⁻¹) * X) := by
        rw [mul_add, mul_one, ← mul_assoc, ← C_mul]
        have : -r * -r⁻¹ = 1 := by field_simp
        rw [this]; simp; ring
      rw [this]; ring
  have k := key p.roots hr
  have h1 : p = C (p.leadingCoeff * (p.roots.map fun r => -r).prod) * prodU (p.roots.map fun r => -r⁻¹) := by
    conv_lhs => rw [hs, k]
    rw [C_mul]; ring
  have h2 : p.coeff 0 = p.leadingCoeff * (p.roots.map fun r => -r).prod := by
    conv_lhs => rw [h1]
    rw [coeff_C_mul, coeff_zero', mul_one]
  rw [h2]; exact h1

section Graph
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- the weight of a state without a field -/
noncomputable def wt (a b : E → V) (T : E → ℝ) (σ : V → ℤˣ) : ℂ := ∏ e, (1 + (T e : ℂ) * (spin σ (a e) * spin σ (b e)))
/-- the correlation of the atoms in s, without a field -/
noncomputable def corr (a b : E → V) (T : E → ℝ) (s : Finset V) : ℂ := (∑ σ : V → ℤˣ, wt a b T σ * ∏ v ∈ s, spin σ v) / ∑ σ : V → ℤˣ, wt a b T σ
/-- the magnet in a field as a polynomial in t = tanh of the field -/
noncomputable def fieldPoly (a b : E → V) (T : E → ℝ) : ℂ[X] := ∑ σ : V → ℤˣ, C (wt a b T σ) * ∏ v, (1 + C (spin σ v) * X)

theorem fieldPoly_eval (a b : E → V) (T : E → ℝ) (t : ℂ) : (fieldPoly a b T).eval t = inField a b T t := by
  unfold fieldPoly inField wt
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [eval_mul, eval_C, eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  simp; ring

theorem fieldPoly_coeff (a b : E → V) (T : E → ℝ) (n : ℕ) :
    (fieldPoly a b T).coeff n = ∑ s ∈ Finset.powersetCard n Finset.univ, ∑ σ : V → ℤˣ, wt a b T σ * ∏ v ∈ s, spin σ v := by
  unfold fieldPoly
  rw [finsetSum_coeff, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [coeff_C_mul, Finset.prod_one_add, finsetSum_coeff, ← Finset.mul_sum]
  congr 1
  have : ∀ s : Finset V, (∏ v ∈ s, (C (spin σ v) * X : ℂ[X])).coeff n = if s.card = n then ∏ v ∈ s, spin σ v else 0 := by
    intro s
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, coeff_C_mul, coeff_X_pow]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  simp only [this]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext s; simp [Finset.mem_powersetCard]

/-- the constant term is the sum over all states without a field, and it is not zero -/
theorem fieldPoly_zero (a b : E → V) (T : E → ℝ) : (fieldPoly a b T).coeff 0 = ∑ σ : V → ℤˣ, wt a b T σ := by
  rw [fieldPoly_coeff]; simp

theorem fieldPoly_corr (a b : E → V) (T : E → ℝ) (h : ∑ σ : V → ℤˣ, wt a b T σ ≠ 0) (n : ℕ) :
    (fieldPoly a b T).coeff n = (fieldPoly a b T).coeff 0 * ∑ s ∈ Finset.powersetCard n Finset.univ, corr a b T s := by
  rw [fieldPoly_zero, fieldPoly_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold corr; rw [mul_div_cancel₀ _ h]

/-- an odd number of spins has no correlation without a field -/
theorem corr_odd (a b : E → V) (T : E → ℝ) (s : Finset V) (hs : Odd s.card) : corr a b T s = 0 := by
  unfold corr
  have : ∑ σ : V → ℤˣ, wt a b T σ * ∏ v ∈ s, spin σ v = -∑ σ : V → ℤˣ, wt a b T σ * ∏ v ∈ s, spin σ v := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.neg (V → ℤˣ)) _ _ fun σ => ?_
    have h1 : ∀ v, spin ((Equiv.neg (V → ℤˣ)) σ) v = -spin σ v := by intro v; simp [spin]
    unfold wt; simp only [h1, Finset.prod_neg, hs.neg_one_pow]
    have : ∀ e, (1 + (T e : ℂ) * (-spin σ (a e) * -spin σ (b e))) = 1 + (T e : ℂ) * (spin σ (a e) * spin σ (b e)) := by intro e; ring
    simp only [this]; ring
  have h2 : ∑ σ : V → ℤˣ, wt a b T σ * ∏ v ∈ s, spin σ v = 0 := by linear_combination this / 2
  rw [h2, zero_div]

/-- the sums of the correlations of all pairs and of all sets of four atoms -/
noncomputable def allPairs (a b : E → V) (T : E → ℝ) : ℂ := ∑ s ∈ Finset.powersetCard 2 Finset.univ, corr a b T s
noncomputable def allFours (a b : E → V) (T : E → ℝ) : ℂ := ∑ s ∈ Finset.powersetCard 4 Finset.univ, corr a b T s

/-- couplings K ≥ 0 -/
noncomputable def th (K : E → ℝ) : E → ℝ := fun e => Real.tanh (K e)
theorem th_nonneg (K : E → ℝ) (hK : ∀ e, 0 ≤ K e) (e : E) : 0 ≤ th K e := by
  have hx : Real.exp (-K e) ≤ Real.exp (K e) := Real.exp_le_exp.mpr (by linarith [hK e])
  unfold th; rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (by rw [Real.sinh_eq]; linarith) (Real.cosh_pos _).le
/-- the zeros of the magnet in a field, as values of t = tanh of the field, each as often as it counts -/
noncomputable def zeros (a b : E → V) (K : E → ℝ) : Multiset ℂ := (fieldPoly a b (th K)).roots

theorem start_ne [Nonempty V] (a b : E → V) (K : E → ℝ) : (fieldPoly a b (th K)).coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero, fieldPoly_eval]; exact inField_zero a b K

theorem zeros_im [Nonempty V] (a b : E → V) (K : E → ℝ) (hK : ∀ e, 0 ≤ K e) (r : ℂ) (hr : r ∈ zeros a b K) : r.re = 0 ∧ r.im ≠ 0 := by
  have h0 := start_ne a b K
  have hp : fieldPoly a b (th K) ≠ 0 := by intro h; rw [h] at h0; simp at h0
  have h1 : inField a b (th K) r = 0 := by rw [← fieldPoly_eval]; exact (mem_roots hp).mp hr
  have h2 := lee_yang a b (th K) (th_nonneg K hK) (fun e => (Real.tanh_lt_one _).le) r h1
  refine ⟨h2, fun h3 => ?_⟩
  have : r = 0 := Complex.ext h2 h3
  rw [this] at h1; exact inField_zero a b K h1

theorem coeffs [Nonempty V] (a b : E → V) (K : E → ℝ) (n : ℕ) :
    (prodU ((zeros a b K).map fun r => -r⁻¹)).coeff n = ∑ s ∈ Finset.powersetCard n Finset.univ, corr a b (th K) s := by
  have h0 := start_ne a b K
  have h1 := by_zeros (fieldPoly a b (th K)) h0
  have h2 := fieldPoly_corr a b (th K) (by rw [← fieldPoly_zero]; exact h0) n
  have h3 : (fieldPoly a b (th K)).coeff n = (fieldPoly a b (th K)).coeff 0 * (prodU ((zeros a b K).map fun r => -r⁻¹)).coeff n := by
    conv_lhs => rw [h1]
    rw [coeff_C_mul]; rfl
  exact mul_left_cancel₀ h0 (h3.symm.trans h2)

theorem odd_sum (a b : E → V) (T : E → ℝ) (n : ℕ) (hn : Odd n) : ∑ s ∈ Finset.powersetCard n Finset.univ, corr a b T s = 0 := by
  refine Finset.sum_eq_zero fun s hs => corr_odd a b T s ?_
  rw [(Finset.mem_powersetCard.mp hs).2]; exact hn

/-- THE ZEROS AND THE PAIRS: the sum of 1/τ² over all zeros t = iτ is twice the sum of the correlations of all pairs of atoms -/
theorem zeros_pairs [Nonempty V] (a b : E → V) (K : E → ℝ) (hK : ∀ e, 0 ≤ K e) :
    (((zeros a b K).map fun r => 1 / r.im ^ 2).sum : ℝ) = (2 * allPairs a b (th K) : ℂ) := by
  have h := (newton ((zeros a b K).map fun r => -r⁻¹)).1
  rw [coeffs, coeffs, odd_sum _ _ _ 1 (by decide), Multiset.map_map] at h
  have e : ((zeros a b K).map ((fun u : ℂ => u ^ 2) ∘ fun r => -r⁻¹)) = (zeros a b K).map fun r => -((1 / r.im ^ 2 : ℝ) : ℂ) := by
    refine Multiset.map_congr rfl fun r hr => ?_
    obtain ⟨h1, h2⟩ := zeros_im a b K hK r hr
    have h3 : r = (r.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [h1]
    have h4 : (r.im : ℂ) ≠ 0 := by exact_mod_cast h2
    simp only [Function.comp]
    conv_lhs => rw [h3]
    push_cast; field_simp; rw [Complex.I_sq]; ring
  rw [e, neg_sum _ fun r => ((1 / r.im ^ 2 : ℝ) : ℂ)] at h
  rw [cast_sum]
  unfold allPairs
  linear_combination -h

/-- THE ZEROS AND THE SETS OF FOUR -/
theorem zeros_quadruples [Nonempty V] (a b : E → V) (K : E → ℝ) (hK : ∀ e, 0 ≤ K e) :
    (((zeros a b K).map fun r => (1 / r.im ^ 2) ^ 2).sum : ℝ) = (2 * allPairs a b (th K) ^ 2 - 4 * allFours a b (th K) : ℂ) := by
  have h := (newton ((zeros a b K).map fun r => -r⁻¹)).2
  rw [coeffs, coeffs, coeffs, coeffs, odd_sum _ _ _ 1 (by decide), odd_sum _ _ _ 3 (by decide), Multiset.map_map] at h
  have e : ((zeros a b K).map ((fun u : ℂ => u ^ 4) ∘ fun r => -r⁻¹)) = (zeros a b K).map fun r => (((1 / r.im ^ 2) ^ 2 : ℝ) : ℂ) := by
    refine Multiset.map_congr rfl fun r hr => ?_
    obtain ⟨h1, h2⟩ := zeros_im a b K hK r hr
    have h3 : r = (r.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [h1]
    have h4 : (r.im : ℂ) ≠ 0 := by exact_mod_cast h2
    simp only [Function.comp]
    conv_lhs => rw [h3]
    push_cast; field_simp; rw [Complex.I_pow_four]
  rw [e] at h
  rw [cast_sum, h]
  unfold allPairs allFours
  ring

theorem sums_real [Nonempty V] (a b : E → V) (K : E → ℝ) (hK : ∀ e, 0 ≤ K e) :
    ((zeros a b K).map fun r => 1 / r.im ^ 2).sum = 2 * (allPairs a b (th K)).re ∧
    ((zeros a b K).map fun r => (1 / r.im ^ 2) ^ 2).sum = 2 * (allPairs a b (th K)).re ^ 2 - 4 * (allFours a b (th K)).re := by
  have h1 := zeros_pairs a b K hK
  have h2 := zeros_quadruples a b K hK
  have hA : (allPairs a b (th K)).im = 0 := by
    have := congrArg Complex.im h1
    rw [Complex.ofReal_im] at this
    simp at this; exact this
  constructor
  · have := congrArg Complex.re h1
    rw [Complex.ofReal_re] at this
    rw [this]; simp
  · have := congrArg Complex.re h2
    rw [Complex.ofReal_re] at this
    rw [this]
    simp [pow_two, hA]

/-- the zeros come in pairs t, -t -/
theorem zeros_neg [Nonempty V] (a b : E → V) (K : E → ℝ) (r : ℂ) (hr : r ∈ zeros a b K) : -r ∈ zeros a b K := by
  have h0 := start_ne a b K
  have hp : fieldPoly a b (th K) ≠ 0 := by intro h; rw [h] at h0; simp at h0
  have h1 : inField a b (th K) r = 0 := by rw [← fieldPoly_eval]; exact (mem_roots hp).mp hr
  refine (mem_roots hp).mpr ?_
  show (fieldPoly a b (th K)).eval (-r) = 0
  rw [fieldPoly_eval, inField_neg]; exact h1

/-- NO ZERO COMES TOO EARLY: 1/τ⁴ ≤ A² - 2 B for every zero t = iτ -/
theorem no_early_zero [Nonempty V] (a b : E → V) (K : E → ℝ) (hK : ∀ e, 0 ≤ K e) (r : ℂ) (hr : r ∈ zeros a b K) :
    (1 / r.im ^ 2) ^ 2 ≤ (allPairs a b (th K)).re ^ 2 - 2 * (allFours a b (th K)).re := by
  have h2 := (sums_real a b K hK).2
  have hne : r ≠ -r := by
    intro h
    have := congrArg Complex.im h
    rw [Complex.neg_im] at this
    exact (zeros_im a b K hK r hr).2 (by linarith)
  have hle : ({r, -r} : Multiset ℂ) ≤ zeros a b K := by
    rw [Multiset.le_iff_subset (by simp [hne])]
    intro q hq
    rcases Multiset.mem_cons.mp hq with h | h
    · rw [h]; exact hr
    · rw [Multiset.mem_singleton.mp h]; exact zeros_neg a b K r hr
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp hle
  rw [hu, Multiset.map_add, Multiset.sum_add] at h2
  have h3 : 0 ≤ (u.map fun r => (1 / r.im ^ 2) ^ 2).sum := Multiset.sum_nonneg fun x hx => by
    obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hx; positivity
  have h4 : ((({r, -r} : Multiset ℂ)).map fun r => (1 / r.im ^ 2) ^ 2).sum = 2 * (1 / r.im ^ 2) ^ 2 := by
    simp [Multiset.insert_eq_cons]; ring
  rw [h4] at h2
  linarith

/-- ONE ZERO COMES EARLY: some zero has 1/τ² ≥ (A² - 2 B) / A -/
theorem some_early_zero [Nonempty V] (a b : E → V) (K : E → ℝ) (hK : ∀ e, 0 ≤ K e) (hA : 0 < (allPairs a b (th K)).re) :
    ∃ r ∈ zeros a b K, ((allPairs a b (th K)).re ^ 2 - 2 * (allFours a b (th K)).re) / (allPairs a b (th K)).re ≤ 1 / r.im ^ 2 := by
  obtain ⟨h1, h2⟩ := sums_real a b K hK
  by_contra hcon
  push Not at hcon
  set m := ((allPairs a b (th K)).re ^ 2 - 2 * (allFours a b (th K)).re) / (allPairs a b (th K)).re with hm
  have hne : zeros a b K ≠ 0 := by intro h; rw [h] at h1; simp at h1; linarith
  have h3 : ((zeros a b K).map fun r => (1 / r.im ^ 2) ^ 2).sum < ((zeros a b K).map fun r => m * (1 / r.im ^ 2)).sum := by
    refine Multiset.sum_lt_sum_of_nonempty hne fun r hr => ?_
    have hp : 0 < 1 / r.im ^ 2 := by have := (zeros_im a b K hK r hr).2; positivity
    rw [pow_two]; exact mul_lt_mul_of_pos_right (hcon r hr) hp
  rw [Multiset.sum_map_mul_left, h1, h2, hm] at h3
  have h4 : ((allPairs a b (th K)).re ^ 2 - 2 * (allFours a b (th K)).re) / (allPairs a b (th K)).re * (2 * (allPairs a b (th K)).re)
      = 2 * (allPairs a b (th K)).re ^ 2 - 4 * (allFours a b (th K)).re := by
    field_simp; ring
  rw [h4] at h3
  exact lt_irrefl _ h3

/-! ### Closed loops, coins and random clusters -/
/-- the weight of a set ω of open bonds in the random cluster picture: open with probability p between equal spins, summed over all spins -/
noncomputable def clusterWeight (a b : E → V) (p : E → ℝ) (ω : Finset E) : ℝ :=
  ∑ σ : V → ℤˣ, ∏ e, if e ∈ ω then p e * (if σ (a e) = σ (b e) then 1 else 0) else 1 - p e
/-- 2^|V| for a set of bonds in which every atom has an even number of bond ends (closed loops), 0 for every other set -/
noncomputable def closedLoops (a b : E → V) (η : Finset E) : ℝ := ∑ σ : V → ℤˣ, ∏ e ∈ η, (((σ (a e) : ℤ) : ℝ) * ((σ (b e) : ℤ) : ℝ))
/-- closed loops η with the factor t for each bond; every other bond is opened by a coin with probability t; ω is the set of all open bonds -/
noncomputable def loopsAndCoins (a b : E → V) (t : E → ℝ) (ω : Finset E) : ℝ :=
  ∑ η ∈ ω.powerset, closedLoops a b η * ((∏ e ∈ η, t e) * (∏ e ∈ ω \ η, t e) * ∏ e ∈ ωᶜ, (1 - t e))

/-- LOOPS AND COINS MAKE CLUSTERS: on every finite network, for every set ω of bonds, with one factor that does not depend on ω -/
theorem loops_and_coins (a b : E → V) (K : E → ℝ) (ω : Finset E) :
    clusterWeight a b (fun e => 1 - Real.exp (-2 * K e)) ω = (∏ e, (1 + Real.exp (-2 * K e)) / 2) * loopsAndCoins a b (th K) ω := by
  have ht : ∀ e, th K e = (1 - Real.exp (-2 * K e)) / (1 + Real.exp (-2 * K e)) := by
    intro e; unfold th
    have h1 : Real.exp (-2 * K e) = Real.exp (-K e) * Real.exp (-K e) := by rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (K e) * Real.exp (-K e) = 1 := by rw [← Real.exp_add]; simp
    have p1 := Real.exp_pos (K e); have p2 := Real.exp_pos (-K e)
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, h1, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination Real.exp (-K e) * h2
  have key : ∀ σ : V → ℤˣ, (∏ e, if e ∈ ω then (1 - Real.exp (-2 * K e)) * (if σ (a e) = σ (b e) then (1 : ℝ) else 0) else 1 - (1 - Real.exp (-2 * K e)))
      = (∏ e, (1 + Real.exp (-2 * K e)) / 2) * ((∏ e ∈ ω, (1 + ((σ (a e) : ℤ) : ℝ) * ((σ (b e) : ℤ) : ℝ))) * ((∏ e ∈ ω, th K e) * ∏ e ∈ ωᶜ, (1 - th K e))) := by
    intro σ
    rw [← Finset.prod_mul_prod_compl ω (fun e => (1 + Real.exp (-2 * K e)) / 2), ← Finset.prod_mul_prod_compl ω]
    have h1 : (∏ e ∈ ω, if e ∈ ω then (1 - Real.exp (-2 * K e)) * (if σ (a e) = σ (b e) then (1 : ℝ) else 0) else 1 - (1 - Real.exp (-2 * K e)))
        = (∏ e ∈ ω, (1 + Real.exp (-2 * K e)) / 2) * ((∏ e ∈ ω, (1 + ((σ (a e) : ℤ) : ℝ) * ((σ (b e) : ℤ) : ℝ))) * ∏ e ∈ ω, th K e) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e he => ?_
      rw [if_pos he, ht e]
      have p := Real.exp_pos (-2 * K e)
      have p' : (1 + Real.exp (-2 * K e)) ≠ 0 := by positivity
      rcases Int.units_eq_one_or (σ (a e)) with q | q <;> rcases Int.units_eq_one_or (σ (b e)) with r | r <;> simp [q, r] <;> field_simp <;> ring
    have h2 : (∏ e ∈ ωᶜ, if e ∈ ω then (1 - Real.exp (-2 * K e)) * (if σ (a e) = σ (b e) then (1 : ℝ) else 0) else 1 - (1 - Real.exp (-2 * K e)))
        = (∏ e ∈ ωᶜ, (1 + Real.exp (-2 * K e)) / 2) * ∏ e ∈ ωᶜ, (1 - th K e) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e he => ?_
      rw [if_neg (Finset.mem_compl.mp he), ht e]
      have p := Real.exp_pos (-2 * K e)
      field_simp; ring
    rw [h1, h2]; ring
  unfold clusterWeight loopsAndCoins closedLoops
  simp only [key]
  rw [← Finset.mul_sum]; congr 1
  rw [← Finset.sum_mul]
  have h3 : ∀ η ∈ ω.powerset, (∑ σ : V → ℤˣ, ∏ e ∈ η, (((σ (a e) : ℤ) : ℝ) * ((σ (b e) : ℤ) : ℝ))) * ((∏ e ∈ η, th K e) * (∏ e ∈ ω \ η, th K e) * ∏ e ∈ ωᶜ, (1 - th K e))
      = (∑ σ : V → ℤˣ, ∏ e ∈ η, (((σ (a e) : ℤ) : ℝ) * ((σ (b e) : ℤ) : ℝ))) * ((∏ e ∈ ω, th K e) * ∏ e ∈ ωᶜ, (1 - th K e)) := by
    intro η hη
    rw [mul_comm (∏ e ∈ η, th K e), Finset.prod_sdiff (Finset.mem_powerset.mp hη)]
  rw [Finset.sum_congr rfl h3, ← Finset.sum_mul, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_one_add]
end Graph
end Twin
#print axioms Twin.zeros_pairs
#print axioms Twin.zeros_quadruples
#print axioms Twin.no_early_zero
#print axioms Twin.some_early_zero
#print axioms Twin.loops_and_coins
