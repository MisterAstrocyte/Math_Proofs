import Mathlib.Analysis.Complex.Polynomial.Basic

/-
  The finite-size correction of the Ising model, for Lean 4 with Mathlib (checked with version 4.33.0 of both). 27 December 2026.

  THE THEOREMS   (networks with atoms V and bonds E, a spin 1 or -1 on every atom, strength K e ≥ 0 on every bond)
    `Magnet.signs_lower`          Signs on the bonds never make the partition function larger.
    `Magnet.lift_le`              The partition function of a double cover of a network is at most the square of the partition function Z of the network.
    `Magnet.lift_W_le`            The same with the square of the total magnetization in front: on a double cover the sum over all states of
                                  (total magnetization)² · weight is at most 2 Z times the same sum on the network.
    `Magnet.box_double`           If all sides of a periodic box are doubled, the new partition function is at most the 2^d-th power of the old one.
    `Magnet.box_chi`              Then the fluctuation of the magnetization per atom grows at most by the factor (old Z)^(2^d) / (new Z).
    `Magnet.perAtom_double`       If all sides of a periodic box are doubled, the free energy per atom does not grow.
    `Magnet.correction_nonneg`    For the boxes l, 2 l, 4 l, … it falls to a limit f, and every one of these boxes has  ln Z ≥ (number of atoms) · f.
    `Magnet.critical_sum`         If the fluctuation of the magnetization per atom grows at least like 2^k along these boxes, the first n corrections
                                  ln Z - (number of atoms) · f  add up to at least  n · ln 2 / (2^d - 1),  up to a constant.
    `Magnet.critical_correction`  So under this condition the corrections do not tend to zero.

  At the critical point of the Ising model the condition holds. This follows from theorems of B. Simon and E. H. Lieb (1980), which are not proved here.

  WHAT A READER HAS TO CHECK: the definitions `Net`, `sp`, `Z`, `lift`, `ring`, `box`, `mag`, `W`, `chi`, `atoms`, `perAtom`, `grow`, `corr` and the statements
  of these theorems. `box [L, L, L]` is the cube of L³ atoms with joined sides. For L = 2 two neighbours are joined by two bonds.

  The inequality for covers is a special case of a theorem of N. Ruozzi (2012). It also follows, like the one with the magnetization, from an identity of
  Y. Watanabe (arXiv:2612.02542, 2 December 2026). The proof here is a different, short one.
  There is no `sorry`. The last lines print the axioms: only propext, Classical.choice and Quot.sound. Made with Claude, an AI model by Anthropic.
-/

namespace Magnet
open Finset

/-- A network: atoms `V`, bonds `E`, and the two ends `a e`, `b e` of every bond. -/
structure Net where
  V : Type
  E : Type
  [fV : Fintype V]
  [dV : DecidableEq V]
  [fE : Fintype E]
  [dE : DecidableEq E]
  a : E → V
  b : E → V
attribute [instance] Net.fV Net.dV Net.fE Net.dE

/-- a spin as a real number, 1 or -1 -/
def sp (x : ℤˣ) : ℝ := ((x : ℤ) : ℝ)
@[simp] theorem sp_one : sp 1 = 1 := by simp [sp]
@[simp] theorem sp_neg_one : sp (-1) = -1 := by simp [sp]
@[simp] theorem sp_mul (x y : ℤˣ) : sp (x * y) = sp x * sp y := by simp [sp]
theorem sp_cases (x : ℤˣ) : sp x = 1 ∨ sp x = -1 := by rcases Int.units_eq_one_or x with h | h <;> simp [h]
theorem sp_sq (x : ℤˣ) : sp x * sp x = 1 := by rcases sp_cases x with h | h <;> simp [h]
theorem sp_abs (x : ℤˣ) : |sp x| = 1 := by rcases sp_cases x with h | h <;> simp [h]

/-- the partition function: the sum over all states `σ` of the product of `exp (K e * σ * σ')` over all bonds -/
noncomputable def Z (N : Net) (K : N.E → ℝ) : ℝ := ∑ σ : N.V → ℤˣ, ∏ e, Real.exp (K e * (sp (σ (N.a e)) * sp (σ (N.b e))))

theorem Z_pos (N : Net) (K : N.E → ℝ) : 0 < Z N K :=
  Finset.sum_pos (fun _ _ => Finset.prod_pos fun _ _ => Real.exp_pos _) Finset.univ_nonempty

set_option linter.unusedSectionVars false
/-! ### Signs on the bonds lower the partition function -/
section Signs
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (a b : E → V)

/-- a product of spins, summed over all states, is never negative -/
theorem char_nonneg (χ : (V → ℤˣ) → ℝ) (hm : ∀ σ ρ, χ (σ * ρ) = χ σ * χ ρ) : 0 ≤ ∑ σ, χ σ := by
  have hL : (∑ σ, χ σ) * (∑ σ, χ σ) = (Fintype.card (V → ℤˣ) : ℝ) * ∑ σ, χ σ := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    have : ∀ ρ ∈ (Finset.univ : Finset (V → ℤˣ)), ∑ σ, χ σ * χ ρ = ∑ σ, χ σ := by
      intro ρ _
      rw [← Equiv.sum_comp (Equiv.mulRight ρ) χ]
      exact Finset.sum_congr rfl fun σ _ => (hm σ ρ).symm
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hc : (0 : ℝ) < (Fintype.card (V → ℤˣ) : ℝ) := by exact_mod_cast Fintype.card_pos
  by_contra h
  push Not at h
  nlinarith [mul_pos_of_neg_of_neg h h]

theorem sinh_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have := Real.exp_le_exp.2 (show -x ≤ x by linarith)
  linarith

theorem exp_sign (J : ℝ) (x : ℝ) (hx : x = 1 ∨ x = -1) : Real.exp (J * x) = Real.cosh J + x * Real.sinh J := by
  rcases hx with h | h
  · subst h; rw [mul_one, one_mul, Real.cosh_add_sinh]
  · subst h; rw [mul_neg, mul_one, neg_one_mul, ← sub_eq_add_neg, Real.cosh_sub_sinh]

/-- Signs on the bonds lower the sum over all states, also with a product of spins `w` in front. -/
theorem signs_lower_char (w : (V → ℤˣ) → ℝ) (hw : ∀ σ ρ, w (σ * ρ) = w σ * w ρ) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (η : E → ℤˣ) :
    ∑ σ : V → ℤˣ, w σ * ∏ e, Real.exp (J e * (sp (η e) * (sp (σ (a e)) * sp (σ (b e))))) ≤
    ∑ σ : V → ℤˣ, w σ * ∏ e, Real.exp (J e * (sp (σ (a e)) * sp (σ (b e)))) := by
  have key : ∀ ζ : E → ℤˣ, ∑ σ : V → ℤˣ, w σ * ∏ e, Real.exp (J e * (sp (ζ e) * (sp (σ (a e)) * sp (σ (b e))))) =
      ∑ t ∈ (Finset.univ : Finset E).powerset, (∏ e ∈ t, Real.cosh (J e)) * (∏ e ∈ univ \ t, sp (ζ e) * Real.sinh (J e)) *
        ∑ σ : V → ℤˣ, w σ * ∏ e ∈ univ \ t, (sp (σ (a e)) * sp (σ (b e))) := by
    intro ζ
    have h1 : ∀ σ : V → ℤˣ, w σ * ∏ e, Real.exp (J e * (sp (ζ e) * (sp (σ (a e)) * sp (σ (b e))))) =
        ∑ t ∈ (Finset.univ : Finset E).powerset, (∏ e ∈ t, Real.cosh (J e)) * (∏ e ∈ univ \ t, sp (ζ e) * Real.sinh (J e)) *
          (w σ * ∏ e ∈ univ \ t, (sp (σ (a e)) * sp (σ (b e)))) := by
      intro σ
      have : ∀ e ∈ (Finset.univ : Finset E), Real.exp (J e * (sp (ζ e) * (sp (σ (a e)) * sp (σ (b e))))) =
          Real.cosh (J e) + sp (ζ e) * Real.sinh (J e) * (sp (σ (a e)) * sp (σ (b e))) := by
        intro e _
        rw [exp_sign]
        · ring
        · rw [← sp_mul, ← sp_mul]; exact sp_cases _
      rw [Finset.prod_congr rfl this, Finset.prod_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.prod_mul_distrib]
      ring
    rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
  have h1 := key η
  have h2 := key 1
  simp only [Pi.one_apply, sp_one, one_mul] at h2
  rw [h1, h2]
  refine Finset.sum_le_sum fun t _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (char_nonneg _ fun σ ρ => ?_)
  · refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun e _ => (Real.cosh_pos _).le)
    refine (le_abs_self _).trans ?_
    rw [Finset.abs_prod]
    refine le_of_eq (Finset.prod_congr rfl fun e _ => ?_)
    rw [abs_mul, sp_abs, one_mul, abs_of_nonneg (sinh_nonneg (hJ e))]
  · rw [hw, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun e _ => by simp only [Pi.mul_apply, sp_mul]; ring

theorem signs_lower (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (η : E → ℤˣ) :
    ∑ σ : V → ℤˣ, ∏ e, Real.exp (J e * (sp (η e) * (sp (σ (a e)) * sp (σ (b e))))) ≤
    ∑ σ : V → ℤˣ, ∏ e, Real.exp (J e * (sp (σ (a e)) * sp (σ (b e)))) := by
  simpa using signs_lower_char a b (fun _ => 1) (fun _ _ => (one_mul 1).symm) J hJ η

/-- The same with the square of a weighted sum of the spins in front; the weights `c v` must not be negative. -/
theorem signs_lower_square (c : V → ℝ) (hc : ∀ v, 0 ≤ c v) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (η : E → ℤˣ) :
    ∑ σ : V → ℤˣ, (∑ v, c v * sp (σ v)) ^ 2 * ∏ e, Real.exp (J e * (sp (η e) * (sp (σ (a e)) * sp (σ (b e))))) ≤
    ∑ σ : V → ℤˣ, (∑ v, c v * sp (σ v)) ^ 2 * ∏ e, Real.exp (J e * (sp (σ (a e)) * sp (σ (b e)))) := by
  have key : ∀ F : (V → ℤˣ) → ℝ, ∑ σ : V → ℤˣ, (∑ v, c v * sp (σ v)) ^ 2 * F σ =
      ∑ x, ∑ y, c x * c y * ∑ σ : V → ℤˣ, (sp (σ x) * sp (σ y)) * F σ := by
    intro F
    have h1 : ∀ σ : V → ℤˣ, (∑ v, c v * sp (σ v)) ^ 2 * F σ = ∑ x, ∑ y, c x * c y * ((sp (σ x) * sp (σ y)) * F σ) := by
      intro σ
      rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
  rw [key, key]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hc x) (hc y))
  exact signs_lower_char a b (fun σ => sp (σ x) * sp (σ y)) (fun σ ρ => by simp only [Pi.mul_apply, sp_mul]; ring) J hJ η
end Signs

/-! ### Double covers -/
/-- The double cover of a network: two sheets, numbered 1 and -1. A bond with `ε e = -1` goes over to the other sheet. -/
def lift (N : Net) (ε : N.E → ℤˣ) : Net where
  V := N.V × ℤˣ
  E := N.E × ℤˣ
  a := fun e => (N.a e.1, e.2)
  b := fun e => (N.b e.1, ε e.1 * e.2)

theorem prod_units (F : ℤˣ → ℝ) : ∏ s : ℤˣ, F s = F 1 * F (-1) := by
  rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.prod_insert (by decide), Finset.prod_singleton]

/-- a state of both sheets: the spins `σ` of sheet 1, and `α`, which says where the two sheets agree -/
def sheets (V : Type) : (V → ℤˣ) × (V → ℤˣ) ≃ (V × ℤˣ → ℤˣ) where
  toFun p := fun x => if x.2 = 1 then p.2 x.1 else p.1 x.1 * p.2 x.1
  invFun g := (fun v => g (v, -1) * g (v, 1), fun v => g (v, 1))
  left_inv p := by
    ext v <;> simp [mul_assoc]
  right_inv g := by
    funext x
    obtain ⟨v, s⟩ := x
    rcases Int.units_eq_one_or s with h | h
    · subst h; simp
    · subst h; simp [mul_assoc]

/-- one bond of the double cover, in the variables `α` (do the sheets agree?) and `σ` -/
theorem bond (k : ℝ) (e x y u v : ℤˣ) :
    k * (sp (if (1 : ℤˣ) = 1 then u else x * u) * sp (if e * 1 = 1 then v else y * v)) +
      k * (sp (if (-1 : ℤˣ) = 1 then u else x * u) * sp (if e * -1 = 1 then v else y * v)) =
    k * (1 + sp x * sp y) * (sp (if e = 1 then 1 else x) * (sp u * sp v)) := by
  rcases Int.units_eq_one_or e with h | h <;> subst h
  · simp; ring
  · have hx := sp_sq x
    simp
    linear_combination (- (k * sp y * sp u * sp v)) * hx

theorem Z_lift (N : Net) (ε : N.E → ℤˣ) (K : N.E → ℝ) : Z (lift N ε) (fun e => K e.1) =
    ∑ α : N.V → ℤˣ, ∑ σ : N.V → ℤˣ, ∏ e, Real.exp (K e * (1 + sp (α (N.a e)) * sp (α (N.b e))) *
      (sp (if ε e = 1 then 1 else α (N.a e)) * (sp (σ (N.a e)) * sp (σ (N.b e))))) := by
  rw [← Fintype.sum_prod_type']
  refine (Equiv.sum_comp (sheets N.V) (fun g : N.V × ℤˣ → ℤˣ => ∏ e : N.E × ℤˣ, Real.exp (K e.1 * (sp (g (N.a e.1, e.2)) * sp (g (N.b e.1, ε e.1 * e.2)))))).symm.trans ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [prod_units, ← Real.exp_add]
  congr 1
  exact bond (K e) (ε e) (p.1 (N.a e)) (p.1 (N.b e)) (p.2 (N.a e)) (p.2 (N.b e))

theorem Z_sq (N : Net) (K : N.E → ℝ) : Z N K ^ 2 =
    ∑ α : N.V → ℤˣ, ∑ σ : N.V → ℤˣ, ∏ e, Real.exp (K e * (1 + sp (α (N.a e)) * sp (α (N.b e))) * (sp (σ (N.a e)) * sp (σ (N.b e)))) := by
  unfold Z
  rw [sq, Finset.sum_mul_sum, Finset.sum_comm (s := (Finset.univ : Finset (N.V → ℤˣ))) (t := (Finset.univ : Finset (N.V → ℤˣ)))
    (f := fun α σ => ∏ e, Real.exp (K e * (1 + sp (α (N.a e)) * sp (α (N.b e))) * (sp (σ (N.a e)) * sp (σ (N.b e)))))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulRight σ)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← Real.exp_add]
  congr 1
  simp only [Equiv.coe_mulRight, Pi.mul_apply, sp_mul]
  ring

/-- **The partition function of a double cover is at most the square of the partition function.** -/
theorem lift_le (N : Net) (ε : N.E → ℤˣ) (K : N.E → ℝ) (hK : ∀ e, 0 ≤ K e) : Z (lift N ε) (fun e => K e.1) ≤ Z N K ^ 2 := by
  rw [Z_lift, Z_sq]
  refine Finset.sum_le_sum fun α _ => signs_lower N.a N.b _ (fun e => mul_nonneg (hK e) ?_) _
  rw [← sp_mul]
  rcases sp_cases (α (N.a e) * α (N.b e)) with h | h <;> rw [h] <;> norm_num

/-! ### The magnetization on a double cover -/
/-- the total magnetization of a state: the sum of all spins -/
def mag {V : Type} [Fintype V] (σ : V → ℤˣ) : ℝ := ∑ v, sp (σ v)

/-- the sum over all states of the square of the total magnetization times the weight of the state; divided by `Z` it is the mean of `mag ^ 2` -/
noncomputable def W (N : Net) (K : N.E → ℝ) : ℝ := ∑ σ : N.V → ℤˣ, mag σ ^ 2 * ∏ e, Real.exp (K e * (sp (σ (N.a e)) * sp (σ (N.b e))))

theorem W_nonneg (N : Net) (K : N.E → ℝ) : 0 ≤ W N K :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)

/-- the mean of the total magnetization is zero -/
theorem mag_mean (N : Net) (K : N.E → ℝ) : ∑ σ : N.V → ℤˣ, mag σ * ∏ e, Real.exp (K e * (sp (σ (N.a e)) * sp (σ (N.b e)))) = 0 := by
  have h : ∑ σ : N.V → ℤˣ, mag σ * ∏ e, Real.exp (K e * (sp (σ (N.a e)) * sp (σ (N.b e)))) =
      ∑ σ : N.V → ℤˣ, -(mag σ * ∏ e, Real.exp (K e * (sp (σ (N.a e)) * sp (σ (N.b e))))) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft (-1 : N.V → ℤˣ))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [mag, sp]
  rw [Finset.sum_neg_distrib] at h
  linarith

theorem W_lift (N : Net) (ε : N.E → ℤˣ) (K : N.E → ℝ) : W (lift N ε) (fun e => K e.1) =
    ∑ α : N.V → ℤˣ, ∑ σ : N.V → ℤˣ, (∑ v, (1 + sp (α v)) * sp (σ v)) ^ 2 * ∏ e, Real.exp (K e * (1 + sp (α (N.a e)) * sp (α (N.b e))) *
      (sp (if ε e = 1 then 1 else α (N.a e)) * (sp (σ (N.a e)) * sp (σ (N.b e))))) := by
  rw [← Fintype.sum_prod_type']
  refine (Equiv.sum_comp (sheets N.V) (fun g : N.V × ℤˣ → ℤˣ => mag g ^ 2 * ∏ e : N.E × ℤˣ, Real.exp (K e.1 * (sp (g (N.a e.1, e.2)) * sp (g (N.b e.1, ε e.1 * e.2)))))).symm.trans ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  · congr 1
    unfold mag
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [sheets]
    ring
  · rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [prod_units, ← Real.exp_add]
    congr 1
    exact bond (K e) (ε e) (p.1 (N.a e)) (p.1 (N.b e)) (p.2 (N.a e)) (p.2 (N.b e))

/-- two separate copies: the squares of the two magnetizations add up -/
theorem W_two (N : Net) (K : N.E → ℝ) : 2 * Z N K * W N K =
    ∑ α : N.V → ℤˣ, ∑ σ : N.V → ℤˣ, (∑ v, (1 + sp (α v)) * sp (σ v)) ^ 2 *
      ∏ e, Real.exp (K e * (1 + sp (α (N.a e)) * sp (α (N.b e))) * (sp (σ (N.a e)) * sp (σ (N.b e)))) := by
  set P : (N.V → ℤˣ) → ℝ := fun σ => ∏ e, Real.exp (K e * (sp (σ (N.a e)) * sp (σ (N.b e)))) with hP
  have h0 : ∑ σ, mag σ * P σ = 0 := mag_mean N K
  have h1 : ∑ α : N.V → ℤˣ, ∑ σ : N.V → ℤˣ, (∑ v, (1 + sp (α v)) * sp (σ v)) ^ 2 *
      ∏ e, Real.exp (K e * (1 + sp (α (N.a e)) * sp (α (N.b e))) * (sp (σ (N.a e)) * sp (σ (N.b e)))) =
      ∑ σ : N.V → ℤˣ, ∑ τ : N.V → ℤˣ, (mag σ + mag τ) ^ 2 * (P σ * P τ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Equiv.sum_comp (Equiv.mulRight σ)]
    refine Finset.sum_congr rfl fun α _ => ?_
    congr 1
    · congr 1
      unfold mag
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      have := sp_sq (σ v)
      simp only [Equiv.coe_mulRight, Pi.mul_apply, sp_mul]
      linear_combination (sp (α v)) * this
    · simp only [hP]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ => ?_
      rw [← Real.exp_add]
      congr 1
      simp only [Equiv.coe_mulRight, Pi.mul_apply, sp_mul]
      have h1 := sp_sq (σ (N.a e))
      have h2 := sp_sq (σ (N.b e))
      linear_combination (K e * sp (α (N.a e)) * sp (α (N.b e)) * (sp (σ (N.b e)) * sp (σ (N.b e)))) * h1 +
        (K e * sp (α (N.a e)) * sp (α (N.b e))) * h2
  have h2 : ∀ σ τ, (mag σ + mag τ) ^ 2 * (P σ * P τ) = (mag σ ^ 2 * P σ) * P τ + P σ * (mag τ ^ 2 * P τ) + 2 * ((mag σ * P σ) * (mag τ * P τ)) := by
    intro σ τ; ring
  rw [h1]
  simp only [h2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [h0]
  show 2 * (∑ σ, P σ) * (∑ σ, mag σ ^ 2 * P σ) = _
  ring

/-- **The magnetization on a double cover.** With `Z' = Z (lift N ε)` this says: the mean of `mag ^ 2` per atom on the double cover is at most
    `Z ^ 2 / Z'` times the mean of `mag ^ 2` per atom on the network. -/
theorem lift_W_le (N : Net) (ε : N.E → ℤˣ) (K : N.E → ℝ) (hK : ∀ e, 0 ≤ K e) : W (lift N ε) (fun e => K e.1) ≤ 2 * Z N K * W N K := by
  rw [W_lift, W_two]
  refine Finset.sum_le_sum fun α _ => signs_lower_square N.a N.b (fun v => 1 + sp (α v)) (fun v => ?_) _ (fun e => mul_nonneg (hK e) ?_) _
  · rcases sp_cases (α v) with h | h <;> rw [h] <;> norm_num
  · rw [← sp_mul]
    rcases sp_cases (α (N.a e) * α (N.b e)) with h | h <;> rw [h] <;> norm_num

/-! ### Rings of layers and periodic boxes -/
/-- two networks that differ only in the names of atoms and bonds -/
structure Iso (N M : Net) where
  eV : N.V ≃ M.V
  eE : N.E ≃ M.E
  ha : ∀ e, eV (N.a e) = M.a (eE e)
  hb : ∀ e, eV (N.b e) = M.b (eE e)

theorem Z_iso {N M : Net} (i : Iso N M) (K : M.E → ℝ) : Z N (fun e => K (i.eE e)) = Z M K := by
  unfold Z
  rw [← Equiv.sum_comp (Equiv.arrowCongr i.eV (Equiv.refl ℤˣ))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.prod_comp i.eE]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp [← i.ha, ← i.hb]

/-- `N'` is a double cover of `N` -/
def Covers (N' N : Net) : Prop := ∃ ε : N.E → ℤˣ, Nonempty (Iso N' (lift N ε))

/-- the partition function with the same strength `K` for every bond -/
noncomputable def Zc (N : Net) (K : ℝ) : ℝ := Z N fun _ => K

theorem Zc_pos (N : Net) (K : ℝ) : 0 < Zc N K := Z_pos _ _

theorem Zc_cover {N' N : Net} (h : Covers N' N) (K : ℝ) (hK : 0 ≤ K) : Zc N' K ≤ Zc N K ^ 2 := by
  obtain ⟨ε, ⟨i⟩⟩ := h
  exact (Z_iso i (fun _ => K)).trans_le (lift_le N ε (fun _ => K) fun _ => hK)

theorem W_iso {N M : Net} (i : Iso N M) (K : M.E → ℝ) : W N (fun e => K (i.eE e)) = W M K := by
  unfold W
  rw [← Equiv.sum_comp (Equiv.arrowCongr i.eV (Equiv.refl ℤˣ))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  · congr 1
    unfold mag
    rw [← Equiv.sum_comp i.eV]
    exact Finset.sum_congr rfl fun v _ => by simp
  · rw [← Equiv.prod_comp i.eE]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp [← i.ha, ← i.hb]

/-- the number of atoms -/
def atoms (N : Net) : ℝ := (Fintype.card N.V : ℕ)

theorem atoms_cover {N' N : Net} (h : Covers N' N) : atoms N' = 2 * atoms N := by
  obtain ⟨ε, ⟨i⟩⟩ := h
  have h1 : Fintype.card N'.V = Fintype.card (N.V × ℤˣ) := Fintype.card_congr i.eV
  unfold atoms
  rw [h1, Fintype.card_prod, show Fintype.card ℤˣ = 2 from rfl]
  push_cast
  ring

/-- the fluctuation of the magnetization per atom: the mean of `mag ^ 2`, divided by the number of atoms -/
noncomputable def chi (N : Net) (K : ℝ) : ℝ := W N (fun _ => K) / (Zc N K * atoms N)

theorem chi_nonneg (N : Net) (K : ℝ) : 0 ≤ chi N K :=
  div_nonneg (W_nonneg _ _) (mul_nonneg (Z_pos _ _).le (Nat.cast_nonneg _))

/-- **The fluctuation per atom on a double cover** is at most `Z ^ 2 / Z'` times the fluctuation per atom on the network. -/
theorem chi_cover {N' N : Net} (h : Covers N' N) (K : ℝ) (hK : 0 ≤ K) : Zc N' K * chi N' K ≤ Zc N K ^ 2 * chi N K := by
  have hW : W N' (fun _ => K) ≤ 2 * Zc N K * W N (fun _ => K) := by
    obtain ⟨ε, ⟨i⟩⟩ := h
    exact (W_iso i (fun _ => K)).trans_le (lift_W_le N ε (fun _ => K) fun _ => hK)
  have h1 : 0 < Zc N' K := Z_pos _ _
  have h2 : 0 < Zc N K := Z_pos _ _
  unfold chi
  rw [atoms_cover h]
  rcases (Nat.cast_nonneg (Fintype.card N.V) : (0 : ℝ) ≤ _).eq_or_lt with h0 | h0
  · have : atoms N = 0 := h0.symm
    simp [this]
  · have h3 : 0 < atoms N := h0
    have e1 : Zc N' K * (W N' (fun _ => K) / (Zc N' K * (2 * atoms N))) = W N' (fun _ => K) / (2 * atoms N) := by field_simp
    have e2 : Zc N K ^ 2 * (W N (fun _ => K) / (Zc N K * atoms N)) = 2 * Zc N K * W N (fun _ => K) / (2 * atoms N) := by field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right hW (by positivity)

/-- the next one of `n` layers in a ring -/
def next {n : ℕ} (i : Fin n) : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩

/-- `n` copies of the network `N`, one behind the other in a ring; every atom is joined to the same atom of the next copy -/
def ring (N : Net) (n : ℕ) : Net where
  V := N.V × Fin n
  E := (N.E × Fin n) ⊕ (N.V × Fin n)
  a := Sum.elim (fun e => (N.a e.1, e.2)) fun v => v
  b := Sum.elim (fun e => (N.b e.1, e.2)) fun v => (v.1, next v.2)

/-- `2 n` layers are two sheets of `n` layers -/
def halves (n : ℕ) : Fin (2 * n) ≃ Fin n × ℤˣ where
  toFun j := (⟨j.1 % n, Nat.mod_lt _ (by have := j.2; omega)⟩, if j.1 < n then 1 else -1)
  invFun x := if x.2 = 1 then ⟨x.1.1, by have := x.1.2; omega⟩ else ⟨x.1.1 + n, by have := x.1.2; omega⟩
  left_inv j := by
    obtain ⟨j, hj⟩ := j
    by_cases h : j < n
    · simp [h, Nat.mod_eq_of_lt h]
    · have h1 : j % n = j - n := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      simp [h, h1]; omega
  right_inv x := by
    obtain ⟨⟨i, hi⟩, s⟩ := x
    rcases Int.units_eq_one_or s with h | h <;> subst h
    · simp [hi, Nat.mod_eq_of_lt hi]
    · simp [Nat.mod_eq_of_lt hi]

theorem halves_next (n : ℕ) (j : Fin (2 * n)) :
    halves n (next j) = (next (halves n j).1, (if (halves n j).1.1 + 1 = n then -1 else 1) * (halves n j).2) := by
  obtain ⟨j, hj⟩ := j
  have hn : 0 < n := by omega
  simp only [halves, next, Equiv.coe_fn_mk]
  by_cases h : j < n
  · have e1 : j % n = j := Nat.mod_eq_of_lt h
    have e2 : (j + 1) % (2 * n) = j + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [e1, e2, h, if_true]
    by_cases h' : j + 1 = n
    · simp [h']
    · have : j + 1 < n := by omega
      simp [h', this]
  · have e1 : j % n = j - n := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [e1, h, if_false]
    by_cases h' : j + 1 = 2 * n
    · have e2 : (j + 1) % (2 * n) = 0 := by rw [h', Nat.mod_self]
      have e3 : j - n + 1 = n := by omega
      simp [e2, e3, hn]
    · have e2 : (j + 1) % (2 * n) = j + 1 := Nat.mod_eq_of_lt (by omega)
      have e3 : ¬ (j - n + 1 = n) := by omega
      have e4 : ¬ (j + 1 < n) := by omega
      have e5 : (j + 1) % n = (j - n + 1) % n := by
        rw [Nat.mod_eq_sub_mod (by omega)]; congr 1; omega
      simp [e2, e3, e4, e5]

/-- a ring of `2 n` layers is a double cover of a ring of `n` layers -/
theorem ring_double (N : Net) (n : ℕ) : Covers (ring N (2 * n)) (ring N n) := by
  refine ⟨Sum.elim (fun _ => 1) fun v => if v.2.1 + 1 = n then -1 else 1, ⟨?_⟩⟩
  refine
    { eV := (Equiv.prodCongr (Equiv.refl _) (halves n)).trans (Equiv.prodAssoc _ _ _).symm
      eE := (Equiv.sumCongr ((Equiv.prodCongr (Equiv.refl _) (halves n)).trans (Equiv.prodAssoc _ _ _).symm)
        ((Equiv.prodCongr (Equiv.refl _) (halves n)).trans (Equiv.prodAssoc _ _ _).symm)).trans (Equiv.sumProdDistrib _ _ _).symm
      ha := ?_
      hb := ?_ }
  · rintro (⟨e, j⟩ | ⟨v, j⟩) <;> rfl
  · rintro (⟨e, j⟩ | ⟨v, j⟩)
    · show ((N.b e, (halves n j).1), (halves n j).2) = ((N.b e, (halves n j).1), 1 * (halves n j).2)
      rw [one_mul]
    · show ((v, (halves n (next j)).1), (halves n (next j)).2) =
        ((v, next (halves n j).1), (if (halves n j).1.1 + 1 = n then -1 else 1) * (halves n j).2)
      rw [halves_next]

/-- a double cover of one layer gives a double cover of the ring -/
theorem ring_covers {N' N : Net} (h : Covers N' N) (n : ℕ) : Covers (ring N' n) (ring N n) := by
  obtain ⟨ε, ⟨i⟩⟩ := h
  let sw : ∀ A : Type, (A × ℤˣ) × Fin n ≃ (A × Fin n) × ℤˣ := fun A =>
    { toFun := fun x => ((x.1.1, x.2), x.1.2), invFun := fun x => ((x.1.1, x.2), x.1.2), left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  refine ⟨Sum.elim (fun e => ε e.1) fun _ => 1, ⟨?_⟩⟩
  refine
    { eV := (Equiv.prodCongr i.eV (Equiv.refl _)).trans (sw _)
      eE := (Equiv.sumCongr ((Equiv.prodCongr i.eE (Equiv.refl _)).trans (sw _)) ((Equiv.prodCongr i.eV (Equiv.refl _)).trans (sw _))).trans
        (Equiv.sumProdDistrib _ _ _).symm
      ha := ?_
      hb := ?_ }
  · rintro (⟨e, j⟩ | ⟨v, j⟩)
    · have := i.ha e
      show (((i.eV (N'.a e)).1, j), (i.eV (N'.a e)).2) = _
      rw [this]; rfl
    · rfl
  · rintro (⟨e, j⟩ | ⟨v, j⟩)
    · have := i.hb e
      show (((i.eV (N'.b e)).1, j), (i.eV (N'.b e)).2) = _
      rw [this]; rfl
    · show (((i.eV v).1, next j), (i.eV v).2) = (((i.eV v).1, next j), 1 * (i.eV v).2)
      rw [one_mul]

/-- one atom without bonds -/
def atom : Net where
  V := Unit
  E := Empty
  a := Empty.elim
  b := Empty.elim

/-- the periodic box with the sides in the list `l`; `box [L, L, L]` is the cube of `L³` atoms with joined sides -/
def box : List ℕ → Net
  | [] => atom
  | n :: l => ring (box l) n

theorem box_atoms (l : List ℕ) : Fintype.card (box l).V = l.prod := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    show Fintype.card ((box l).V × Fin n) = _
    rw [Fintype.card_prod, ih, Fintype.card_fin, List.prod_cons, mul_comm]

/-- `k` double covers, one after the other -/
def Tower : ℕ → Net → Net → Prop
  | 0, N', N => N' = N
  | k + 1, N', N => ∃ M, Covers N' M ∧ Tower k M N

theorem tower_ring {k : ℕ} {N' N : Net} (h : Tower k N' N) (n : ℕ) : Tower k (ring N' n) (ring N n) := by
  induction k generalizing N' with
  | zero => cases h; rfl
  | succ k ih => obtain ⟨M, h1, h2⟩ := h; exact ⟨ring M n, ring_covers h1 n, ih h2⟩

theorem tower_box (l : List ℕ) : Tower l.length (box (l.map (2 * ·))) (box l) := by
  induction l with
  | nil => rfl
  | cons n l ih => exact ⟨ring (box (l.map (2 * ·))) n, ring_double _ n, tower_ring ih n⟩

theorem Zc_tower {k : ℕ} {N' N : Net} (h : Tower k N' N) (K : ℝ) (hK : 0 ≤ K) : Zc N' K ≤ Zc N K ^ 2 ^ k := by
  induction k generalizing N' with
  | zero => cases h; simp
  | succ k ih =>
    obtain ⟨M, h1, h2⟩ := h
    refine (Zc_cover h1 K hK).trans ?_
    rw [pow_succ 2 k, pow_mul]
    exact pow_le_pow_left₀ (Z_pos _ _).le (ih h2) 2

/-- **Doubling all sides of a periodic box**: the new partition function is at most the `2^d`-th power of the old one. -/
theorem box_double (l : List ℕ) (K : ℝ) (hK : 0 ≤ K) : Zc (box (l.map (2 * ·))) K ≤ Zc (box l) K ^ 2 ^ l.length := Zc_tower (tower_box l) K hK

theorem chi_tower {k : ℕ} {N' N : Net} (h : Tower k N' N) (K : ℝ) (hK : 0 ≤ K) : Zc N' K * chi N' K ≤ Zc N K ^ 2 ^ k * chi N K := by
  induction k generalizing N' with
  | zero => cases h; simp
  | succ k ih =>
    obtain ⟨M, h1, h2⟩ := h
    have hM : 0 < Zc M K := Z_pos _ _
    calc Zc N' K * chi N' K ≤ Zc M K ^ 2 * chi M K := chi_cover h1 K hK
      _ = Zc M K * (Zc M K * chi M K) := by ring
      _ ≤ Zc N K ^ 2 ^ k * (Zc N K ^ 2 ^ k * chi N K) :=
          mul_le_mul (Zc_tower h2 K hK) (ih h2) (mul_nonneg hM.le (chi_nonneg _ _)) (pow_nonneg (Z_pos _ _).le _)
      _ = Zc N K ^ 2 ^ (k + 1) * chi N K := by rw [pow_succ 2 k]; ring

/-- **Doubling all sides of a periodic box**: the fluctuation of the magnetization per atom grows at most by the factor `Z ^ (2 ^ d) / Z'`. -/
theorem box_chi (l : List ℕ) (K : ℝ) (hK : 0 ≤ K) :
    Zc (box (l.map (2 * ·))) K * chi (box (l.map (2 * ·))) K ≤ Zc (box l) K ^ 2 ^ l.length * chi (box l) K := chi_tower (tower_box l) K hK

/-! ### The free energy per atom -/
theorem prod_double (l : List ℕ) : (l.map (2 * ·)).prod = 2 ^ l.length * l.prod := by
  induction l with
  | nil => simp
  | cons n l ih => simp only [List.map_cons, List.prod_cons, List.length_cons, ih]; ring

/-- the logarithm of the partition function, divided by the number of atoms -/
noncomputable def perAtom (l : List ℕ) (K : ℝ) : ℝ := Real.log (Zc (box l) K) / l.prod

/-- **If all sides of a periodic box are doubled, the free energy per atom does not grow.** -/
theorem perAtom_double (l : List ℕ) (hl : ∀ n ∈ l, 0 < n) (K : ℝ) (hK : 0 ≤ K) : perAtom (l.map (2 * ·)) K ≤ perAtom l K := by
  have hp : (0 : ℝ) < l.prod := by exact_mod_cast List.prod_pos hl
  have h2 : (0 : ℝ) < 2 ^ l.length := by positivity
  have h := Real.log_le_log (Z_pos _ _) (box_double l K hK)
  rw [Real.log_pow] at h
  have hc : (((l.map (2 * ·)).prod : ℕ) : ℝ) = 2 ^ l.length * (l.prod : ℝ) := by rw [prod_double, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hd : ((2 ^ l.length : ℕ) : ℝ) = 2 ^ l.length := by rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [hd] at h
  unfold perAtom
  rw [hc, div_le_div_iff₀ (mul_pos h2 hp) hp]
  calc Real.log (Zc (box (l.map (2 * ·))) K) * (l.prod : ℝ) ≤ (2 ^ l.length * Real.log (Zc (box l) K)) * (l.prod : ℝ) :=
        mul_le_mul_of_nonneg_right h hp.le
    _ = Real.log (Zc (box l) K) * (2 ^ l.length * (l.prod : ℝ)) := by ring

theorem Zc_ge_one (N : Net) (K : ℝ) (hK : 0 ≤ K) : 1 ≤ Zc N K := by
  have h : ∏ e : N.E, Real.exp (K * (sp ((1 : N.V → ℤˣ) (N.a e)) * sp ((1 : N.V → ℤˣ) (N.b e)))) ≤ Zc N K :=
    Finset.single_le_sum (f := fun σ : N.V → ℤˣ => ∏ e : N.E, Real.exp (K * (sp (σ (N.a e)) * sp (σ (N.b e)))))
      (fun σ _ => Finset.prod_nonneg fun e _ => (Real.exp_pos _).le) (Finset.mem_univ 1)
  refine le_trans ?_ h
  rw [← Finset.prod_const_one (s := (Finset.univ : Finset N.E))]
  refine Finset.prod_le_prod (fun _ _ => zero_le_one) fun e _ => ?_
  simpa using Real.one_le_exp hK

/-- the box whose sides are `2 ^ k` times as long -/
def grow (l : List ℕ) : ℕ → List ℕ
  | 0 => l
  | k + 1 => (grow l k).map (2 * ·)

theorem grow_pos (l : List ℕ) (hl : ∀ n ∈ l, 0 < n) (k : ℕ) : ∀ n ∈ grow l k, 0 < n := by
  induction k with
  | zero => exact hl
  | succ k ih =>
    intro n hn
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hn
    have := ih m hm
    show 0 < 2 * m
    omega

/-- **The correction of a finite periodic box is never negative.** For the boxes `l`, `2 l`, `4 l`, … the free energy per atom falls to a limit `f`,
    and every one of these boxes has `ln Z ≥ (number of atoms) · f`. -/
theorem correction_nonneg (l : List ℕ) (hl : ∀ n ∈ l, 0 < n) (K : ℝ) (hK : 0 ≤ K) :
    ∃ f : ℝ, Filter.Tendsto (fun k => perAtom (grow l k) K) Filter.atTop (nhds f) ∧
      ∀ k, ((Fintype.card (box (grow l k)).V : ℕ) : ℝ) * f ≤ Real.log (Zc (box (grow l k)) K) := by
  have hanti : Antitone fun k => perAtom (grow l k) K := antitone_nat_of_succ_le fun k => perAtom_double _ (grow_pos l hl k) K hK
  have hbdd : BddBelow (Set.range fun k => perAtom (grow l k) K) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact div_nonneg (Real.log_nonneg (Zc_ge_one _ K hK)) (Nat.cast_nonneg _)
  refine ⟨_, tendsto_atTop_ciInf hanti hbdd, fun k => ?_⟩
  have hp : (0 : ℝ) < (grow l k).prod := by exact_mod_cast List.prod_pos (grow_pos l hl k)
  have h := ciInf_le hbdd k
  rw [box_atoms]
  calc ((grow l k).prod : ℝ) * (⨅ i, perAtom (grow l i) K) ≤ (grow l k).prod * perAtom (grow l k) K := mul_le_mul_of_nonneg_left h hp.le
    _ = _ := by unfold perAtom; field_simp

/-! ### What this says about the critical point -/
/-- the correction of the box `2 ^ k l`: `ln Z` minus the number of atoms times `f` -/
noncomputable def corr (f : ℝ) (l : List ℕ) (K : ℝ) (k : ℕ) : ℝ := Real.log (Zc (box (grow l k)) K) - atoms (box (grow l k)) * f

theorem grow_length (l : List ℕ) (k : ℕ) : (grow l k).length = l.length := by
  induction k with
  | zero => rfl
  | succ k ih => show ((grow l k).map (2 * ·)).length = _; rw [List.length_map, ih]

theorem atoms_grow (l : List ℕ) (k : ℕ) : atoms (box (grow l (k + 1))) = 2 ^ l.length * atoms (box (grow l k)) := by
  unfold atoms
  rw [box_atoms, box_atoms]
  show ((((grow l k).map (2 * ·)).prod : ℕ) : ℝ) = _
  rw [prod_double, grow_length, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- one doubling: the logarithm of the fluctuation grows at most by `2 ^ d` times the old correction minus the new one -/
theorem chi_step (l : List ℕ) (K : ℝ) (hK : 0 ≤ K) (f : ℝ) (hpos : ∀ k, 0 < chi (box (grow l k)) K) (k : ℕ) :
    Real.log (chi (box (grow l (k + 1))) K) - Real.log (chi (box (grow l k)) K) ≤ 2 ^ l.length * corr f l K k - corr f l K (k + 1) := by
  have h := box_chi (grow l k) K hK
  have h' := Real.log_le_log (mul_pos (Zc_pos _ _) (hpos (k + 1))) h
  have e1 : Real.log (Zc (box (grow l (k + 1))) K * chi (box (grow l (k + 1))) K) =
      Real.log (Zc (box (grow l (k + 1))) K) + Real.log (chi (box (grow l (k + 1))) K) := Real.log_mul (Zc_pos _ _).ne' (hpos (k + 1)).ne'
  have e2 : Real.log (Zc (box (grow l k)) K ^ 2 ^ (grow l k).length * chi (box (grow l k)) K) =
      2 ^ l.length * Real.log (Zc (box (grow l k)) K) + Real.log (chi (box (grow l k)) K) := by
    rw [Real.log_mul (pow_pos (Zc_pos _ _) _).ne' (hpos k).ne', Real.log_pow, grow_length, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : Real.log (Zc (box (grow l (k + 1))) K) + Real.log (chi (box (grow l (k + 1))) K) ≤
      2 ^ l.length * Real.log (Zc (box (grow l k)) K) + Real.log (chi (box (grow l k)) K) := by rw [← e1, ← e2]; exact h'
  unfold corr
  rw [atoms_grow]
  linarith

/-- **The correction does not die out where the magnetization fluctuates more and more.** Let the corrections of the boxes `2 ^ k l` be nonnegative (that is
    `correction_nonneg`), and let the fluctuation of the magnetization per atom grow at least like `c 2 ^ k`, as it does at the critical point.
    Then the sum of the first `n` corrections is at least `n ln 2 / (2 ^ d - 1)`, up to a constant. -/
theorem critical_sum (l : List ℕ) (K : ℝ) (hK : 0 ≤ K) (f : ℝ) (hD : ∀ k, 0 ≤ corr f l K k) (c : ℝ) (hc : 0 < c)
    (hchi : ∀ k, c * 2 ^ k ≤ chi (box (grow l k)) K) (n : ℕ) :
    n * Real.log 2 - (Real.log (chi (box l) K) - Real.log c + corr f l K 0) ≤ (2 ^ l.length - 1) * ∑ k ∈ Finset.range n, corr f l K k := by
  have hpos : ∀ k, 0 < chi (box (grow l k)) K := fun k => lt_of_lt_of_le (by positivity) (hchi k)
  have h1 : ∀ n, Real.log (chi (box (grow l n)) K) - Real.log (chi (box l) K) ≤
      (2 ^ l.length - 1) * ∑ k ∈ Finset.range n, corr f l K k + corr f l K 0 - corr f l K n := by
    intro n
    induction n with
    | zero => simp [grow]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := chi_step l K hK f hpos n
      linarith
  have h2 : n * Real.log 2 + Real.log c ≤ Real.log (chi (box (grow l n)) K) := by
    have := Real.log_le_log (by positivity) (hchi n)
    rw [Real.log_mul hc.ne' (by positivity), Real.log_pow] at this
    linarith
  have h3 := h1 n
  have h4 := hD n
  linarith

/-- So under the same conditions the corrections do not tend to zero. -/
theorem critical_not_zero (l : List ℕ) (hl : l ≠ []) (K : ℝ) (hK : 0 ≤ K) (f : ℝ) (hD : ∀ k, 0 ≤ corr f l K k) (c : ℝ) (hc : 0 < c)
    (hchi : ∀ k, c * 2 ^ k ≤ chi (box (grow l k)) K) : ¬ Filter.Tendsto (corr f l K) Filter.atTop (nhds 0) := by
  intro h
  have hd : (1 : ℝ) ≤ 2 ^ l.length - 1 := by
    have h1 : 1 ≤ l.length := List.length_pos_iff.2 hl
    have h2 : (2 : ℝ) ^ 1 ≤ 2 ^ l.length := pow_le_pow_right₀ (by norm_num) h1
    linarith
  set A : ℝ := 2 ^ l.length - 1 with hA
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA0 : 0 < A := by linarith
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds (show (0 : ℝ) < Real.log 2 / (2 * A) by positivity)))
  have key : ∀ j, A * ∑ k ∈ Finset.range (m + j), corr f l K k ≤ A * ∑ k ∈ Finset.range m, corr f l K k + j * (Real.log 2 / 2) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, Finset.sum_range_succ, mul_add]
      have h1 := (hm (m + j) (by omega)).le
      have h2 : A * corr f l K (m + j) ≤ Real.log 2 / 2 := by
        calc A * corr f l K (m + j) ≤ A * (Real.log 2 / (2 * A)) := mul_le_mul_of_nonneg_left h1 hA0.le
          _ = Real.log 2 / 2 := by field_simp
      push_cast
      linarith
  obtain ⟨j, hj⟩ := exists_nat_gt ((A * ∑ k ∈ Finset.range m, corr f l K k + (Real.log (chi (box l) K) - Real.log c + corr f l K 0)) / (Real.log 2 / 2))
  rw [div_lt_iff₀ (by positivity)] at hj
  have h1 := critical_sum l K hK f hD c hc hchi (m + j)
  have h2 := key j
  have h3 : (0 : ℝ) ≤ m * Real.log 2 := by positivity
  push_cast at h1
  nlinarith

/-- **The correction does not vanish at the critical point.** For the boxes `l`, `2 l`, `4 l`, … the free energy per atom falls to a limit `f`, and the corrections
    `ln Z - (number of atoms) · f` are never negative. If the fluctuation of the magnetization per atom grows at least like `2 ^ k`, they do not tend to zero. -/
theorem critical_correction (l : List ℕ) (hne : l ≠ []) (hl : ∀ n ∈ l, 0 < n) (K : ℝ) (hK : 0 ≤ K) :
    ∃ f : ℝ, Filter.Tendsto (fun k => perAtom (grow l k) K) Filter.atTop (nhds f) ∧ (∀ k, 0 ≤ corr f l K k) ∧
      ((∃ c > 0, ∀ k, c * 2 ^ k ≤ chi (box (grow l k)) K) → ¬ Filter.Tendsto (corr f l K) Filter.atTop (nhds 0)) := by
  obtain ⟨f, h1, h2⟩ := correction_nonneg l hl K hK
  have h3 : ∀ k, 0 ≤ corr f l K k := fun k => sub_nonneg.2 (h2 k)
  exact ⟨f, h1, h3, fun ⟨c, hc, h⟩ => critical_not_zero l hne K hK f h3 c hc h⟩

end Magnet

#print axioms Magnet.signs_lower
#print axioms Magnet.lift_le
#print axioms Magnet.lift_W_le
#print axioms Magnet.box_double
#print axioms Magnet.box_chi
#print axioms Magnet.perAtom_double
#print axioms Magnet.correction_nonneg
#print axioms Magnet.critical_sum
#print axioms Magnet.critical_correction
