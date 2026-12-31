import Covering
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Complex.Basic

/-
  Walls in the Ising model, for Lean 4 with Mathlib (checked with version 4.33.0 of both). 27 December 2026. This file needs Covering.lean.

  THE THEOREMS   (networks with atoms V and bonds E, a spin 1 or -1 on every atom, strength K e ≥ 0 on every bond; a sign ε e on every bond)
    Z N K                                   the partition function of the network N
    Z N (signed N ε K)                      the same with the strengths ε e * K e: the signs force a wall
    lift N ε                                the double cover of N; a bond with the sign -1 goes over to the other sheet
    signed (lift N ε) (oneWall N ε) K       the double cover with a wall: of the two copies of a bond with the sign -1, one has the strength -K e

    `Magnet.cover_wall_le`      (double cover with a wall) ≤ Z · Z_wall
    `Magnet.wall_le_cover`      Z · Z_wall ≤ (double cover)
    `Magnet.cover_le_squares`   2 · (double cover) ≤ Z ^ 2 + Z_wall ^ 2
    `Magnet.ring_wall`, `Magnet.ring_two_walls`, `Magnet.ring_squares`   the same for a ring of n copies of any network N and the ring of 2 n copies.
                                For N = box l these are periodic boxes, without a wall (Zc) and with a wall (Za).
    `Magnet.ring_chi`           The fluctuation of the magnetization per atom grows at most by the factor Z / Z_wall if the ring is doubled.
    `Magnet.two_levels`         If the sums of the L-th and of the 2 L-th powers of finitely many numbers u ≥ 0, one of them 1, are near 2,
                                then exactly one more of these numbers has an L-th power near 1.
    `Magnet.two_levels_unique`  There is only one such number if the errors are smaller than 1 / 5.
    `Magnet.wall_rate`, `Magnet.wall_rate_down`   The number of walls per layer in an endless tube is at most (1 - u) / (4 r ^ 2) for each of the two kinds of walls.
    `Magnet.cover_any_wall_le`  `cover_wall_le` for every choice of the copy that gets the strength -K e.
    `Magnet.rings_any`          The three inequalities for rings whose layers have any strengths ≥ 0 of their own, inside a layer and between neighbouring layers.

  WHAT A READER HAS TO CHECK: the definitions `signed`, `oneWall`, `seam`, `Za`, those of Covering.lean, and the statements of these theorems.

  S. Xu proved the inequality of `wall_le_cover` before us (preprint of 24 December 2026, doi:10.5281/zenodo.25602305), with another proof.
  There is no `sorry`. The last lines print the axioms: only propext, Classical.choice and Quot.sound. Made with Claude, an AI model by Anthropic.
-/

namespace Magnet
open Finset

/-- the strengths of the bonds with a sign in front; a box whose closing bonds have the sign -1 must contain a wall -/
def signed (N : Net) (ε : N.E → ℤˣ) (K : N.E → ℝ) : N.E → ℝ := fun e => sp (ε e) * K e

/-! ### Signs on the bonds: every term of the expansion changes by a sign -/
section Signs
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (a b : E → V)

theorem expand (J : E → ℝ) (ζ : E → ℤˣ) :
    ∑ σ : V → ℤˣ, ∏ e, Real.exp (J e * (sp (ζ e) * (sp (σ (a e)) * sp (σ (b e))))) =
      ∑ t ∈ (Finset.univ : Finset E).powerset, (∏ e ∈ univ \ t, sp (ζ e)) *
        (((∏ e ∈ t, Real.cosh (J e)) * ∏ e ∈ univ \ t, Real.sinh (J e)) * ∑ σ : V → ℤˣ, ∏ e ∈ univ \ t, (sp (σ (a e)) * sp (σ (b e)))) := by
  have h1 : ∀ σ : V → ℤˣ, ∏ e, Real.exp (J e * (sp (ζ e) * (sp (σ (a e)) * sp (σ (b e))))) =
      ∑ t ∈ (Finset.univ : Finset E).powerset, ((∏ e ∈ univ \ t, sp (ζ e)) * ((∏ e ∈ t, Real.cosh (J e)) * ∏ e ∈ univ \ t, Real.sinh (J e))) *
        ∏ e ∈ univ \ t, (sp (σ (a e)) * sp (σ (b e))) := by
    intro σ
    have : ∀ e ∈ (Finset.univ : Finset E), Real.exp (J e * (sp (ζ e) * (sp (σ (a e)) * sp (σ (b e))))) =
        Real.cosh (J e) + sp (ζ e) * Real.sinh (J e) * (sp (σ (a e)) * sp (σ (b e))) := by
      intro e _
      rw [exp_sign]
      · ring
      · rw [← sp_mul, ← sp_mul]; exact sp_cases _
    rw [Finset.prod_congr rfl this, Finset.prod_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum]
  ring

/-- Two families of signs: the two sums with one family each are together at most the sum without signs plus the sum with both. -/
theorem two_signs (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (η ζ : E → ℤˣ) :
    ∑ σ : V → ℤˣ, ∏ e, Real.exp (J e * (sp (η e) * (sp (σ (a e)) * sp (σ (b e))))) +
      ∑ σ : V → ℤˣ, ∏ e, Real.exp (J e * (sp (ζ e) * (sp (σ (a e)) * sp (σ (b e))))) ≤
    ∑ σ : V → ℤˣ, ∏ e, Real.exp (J e * (sp (σ (a e)) * sp (σ (b e)))) +
      ∑ σ : V → ℤˣ, ∏ e, Real.exp (J e * (sp (η e * ζ e) * (sp (σ (a e)) * sp (σ (b e))))) := by
  have h0 := expand a b J 1
  simp only [Pi.one_apply, sp_one, one_mul, Finset.prod_const_one] at h0
  rw [expand a b J η, expand a b J ζ, h0, expand a b J fun e => η e * ζ e, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  have hc : 0 ≤ ((∏ e ∈ t, Real.cosh (J e)) * ∏ e ∈ univ \ t, Real.sinh (J e)) * ∑ σ : V → ℤˣ, ∏ e ∈ univ \ t, (sp (σ (a e)) * sp (σ (b e))) := by
    refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun e _ => (Real.cosh_pos _).le) (Finset.prod_nonneg fun e _ => sinh_nonneg (hJ e))) (char_nonneg _ fun σ ρ => ?_)
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e _ => by simp only [Pi.mul_apply, sp_mul]; ring
  have hs : ∀ ξ : E → ℤˣ, (∏ e ∈ univ \ t, sp (ξ e)) = 1 ∨ (∏ e ∈ univ \ t, sp (ξ e)) = -1 := by
    intro ξ
    refine Finset.prod_induction _ (fun x : ℝ => x = 1 ∨ x = -1) ?_ (Or.inl rfl) fun e _ => sp_cases _
    rintro x y (hx | hx) (hy | hy) <;> simp [hx, hy]
  have hm : (∏ e ∈ univ \ t, sp (η e * ζ e)) = (∏ e ∈ univ \ t, sp (η e)) * ∏ e ∈ univ \ t, sp (ζ e) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e _ => sp_mul _ _
  rw [hm]
  rcases hs η with h | h <;> rcases hs ζ with h' | h' <;> rw [h, h'] <;> linarith
end Signs

/-! ### The double cover and the wall -/
/-- **The upper bound**: twice the partition function of a double cover is at most the sum of the squares of the partition functions without and with a wall. -/
theorem cover_le_squares (N : Net) (ε : N.E → ℤˣ) (K : N.E → ℝ) (hK : ∀ e, 0 ≤ K e) :
    2 * Z (lift N ε) (fun e => K e.1) ≤ Z N K ^ 2 + Z N (signed N ε K) ^ 2 := by
  have h1 := Z_lift N ε K
  have h2 : Z (lift N ε) (fun e => K e.1) = ∑ α : N.V → ℤˣ, ∑ σ : N.V → ℤˣ, ∏ e, Real.exp (K e * (1 + sp (α (N.a e)) * sp (α (N.b e))) *
      (sp (if ε e = 1 then 1 else -α (N.a e)) * (sp (σ (N.a e)) * sp (σ (N.b e))))) := by
    rw [h1, ← Equiv.sum_comp (Equiv.neg (N.V → ℤˣ))]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun e _ => ?_
    have hn : ∀ x : ℤˣ, sp (-x) = - sp x := fun x => by simp [sp]
    simp only [Equiv.neg_apply, Pi.neg_apply, hn]
    ring_nf
  have h3 : Z N (signed N ε K) ^ 2 = ∑ α : N.V → ℤˣ, ∑ σ : N.V → ℤˣ, ∏ e, Real.exp (K e * (1 + sp (α (N.a e)) * sp (α (N.b e))) *
      (sp ((if ε e = 1 then 1 else α (N.a e)) * (if ε e = 1 then 1 else -α (N.a e))) * (sp (σ (N.a e)) * sp (σ (N.b e))))) := by
    rw [Z_sq]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun e _ => ?_
    have : sp ((if ε e = 1 then 1 else α (N.a e)) * (if ε e = 1 then 1 else -α (N.a e))) = sp (ε e) := by
      rcases Int.units_eq_one_or (ε e) with h | h
      · simp [h]
      · rw [h, if_neg (by decide), if_neg (by decide)]
        rcases Int.units_eq_one_or (α (N.a e)) with h' | h' <;> rw [h'] <;> simp
    rw [this]
    congr 1
    unfold signed
    ring
  rw [two_mul]
  nth_rewrite 1 [h1]
  rw [h2, Z_sq, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ => two_signs N.a N.b _ (fun e => mul_nonneg (hK e) ?_) _ _
  rw [← sp_mul]
  rcases sp_cases (α (N.a e) * α (N.b e)) with h | h <;> rw [h] <;> norm_num

/-- the product of the partition functions without and with a wall, in the variables `σ` and `α` (do the two copies agree?) -/
theorem Z_mul_wall (N : Net) (ε : N.E → ℤˣ) (K : N.E → ℝ) : Z N K * Z N (signed N ε K) =
    ∑ α : N.V → ℤˣ, ∑ σ : N.V → ℤˣ, ∏ e, Real.exp (K e * (1 + sp (ε e) * (sp (α (N.a e)) * sp (α (N.b e)))) * (sp (σ (N.a e)) * sp (σ (N.b e)))) := by
  unfold Z
  rw [Finset.sum_mul_sum, Finset.sum_comm (s := (Finset.univ : Finset (N.V → ℤˣ))) (t := (Finset.univ : Finset (N.V → ℤˣ)))
    (f := fun α σ => ∏ e, Real.exp (K e * (1 + sp (ε e) * (sp (α (N.a e)) * sp (α (N.b e)))) * (sp (σ (N.a e)) * sp (σ (N.b e)))))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulRight σ)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← Real.exp_add]
  congr 1
  unfold signed
  simp only [Equiv.coe_mulRight, Pi.mul_apply, sp_mul]
  have h1 := sp_sq (σ (N.a e))
  have h2 := sp_sq (σ (N.b e))
  ring

/-- the signs of the bonds of the double cover if it contains one wall: of the two copies of a bond that changes the sheet, the one that starts on sheet -1 has the sign -1 -/
def oneWall (N : Net) (ε : N.E → ℤˣ) : (lift N ε).E → ℤˣ := fun e => if ε e.1 = 1 then 1 else e.2

/-- **The first inequality**: the double cover with one wall has at most the partition function of the network without a wall times the one with a wall. -/
theorem cover_wall_le (N : Net) (ε : N.E → ℤˣ) (K : N.E → ℝ) (hK : ∀ e, 0 ≤ K e) :
    Z (lift N ε) (signed (lift N ε) (oneWall N ε) fun e => K e.1) ≤ Z N K * Z N (signed N ε K) := by
  have h1 : Z (lift N ε) (signed (lift N ε) (oneWall N ε) fun e => K e.1) =
      ∑ α : N.V → ℤˣ, ∑ σ : N.V → ℤˣ, ∏ e, Real.exp (K e * (1 + sp (ε e) * (sp (α (N.a e)) * sp (α (N.b e)))) *
        (sp (if ε e = 1 then 1 else α (N.b e)) * (sp (σ (N.a e)) * sp (σ (N.b e))))) := by
    rw [← Fintype.sum_prod_type']
    refine (Equiv.sum_comp (sheets N.V) (fun g : N.V × ℤˣ → ℤˣ => ∏ e : N.E × ℤˣ, Real.exp ((sp (if ε e.1 = 1 then 1 else e.2) * K e.1) * (sp (g (N.a e.1, e.2)) * sp (g (N.b e.1, ε e.1 * e.2)))))).symm.trans ?_
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [prod_units, ← Real.exp_add]
    congr 1
    have hy := sp_sq (p.1 (N.b e))
    rcases Int.units_eq_one_or (ε e) with h | h <;> simp only [h, sheets, Equiv.coe_fn_mk]
    · simp; ring
    · simp
      linear_combination (K e * sp (p.1 (N.a e)) * sp (p.2 (N.a e)) * sp (p.2 (N.b e))) * hy
  rw [h1, Z_mul_wall]
  refine Finset.sum_le_sum fun α _ => signs_lower N.a N.b _ (fun e => mul_nonneg (hK e) ?_) _
  rw [← sp_mul, ← sp_mul]
  rcases sp_cases (ε e * (α (N.a e) * α (N.b e))) with h | h <;> rw [h] <;> norm_num

/-! ### Two copies of a spin are one clock with four states -/
section Clock
open Complex

/-- the character `n ↦ i^n` of the four states -/
noncomputable def chr : AddChar (ZMod 4) ℂ where
  toFun n := I ^ n.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' m n := by
    rw [← pow_add, ZMod.val_add]
    conv_rhs => rw [← Nat.div_add_mod (m.val + n.val) 4, pow_add, pow_mul, I_pow_four, one_pow, one_mul]

theorem chr_apply (n : ZMod 4) : chr n = I ^ n.val := rfl

theorem chr_vals : chr 0 = 1 ∧ chr 1 = I ∧ chr 2 = -1 ∧ chr 3 = -I := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rw [chr_apply, show (1 : ZMod 4).val = 1 from rfl, pow_one]
  · rw [chr_apply, show (2 : ZMod 4).val = 2 from rfl, I_sq]
  · rw [chr_apply, show (3 : ZMod 4).val = 3 from rfl, I_pow_three]

theorem chr_norm (n : ZMod 4) : ‖chr n‖ = 1 := by
  rw [chr_apply, norm_pow, norm_I, one_pow]

theorem chr_sum {E : Type} [Fintype E] (f : E → ZMod 4) : chr (∑ e, f e) = ∏ e, chr (f e) := by
  classical
  have : ∀ s : Finset E, chr (∑ e ∈ s, f e) = ∏ e ∈ s, chr (f e) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]
  exact this _

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Every function `F e` is a sum of characters with coefficients that are not negative. Then the sum over all states is largest if nothing is shifted. -/
theorem shift_le (c : E → ZMod 4 → ℝ) (hc : ∀ e k, 0 ≤ c e k) (F : E → ZMod 4 → ℝ) (hF : ∀ e n, ((F e n : ℝ) : ℂ) = ∑ k, (c e k : ℂ) * chr (k * n))
    (L : E → (V → ZMod 4) →+ ZMod 4) (s : E → ZMod 4) :
    ∑ v : V → ZMod 4, ∏ e, F e (L e v - s e) ≤ ∑ v : V → ZMod 4, ∏ e, F e (L e v) := by
  classical
  -- the sum over the states of one product of characters is a number of states or zero
  let ch : (E → ZMod 4) → AddChar (V → ZMod 4) ℂ := fun p => chr.compAddMonoidHom (∑ e, (AddMonoidHom.mulLeft (p e)).comp (L e))
  let r : (E → ZMod 4) → ℝ := fun p => if ch p = 0 then (Fintype.card (V → ZMod 4) : ℝ) else 0
  have hr : ∀ p, 0 ≤ r p := fun p => by simp only [r]; split_ifs <;> positivity
  have hs : ∀ p, ∑ v, ch p v = (r p : ℂ) := fun p => by
    rw [AddChar.sum_eq_ite]; simp only [r]; split_ifs <;> simp
  have hch : ∀ p v, ch p v = ∏ e, chr (p e * L e v) := fun p v => by
    simp only [ch, AddChar.compAddMonoidHom_apply, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft]
    exact chr_sum _
  have key : ∀ s : E → ZMod 4, ((∑ v : V → ZMod 4, ∏ e, F e (L e v - s e) : ℝ) : ℂ) =
      ∑ p : E → ZMod 4, ((∏ e, c e (p e) : ℝ) : ℂ) * (r p : ℂ) * ∏ e, chr (-(p e * s e)) := by
    intro s
    push_cast
    have h1 : ∀ v : V → ZMod 4, ∏ e, ((F e (L e v - s e) : ℝ) : ℂ) = ∑ p : E → ZMod 4, (∏ e, (c e (p e) : ℂ)) * (∏ e, chr (-(p e * s e))) * ch p v := by
      intro v
      rw [Finset.prod_congr rfl fun e _ => hF e _, Finset.prod_univ_sum, Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hch, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ => ?_
      rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring
    rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.mul_sum, hs]
    ring
  have h0 := key 0
  simp only [Pi.zero_apply, sub_zero, mul_zero, neg_zero, AddChar.map_zero_eq_one, Finset.prod_const_one, mul_one] at h0
  have h2 := congrArg Complex.re (key s)
  have h3 := congrArg Complex.re h0
  rw [Complex.ofReal_re, Complex.re_sum] at h2 h3
  rw [h2, h3]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
  have hn : ‖∏ e, chr (-(p e * s e))‖ = 1 := by
    rw [norm_prod]; exact Finset.prod_eq_one fun e _ => chr_norm _
  have hre := (Complex.re_le_norm (∏ e, chr (-(p e * s e)))).trans hn.le
  exact mul_le_of_le_one_right (mul_nonneg (Finset.prod_nonneg fun e _ => hc e _) (hr p)) hre
/-- the real part of `i^n` -/
def re4 (n : ZMod 4) : ℤ := if n = 0 then 1 else if n = 2 then -1 else 0
/-- the spin of the first copy in the state `n` of the clock -/
def up (n : ZMod 4) : ℤˣ := if n = 0 ∨ n = 1 then 1 else -1
/-- the spin of the second copy -/
def dn (n : ZMod 4) : ℤˣ := if n = 0 ∨ n = 3 then 1 else -1

theorem same (m n : ZMod 4) : (up m : ℤ) * up n + dn m * dn n = 2 * re4 (m - n) := by revert m n; decide
theorem cross (m n : ZMod 4) : (up m : ℤ) * dn n + dn m * up n = 2 * re4 (m + n) := by revert m n; decide
theorem differ (m n : ZMod 4) : (up m : ℤ) * up n - dn m * dn n = 2 * re4 (m + n - 1) := by revert m n; decide

/-- two spins are one state of the clock -/
def four : ZMod 4 ≃ ℤˣ × ℤˣ where
  toFun n := (up n, dn n)
  invFun p := if p.1 = 1 then (if p.2 = 1 then 0 else 1) else (if p.2 = 1 then 3 else 2)
  left_inv := by decide
  right_inv := by decide

def pairs (V : Type) : (V → ZMod 4) ≃ (V → ℤˣ) × (V → ℤˣ) where
  toFun v := (fun x => up (v x), fun x => dn (v x))
  invFun p := fun x => four.symm (p.1 x, p.2 x)
  left_inv v := funext fun x => four.left_inv (v x)
  right_inv p := Prod.ext (funext fun x => congrArg Prod.fst (four.right_inv (p.1 x, p.2 x))) (funext fun x => congrArg Prod.snd (four.right_inv (p.1 x, p.2 x)))

def both (V : Type) : (V → ZMod 4) ≃ (V × ℤˣ → ℤˣ) where
  toFun v := fun x => if x.2 = 1 then up (v x.1) else dn (v x.1)
  invFun g := fun x => four.symm (g (x, 1), g (x, -1))
  left_inv v := funext fun x => by
    show four.symm (if (1 : ℤˣ) = 1 then up (v x) else dn (v x), if (-1 : ℤˣ) = 1 then up (v x) else dn (v x)) = v x
    rw [if_pos rfl, if_neg (by decide)]
    exact four.left_inv (v x)
  right_inv g := by
    funext x
    obtain ⟨x, s⟩ := x
    rcases Int.units_eq_one_or s with h | h <;> subst h
    · show (if (1 : ℤˣ) = 1 then up (four.symm (g (x, 1), g (x, -1))) else dn (four.symm (g (x, 1), g (x, -1)))) = _
      rw [if_pos rfl]
      exact congrArg Prod.fst (four.right_inv (g (x, 1), g (x, -1)))
    · show (if (-1 : ℤˣ) = 1 then up (four.symm (g (x, 1), g (x, -1))) else dn (four.symm (g (x, 1), g (x, -1)))) = _
      rw [if_neg (by decide)]
      exact congrArg Prod.snd (four.right_inv (g (x, 1), g (x, -1)))

/-- the coefficients of a bond; none of them is negative -/
noncomputable def coef (x : ℝ) (k : ZMod 4) : ℝ := if k = 0 then Real.cosh x ^ 2 else if k = 2 then Real.sinh x ^ 2 else Real.sinh x * Real.cosh x

theorem coef_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ZMod 4) : 0 ≤ coef x k := by
  unfold coef
  split_ifs
  · positivity
  · positivity
  · exact mul_nonneg (sinh_nonneg hx) (Real.cosh_pos _).le

theorem clock_bond (x : ℝ) (n : ZMod 4) : ((Real.exp (x * (2 * (re4 n : ℝ))) : ℝ) : ℂ) = ∑ k, (coef x k : ℂ) * chr (k * n) := by
  obtain ⟨h0, h1, h2, h3⟩ := chr_vals
  have hs : ∀ f : ZMod 4 → ℂ, ∑ k, f k = f 0 + f 1 + f 2 + f 3 := fun f => Fin.sum_univ_four f
  have c0 : coef x 0 = Real.cosh x ^ 2 := by simp [coef]
  have c1 : coef x 1 = Real.sinh x * Real.cosh x := by rw [coef, if_neg (by decide), if_neg (by decide)]
  have c2 : coef x 2 = Real.sinh x ^ 2 := by rw [coef, if_neg (by decide), if_pos rfl]
  have c3 : coef x 3 = Real.sinh x * Real.cosh x := by rw [coef, if_neg (by decide), if_neg (by decide)]
  have e1 : Real.exp x = Real.cosh x + Real.sinh x := (Real.cosh_add_sinh x).symm
  have e2 : Real.exp (-x) = Real.cosh x - Real.sinh x := (Real.cosh_sub_sinh x).symm
  have e3 := Real.cosh_sq_sub_sinh_sq x
  have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by revert n; decide
  rw [hs, c0, c1, c2, c3]
  rcases hn with h | h | h | h <;> subst h
  · have : Real.exp (x * (2 * ((re4 0 : ℤ) : ℝ))) = Real.cosh x ^ 2 + Real.sinh x * Real.cosh x + Real.sinh x ^ 2 + Real.sinh x * Real.cosh x := by
      rw [show x * (2 * ((re4 0 : ℤ) : ℝ)) = x + x by simp [re4]; ring, Real.exp_add, e1]; ring
    rw [this]; simp only [mul_zero, h0]; push_cast; ring
  · have : Real.exp (x * (2 * ((re4 1 : ℤ) : ℝ))) = Real.cosh x ^ 2 - Real.sinh x ^ 2 := by
      rw [show re4 1 = 0 from rfl, e3]; simp
    rw [this, show (0 : ZMod 4) * 1 = 0 from rfl, show (1 : ZMod 4) * 1 = 1 from rfl, show (2 : ZMod 4) * 1 = 2 from rfl, show (3 : ZMod 4) * 1 = 3 from rfl, h0, h1, h2, h3]
    push_cast; ring
  · have : Real.exp (x * (2 * ((re4 2 : ℤ) : ℝ))) = Real.cosh x ^ 2 - Real.sinh x * Real.cosh x + Real.sinh x ^ 2 - Real.sinh x * Real.cosh x := by
      rw [show re4 2 = -1 from rfl, show x * (2 * (((-1 : ℤ)) : ℝ)) = -x + -x by push_cast; ring, Real.exp_add, e2]; ring
    rw [this, show (0 : ZMod 4) * 2 = 0 from rfl, show (1 : ZMod 4) * 2 = 2 from rfl, show (2 : ZMod 4) * 2 = 0 from rfl, show (3 : ZMod 4) * 2 = 2 from rfl, h0, h2]
    push_cast; ring
  · have : Real.exp (x * (2 * ((re4 3 : ℤ) : ℝ))) = Real.cosh x ^ 2 - Real.sinh x ^ 2 := by
      rw [show re4 3 = 0 from rfl, e3]; simp
    rw [this, show (0 : ZMod 4) * 3 = 0 from rfl, show (1 : ZMod 4) * 3 = 3 from rfl, show (2 : ZMod 4) * 3 = 2 from rfl, show (3 : ZMod 4) * 3 = 1 from rfl, h0, h1, h2, h3]
    push_cast; ring
end Clock

/-- **The middle inequality**: the partition function without a wall times the one with a wall is at most the partition function of the double cover. -/
theorem wall_le_cover (N : Net) (ε : N.E → ℤˣ) (K : N.E → ℝ) (hK : ∀ e, 0 ≤ K e) :
    Z N K * Z N (signed N ε K) ≤ Z (lift N ε) (fun e => K e.1) := by
  let L : N.E → (N.V → ZMod 4) →+ ZMod 4 := fun e =>
    if ε e = 1 then Pi.evalAddMonoidHom (fun _ => ZMod 4) (N.a e) - Pi.evalAddMonoidHom (fun _ => ZMod 4) (N.b e)
    else Pi.evalAddMonoidHom (fun _ => ZMod 4) (N.a e) + Pi.evalAddMonoidHom (fun _ => ZMod 4) (N.b e)
  let s : N.E → ZMod 4 := fun e => if ε e = 1 then 0 else 1
  let F : N.E → ZMod 4 → ℝ := fun e n => Real.exp (K e * (2 * (re4 n : ℝ)))
  have h1 : Z N K * Z N (signed N ε K) = ∑ v : N.V → ZMod 4, ∏ e, F e (L e v - s e) := by
    unfold Z
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← Equiv.sum_comp (pairs N.V)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [← Real.exp_add]
    show _ = Real.exp _
    congr 1
    rcases Int.units_eq_one_or (ε e) with h | h
    · have := same (v (N.a e)) (v (N.b e))
      have h2 : sp (up (v (N.a e))) * sp (up (v (N.b e))) + sp (dn (v (N.a e))) * sp (dn (v (N.b e))) = 2 * (re4 (v (N.a e) - v (N.b e)) : ℝ) := by
        unfold sp; exact_mod_cast this
      simp only [L, s, signed, h, pairs, Equiv.coe_fn_mk, if_true, sub_zero, AddMonoidHom.sub_apply, Pi.evalAddMonoidHom_apply, sp_one]
      rw [← h2]; ring
    · have := differ (v (N.a e)) (v (N.b e))
      have h2 : sp (up (v (N.a e))) * sp (up (v (N.b e))) - sp (dn (v (N.a e))) * sp (dn (v (N.b e))) = 2 * (re4 (v (N.a e) + v (N.b e) - 1) : ℝ) := by
        unfold sp; exact_mod_cast this
      have hne : ¬ ((-1 : ℤˣ) = 1) := by decide
      simp only [L, s, signed, h, pairs, Equiv.coe_fn_mk, if_neg hne, AddMonoidHom.add_apply, Pi.evalAddMonoidHom_apply, sp_neg_one]
      rw [← h2]; ring
  have h3 : Z (lift N ε) (fun e => K e.1) = ∑ v : N.V → ZMod 4, ∏ e, F e (L e v) := by
    refine (Equiv.sum_comp (both N.V) (fun g : N.V × ℤˣ → ℤˣ => ∏ e : N.E × ℤˣ, Real.exp (K e.1 * (sp (g (N.a e.1, e.2)) * sp (g (N.b e.1, ε e.1 * e.2)))))).symm.trans ?_
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [prod_units, ← Real.exp_add]
    show _ = Real.exp _
    congr 1
    have hne : ¬ ((-1 : ℤˣ) = 1) := by decide
    rcases Int.units_eq_one_or (ε e) with h | h
    · have := same (v (N.a e)) (v (N.b e))
      have h2 : sp (up (v (N.a e))) * sp (up (v (N.b e))) + sp (dn (v (N.a e))) * sp (dn (v (N.b e))) = 2 * (re4 (v (N.a e) - v (N.b e)) : ℝ) := by
        unfold sp; exact_mod_cast this
      simp only [L, h, both, Equiv.coe_fn_mk, if_true, one_mul, if_neg hne, AddMonoidHom.sub_apply, Pi.evalAddMonoidHom_apply]
      rw [← h2]; ring
    · have := cross (v (N.a e)) (v (N.b e))
      have h2 : sp (up (v (N.a e))) * sp (dn (v (N.b e))) + sp (dn (v (N.a e))) * sp (up (v (N.b e))) = 2 * (re4 (v (N.a e) + v (N.b e)) : ℝ) := by
        unfold sp; exact_mod_cast this
      simp only [L, h, both, Equiv.coe_fn_mk, if_true, mul_one, neg_mul_neg, if_neg hne, AddMonoidHom.add_apply, Pi.evalAddMonoidHom_apply]
      rw [← h2]; ring
  rw [h1, h3]
  exact shift_le (fun e => coef (K e)) (fun e k => coef_nonneg (hK e) k) F (fun e n => clock_bond (K e) n) L s

/-! ### Rings of layers and boxes with a wall -/
/-- the signs of the bonds of a ring of `n` layers with a wall: the bonds that close the ring have the sign -1 -/
def seam (N : Net) (n : ℕ) : (ring N n).E → ℤˣ := Sum.elim (fun _ => 1) fun v => if v.2.1 + 1 = n then -1 else 1

/-- the ring of `2 n` layers is the double cover of the ring of `n` layers that changes the sheet at the closing bonds -/
def ringIso (N : Net) (n : ℕ) : Iso (ring N (2 * n)) (lift (ring N n) (seam N n)) where
  eV := (Equiv.prodCongr (Equiv.refl _) (halves n)).trans (Equiv.prodAssoc _ _ _).symm
  eE := (Equiv.sumCongr ((Equiv.prodCongr (Equiv.refl _) (halves n)).trans (Equiv.prodAssoc _ _ _).symm)
    ((Equiv.prodCongr (Equiv.refl _) (halves n)).trans (Equiv.prodAssoc _ _ _).symm)).trans (Equiv.sumProdDistrib _ _ _).symm
  ha := by rintro (⟨e, j⟩ | ⟨v, j⟩) <;> rfl
  hb := by
    rintro (⟨e, j⟩ | ⟨v, j⟩)
    · show ((N.b e, (halves n j).1), (halves n j).2) = ((N.b e, (halves n j).1), 1 * (halves n j).2)
      rw [one_mul]
    · show ((v, (halves n (next j)).1), (halves n (next j)).2) =
        ((v, next (halves n j).1), (if (halves n j).1.1 + 1 = n then -1 else 1) * (halves n j).2)
      rw [halves_next]

/-- a ring of `n` copies of the network `N` with a wall: the partition function if the closing bonds have the strength `-K` -/
noncomputable def Za (N : Net) (n : ℕ) (K : ℝ) : ℝ := Z (ring N n) (signed (ring N n) (seam N n) fun _ => K)

theorem Za_pos (N : Net) (n : ℕ) (K : ℝ) : 0 < Za N n K := Z_pos _ _

theorem Zc_two (N : Net) (n : ℕ) (K : ℝ) : Zc (ring N (2 * n)) K = Z (lift (ring N n) (seam N n)) fun _ => K :=
  Z_iso (ringIso N n) fun _ => K

theorem Za_two (N : Net) (n : ℕ) (K : ℝ) :
    Za N (2 * n) K = Z (lift (ring N n) (seam N n)) (signed (lift (ring N n) (seam N n)) (oneWall (ring N n) (seam N n)) fun _ => K) := by
  rw [← Z_iso (ringIso N n)]
  unfold Za
  congr 1
  funext e
  unfold signed
  congr 2
  rcases e with ⟨e, j⟩ | ⟨v, j⟩
  · rfl
  · show (if j.1 + 1 = 2 * n then (-1 : ℤˣ) else 1) = if (if (halves n j).1.1 + 1 = n then (-1 : ℤˣ) else 1) = 1 then 1 else (halves n j).2
    obtain ⟨j, hj⟩ := j
    simp only [halves, Equiv.coe_fn_mk]
    by_cases h : j < n
    · have e1 : j % n = j := Nat.mod_eq_of_lt h
      have e2 : ¬ (j + 1 = 2 * n) := by omega
      simp only [e1, e2, h, if_true, if_false]
      split_ifs <;> rfl
    · have e1 : j % n = j - n := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [e1, h, if_false]
      by_cases h' : j + 1 = 2 * n
      · have e3 : j - n + 1 = n := by omega
        have e4 : ¬ ((-1 : ℤˣ) = 1) := by decide
        simp only [h', e3, if_true, e4, if_false]
      · have e3 : ¬ (j - n + 1 = n) := by omega
        simp only [h', e3, if_true, if_false]

/-- **Rings with a wall, first inequality.** A ring of `2 n` layers with a wall has at most the partition function of two rings of `n` layers, one with and one without a wall. -/
theorem ring_wall (N : Net) (n : ℕ) (K : ℝ) (hK : 0 ≤ K) : Za N (2 * n) K ≤ Zc (ring N n) K * Za N n K := by
  rw [Za_two]
  exact cover_wall_le (ring N n) (seam N n) (fun _ => K) fun _ => hK

/-- **Second inequality.** Two rings of `n` layers, one with and one without a wall, have together at most the partition function of the ring of `2 n` layers without a wall. -/
theorem ring_two_walls (N : Net) (n : ℕ) (K : ℝ) (hK : 0 ≤ K) : Zc (ring N n) K * Za N n K ≤ Zc (ring N (2 * n)) K := by
  rw [Zc_two]
  exact wall_le_cover (ring N n) (seam N n) (fun _ => K) fun _ => hK

/-- **Third inequality.** -/
theorem ring_squares (N : Net) (n : ℕ) (K : ℝ) (hK : 0 ≤ K) : 2 * Zc (ring N (2 * n)) K ≤ Zc (ring N n) K ^ 2 + Za N n K ^ 2 := by
  rw [Zc_two]
  exact cover_le_squares (ring N n) (seam N n) (fun _ => K) fun _ => hK

/-- the fluctuation of the magnetization per atom grows at most by the factor `Z / Z_wall` if the ring is doubled -/
theorem ring_chi (N : Net) (n : ℕ) (K : ℝ) (hK : 0 ≤ K) : Za N n K * chi (ring N (2 * n)) K ≤ Zc (ring N n) K * chi (ring N n) K := by
  have h1 := chi_cover (ring_double N n) K hK
  have h2 := ring_two_walls N n K hK
  have h3 : 0 < Zc (ring N n) K := Zc_pos _ _
  have h4 := mul_le_mul_of_nonneg_right h2 (chi_nonneg (ring N (2 * n)) K)
  refine le_of_mul_le_mul_left (?_ : Zc (ring N n) K * _ ≤ Zc (ring N n) K * _) h3
  calc Zc (ring N n) K * (Za N n K * chi (ring N (2 * n)) K) = Zc (ring N n) K * Za N n K * chi (ring N (2 * n)) K := by ring
    _ ≤ Zc (ring N (2 * n)) K * chi (ring N (2 * n)) K := h4
    _ ≤ Zc (ring N n) K ^ 2 * chi (ring N n) K := h1
    _ = Zc (ring N n) K * (Zc (ring N n) K * chi (ring N n) K) := by ring

/-! ### Two almost equal levels -/
/-- Numbers that are not negative, with a sum of at most `1 + δ` and squares that add up to at least `1 - δ`: one of them is at least `1 - 2 δ`,
    and all others together are at most `3 δ`. -/
theorem one_level {ι : Type} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) {δ : ℝ} (hd : δ < 1)
    (h1 : ∑ i ∈ s, x i ≤ 1 + δ) (h2 : 1 - δ ≤ ∑ i ∈ s, x i ^ 2) : ∃ i ∈ s, 1 - 2 * δ ≤ x i ∧ ∑ j ∈ s.erase i, x j ≤ 3 * δ := by
  have hne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at h2
    linarith
  obtain ⟨i, his, hi⟩ := Finset.exists_max_image s x hne
  have h3 : ∑ j ∈ s, x j ^ 2 ≤ x i * ∑ j ∈ s, x j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => by rw [sq]; exact mul_le_mul_of_nonneg_right (hi j hj) (hx j)
  have h4 : x i * ∑ j ∈ s, x j ≤ x i * (1 + δ) := mul_le_mul_of_nonneg_left h1 (hx i)
  have h7 : 0 ≤ ∑ j ∈ s, x j := Finset.sum_nonneg fun j _ => hx j
  have h5 : 1 - 2 * δ ≤ x i := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg δ, mul_lt_mul_of_pos_right h (show 0 < 1 + δ by nlinarith [hx i])]
  refine ⟨i, his, h5, ?_⟩
  have h6 := Finset.add_sum_erase s x his
  linarith

/-- **Two levels.** Let `u o = 1` and `u i ≥ 0` for finitely many levels. If the sums of the `L`-th and of the `2 L`-th powers differ from 2 by at most `δ`,
    then exactly one more level has an `L`-th power near 1: it is at least `1 - 2 δ`, and the `L`-th powers of all others together are at most `3 δ`. -/
theorem two_levels {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (o : ι) (ho : u o = 1) (L : ℕ) {δ : ℝ} (hd : δ < 1)
    (h1 : |∑ i, u i ^ L - 2| ≤ δ) (h2 : |∑ i, u i ^ (2 * L) - 2| ≤ δ) :
    ∃ i, i ≠ o ∧ 1 - 2 * δ ≤ u i ^ L ∧ ∑ j ∈ (univ.erase o).erase i, u j ^ L ≤ 3 * δ := by
  have e1 := Finset.add_sum_erase Finset.univ (fun i => u i ^ L) (Finset.mem_univ o)
  have e2 := Finset.add_sum_erase Finset.univ (fun i => u i ^ (2 * L)) (Finset.mem_univ o)
  simp only [ho, one_pow] at e1 e2
  rw [abs_le] at h1 h2
  have s2 : ∑ i ∈ univ.erase o, (u i ^ L) ^ 2 = ∑ i ∈ univ.erase o, u i ^ (2 * L) :=
    Finset.sum_congr rfl fun i _ => by rw [← pow_mul, mul_comm]
  obtain ⟨i, his, hi, hj⟩ := one_level (univ.erase o) (fun i => u i ^ L) (fun i => pow_nonneg (hu _) _) hd (by linarith) (by rw [s2]; linarith)
  exact ⟨i, (Finset.mem_erase.1 his).1, hi, hj⟩

/-! ### The number of walls -/
section Rate
variable {S : Type} [Fintype S]

theorem energy (W : S → S → ℝ) (hs : ∀ s t, W s t = W t s) (f k : S → ℝ) :
    ∑ s, ∑ t, W s t * ((f s - f t) * (k s - k t)) = 2 * ∑ s, f s * ((∑ t, W s t) * k s - ∑ t, W s t * k t) := by
  have h1 : ∑ s, ∑ t, W s t * (f t * k t) = ∑ s, ∑ t, W s t * (f s * k s) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by rw [hs]
  have h2 : ∑ s, ∑ t, W s t * (f t * k s) = ∑ s, ∑ t, W s t * (f s * k t) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by rw [hs]
  have h3 : ∀ s t, W s t * ((f s - f t) * (k s - k t)) = W s t * (f s * k s) - W s t * (f s * k t) - W s t * (f t * k s) + W s t * (f t * k t) := by
    intro s t; ring
  have h4 : ∀ s, f s * ((∑ t, W s t) * k s - ∑ t, W s t * k t) = ∑ t, W s t * (f s * k s) - ∑ t, W s t * (f s * k t) := by
    intro s
    rw [mul_sub, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun t _ => by ring
  simp only [h3, h4, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2]; ring

/-- the function that rises from 0 at `-r` to 1 at `r` -/
noncomputable def ramp (r x : ℝ) : ℝ := max (min 1 ((x / r + 1) / 2)) 0

theorem ramp_lip {r : ℝ} (hr : 0 < r) (x y : ℝ) : (ramp r x - ramp r y) ^ 2 ≤ (x - y) ^ 2 / (4 * r ^ 2) := by
  have h1 : |ramp r x - ramp r y| ≤ |(x / r + 1) / 2 - (y / r + 1) / 2| :=
    (abs_max_sub_max_le_abs _ _ _).trans (by
      have := abs_min_sub_min_le_max (1 : ℝ) ((x / r + 1) / 2) 1 ((y / r + 1) / 2)
      simpa using this)
  have h2 : (x / r + 1) / 2 - (y / r + 1) / 2 = (x - y) / (2 * r) := by field_simp; ring
  rw [h2] at h1
  calc (ramp r x - ramp r y) ^ 2 = |ramp r x - ramp r y| ^ 2 := (sq_abs _).symm
    _ ≤ |(x - y) / (2 * r)| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = (x - y) ^ 2 / (4 * r ^ 2) := by rw [sq_abs, div_pow, mul_pow]; norm_num

/-- **The number of walls per layer.** `W s t` is the probability that two neighbouring layers of an endless tube are in the states `s` and `t`;
    `∑ t, W s t` is the probability of the state `s`. The function `g` belongs to the second level: applying the transfer matrix multiplies it by `u`,
    and the mean of `g ^ 2` is 1. A layer is settled up if `g s ≥ r` and settled down if `g s ≤ -r`. Let `h s` be the probability that the first settled layer
    from `s` on is settled up. So `h` is 1 on the settled-up layers, 0 on the settled-down layers, and on every other layer it is the mean of its values on the next layer.
    Then the sum on the left is the probability that a layer is settled up and the next settled layer after it is settled down: the number of walls of
    this kind per layer. It is at most `(1 - u) / (4 r ^ 2)`. -/
theorem wall_rate (W : S → S → ℝ) (hW : ∀ s t, 0 ≤ W s t) (hs : ∀ s t, W s t = W t s) (g h : S → ℝ) (u r : ℝ) (hr : 0 < r)
    (hg : ∀ s, ∑ t, W s t * g t = u * ((∑ t, W s t) * g s)) (hn : ∑ s, (∑ t, W s t) * g s ^ 2 = 1)
    (hu : ∀ s, r ≤ g s → h s = 1) (hd : ∀ s, g s ≤ -r → h s = 0) (hh : ∀ s, -r < g s → g s < r → ∑ t, W s t * h t = (∑ t, W s t) * h s) :
    ∑ s with r ≤ g s, ((∑ t, W s t) - ∑ t, W s t * h t) ≤ (1 - u) / (4 * r ^ 2) := by
  set f : S → ℝ := fun s => ramp r (g s) with hf
  have fu : ∀ s, r ≤ g s → f s = 1 := by
    intro s hr'
    have : 1 ≤ (g s / r + 1) / 2 := by
      have : 1 ≤ g s / r := (one_le_div hr).2 hr'
      linarith
    simp [hf, ramp, min_eq_left this]
  have fd : ∀ s, g s ≤ -r → f s = 0 := by
    intro s hr'
    have h1 : (g s / r + 1) / 2 ≤ 0 := by
      have : g s / r ≤ -1 := by rw [div_le_iff₀ hr]; linarith
      linarith
    have : min 1 ((g s / r + 1) / 2) ≤ 0 := (min_le_right _ _).trans h1
    simp [hf, ramp, max_eq_right this]
  -- the energy of h is twice the sum on the left
  have e1 : ∑ s, ∑ t, W s t * ((h s - h t) * (h s - h t)) = 2 * ∑ s with r ≤ g s, ((∑ t, W s t) - ∑ t, W s t * h t) := by
    rw [energy W hs, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases c1 : r ≤ g s
    · rw [if_pos c1, hu s c1]; ring
    · rw [if_neg c1]
      by_cases c2 : g s ≤ -r
      · rw [hd s c2, zero_mul]
      · rw [hh s (not_le.1 c2) (not_le.1 c1), sub_self, mul_zero]
  -- h has the least energy among the functions with its values on the settled layers
  have e2 : ∑ s, ∑ t, W s t * (((f s - h s) - (f t - h t)) * (h s - h t)) = 0 := by
    have := energy W hs (fun s => f s - h s) h
    rw [this]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun s _ => ?_)
    by_cases c1 : r ≤ g s
    · rw [fu s c1, hu s c1, sub_self, zero_mul]
    · by_cases c2 : g s ≤ -r
      · rw [fd s c2, hd s c2, sub_self, zero_mul]
      · rw [hh s (not_le.1 c2) (not_le.1 c1), sub_self, mul_zero]
  have e3 : ∑ s, ∑ t, W s t * ((h s - h t) * (h s - h t)) ≤ ∑ s, ∑ t, W s t * ((f s - f t) * (f s - f t)) := by
    have h1 : ∑ s, ∑ t, W s t * ((f s - f t) * (f s - f t)) = ∑ s, ∑ t, W s t * ((h s - h t) * (h s - h t)) +
        ∑ s, ∑ t, W s t * (((f s - h s) - (f t - h t)) ^ 2) + 2 * ∑ s, ∑ t, W s t * (((f s - h s) - (f t - h t)) * (h s - h t)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
    rw [h1, e2]
    have h2 : 0 ≤ ∑ s, ∑ t, W s t * (((f s - h s) - (f t - h t)) ^ 2) :=
      Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ => mul_nonneg (hW s t) (sq_nonneg _)
    linarith
  have e4 : ∑ s, ∑ t, W s t * ((f s - f t) * (f s - f t)) ≤ (∑ s, ∑ t, W s t * ((g s - g t) * (g s - g t))) / (4 * r ^ 2) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hW s t)
    have := ramp_lip hr (g s) (g t)
    rw [sq, sq] at this
    exact this
  have e5 : ∑ s, ∑ t, W s t * ((g s - g t) * (g s - g t)) = 2 * (1 - u) := by
    rw [energy W hs]
    congr 1
    calc ∑ s, g s * ((∑ t, W s t) * g s - ∑ t, W s t * g t) = (1 - u) * ∑ s, (∑ t, W s t) * g s ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by rw [hg]; ring
      _ = 1 - u := by rw [hn, mul_one]
  rw [e5] at e4
  have e6 : 2 * ∑ s with r ≤ g s, ((∑ t, W s t) - ∑ t, W s t * h t) ≤ 2 * ((1 - u) / (4 * r ^ 2)) := by
    rw [← e1, ← mul_div_assoc]; exact e3.trans e4
  linarith
end Rate

/-! ### Wider statements: any copy of a bond, any couplings of the layers, both kinds of walls -/
/-- the network with the two ends of the bonds with `c e = -1` exchanged -/
def flipBond (N : Net) (c : N.E → ℤˣ) : Net where
  V := N.V
  E := N.E
  a := fun e => if c e = 1 then N.a e else N.b e
  b := fun e => if c e = 1 then N.b e else N.a e

theorem flip_bond (N : Net) (c : N.E → ℤˣ) (k : ℝ) (σ : N.V → ℤˣ) (e : N.E) :
    Real.exp (k * (sp (σ (if c e = 1 then N.a e else N.b e)) * sp (σ (if c e = 1 then N.b e else N.a e)))) =
      Real.exp (k * (sp (σ (N.a e)) * sp (σ (N.b e)))) := by
  by_cases h : c e = 1
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, mul_comm (sp _) (sp _)]

theorem Z_flip (N : Net) (c : N.E → ℤˣ) (K : N.E → ℝ) : Z (flipBond N c) K = Z N K := by
  unfold Z
  exact Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun e _ => flip_bond N c (K e) σ e

/-- the two copies of the bonds with `c e = -1` exchanged -/
def swapCopy (N : Net) (ε c : N.E → ℤˣ) : N.E × ℤˣ ≃ N.E × ℤˣ where
  toFun x := (x.1, if c x.1 = 1 then x.2 else ε x.1 * x.2)
  invFun x := (x.1, if c x.1 = 1 then x.2 else ε x.1 * x.2)
  left_inv x := by
    obtain ⟨e, s⟩ := x
    by_cases h : c e = 1 <;> simp [h, ← mul_assoc]
  right_inv x := by
    obtain ⟨e, s⟩ := x
    by_cases h : c e = 1 <;> simp [h, ← mul_assoc]

/-- the first inequality for every choice of the copy with the sign -1 -/
theorem cover_any_wall_le (N : Net) (ε c : N.E → ℤˣ) (K : N.E → ℝ) (hK : ∀ e, 0 ≤ K e) :
    Z (lift N ε) (signed (lift N ε) (fun e => if ε e.1 = 1 then 1 else c e.1 * e.2) fun e => K e.1) ≤ Z N K * Z N (signed N ε K) := by
  have h := cover_wall_le (flipBond N c) ε K hK
  have h1 : Z (flipBond N c) (signed (flipBond N c) ε K) = Z N (signed N ε K) := Z_flip N c (signed N ε K)
  rw [Z_flip, h1] at h
  refine le_of_eq_of_le ?_ h
  unfold Z
  refine Finset.sum_congr rfl fun σ _ => ?_
  refine (Equiv.prod_comp (swapCopy N ε c) _).symm.trans (Finset.prod_congr rfl fun x _ => ?_)
  obtain ⟨e, s⟩ := x
  have hne : ¬ ((-1 : ℤˣ) = 1) := by decide
  show Real.exp (sp (if ε e = 1 then 1 else c e * (if c e = 1 then s else ε e * s)) * K e *
      (sp (σ (N.a e, if c e = 1 then s else ε e * s)) * sp (σ (N.b e, ε e * (if c e = 1 then s else ε e * s))))) =
    Real.exp (sp (if ε e = 1 then 1 else s) * K e *
      (sp (σ (if c e = 1 then N.a e else N.b e, s)) * sp (σ (if c e = 1 then N.b e else N.a e, ε e * s))))
  rcases Int.units_eq_one_or (c e) with hc | hc <;> rcases Int.units_eq_one_or (ε e) with he | he <;>
    simp only [hc, he, if_true, if_neg hne, one_mul, neg_mul, neg_neg] <;> first | rfl | (congr 1; ring)

/-- couplings `J` inside every layer and `J'` between neighbouring layers -/
def lay (N : Net) (n : ℕ) (J : N.E → ℝ) (J' : N.V → ℝ) : (ring N n).E → ℝ := Sum.elim (fun e => J e.1) fun v => J' v.1

/-- the ring of `2 n` layers is the double cover, with any couplings -/
theorem lay_two (N : Net) (n : ℕ) (J : N.E → ℝ) (J' : N.V → ℝ) :
    Z (ring N (2 * n)) (lay N (2 * n) J J') = Z (lift (ring N n) (seam N n)) fun e => lay N n J J' e.1 := by
  rw [← Z_iso (ringIso N n)]
  congr 1
  funext e
  rcases e with ⟨e, j⟩ | ⟨v, j⟩ <;> rfl

/-- the wall of the doubled ring -/
theorem seam_two (N : Net) (n : ℕ) (e : (ring N (2 * n)).E) :
    seam N (2 * n) e = oneWall (ring N n) (seam N n) ((ringIso N n).eE e) := by
  rcases e with ⟨e, j⟩ | ⟨v, j⟩
  · rfl
  · show (if j.1 + 1 = 2 * n then (-1 : ℤˣ) else 1) = if (if (halves n j).1.1 + 1 = n then (-1 : ℤˣ) else 1) = 1 then 1 else (halves n j).2
    obtain ⟨j, hj⟩ := j
    simp only [halves, Equiv.coe_fn_mk]
    by_cases h : j < n
    · have e1 : j % n = j := Nat.mod_eq_of_lt h
      have e2 : ¬ (j + 1 = 2 * n) := by omega
      simp only [e1, e2, h, if_true, if_false]
      split_ifs <;> rfl
    · have e1 : j % n = j - n := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [e1, h, if_false]
      by_cases h' : j + 1 = 2 * n
      · have e3 : j - n + 1 = n := by omega
        have e4 : ¬ ((-1 : ℤˣ) = 1) := by decide
        simp only [h', e3, if_true, e4, if_false]
      · have e3 : ¬ (j - n + 1 = n) := by omega
        simp only [h', e3, if_true, if_false]

theorem lay_two_wall (N : Net) (n : ℕ) (J : N.E → ℝ) (J' : N.V → ℝ) :
    Z (ring N (2 * n)) (signed _ (seam N (2 * n)) (lay N (2 * n) J J')) =
      Z (lift (ring N n) (seam N n)) (signed _ (oneWall (ring N n) (seam N n)) fun e => lay N n J J' e.1) := by
  rw [← Z_iso (ringIso N n)]
  congr 1
  funext e
  unfold signed
  rw [seam_two]
  congr 1
  rcases e with ⟨e, j⟩ | ⟨v, j⟩ <;> rfl

/-- all three inequalities for rings of layers with any couplings that are not negative -/
theorem rings_any (N : Net) (n : ℕ) (J : N.E → ℝ) (J' : N.V → ℝ) (hJ : ∀ e, 0 ≤ J e) (hJ' : ∀ v, 0 ≤ J' v) :
    Z (ring N (2 * n)) (signed _ (seam N (2 * n)) (lay N (2 * n) J J')) ≤
        Z (ring N n) (lay N n J J') * Z (ring N n) (signed _ (seam N n) (lay N n J J')) ∧
      Z (ring N n) (lay N n J J') * Z (ring N n) (signed _ (seam N n) (lay N n J J')) ≤ Z (ring N (2 * n)) (lay N (2 * n) J J') ∧
      2 * Z (ring N (2 * n)) (lay N (2 * n) J J') ≤
        Z (ring N n) (lay N n J J') ^ 2 + Z (ring N n) (signed _ (seam N n) (lay N n J J')) ^ 2 := by
  have h : ∀ e, 0 ≤ lay N n J J' e := by rintro (⟨e, j⟩ | ⟨v, j⟩); exacts [hJ e, hJ' v]
  rw [lay_two, lay_two_wall]
  exact ⟨cover_wall_le _ _ _ h, wall_le_cover _ _ _ h, cover_le_squares _ _ _ h⟩

section Rate
variable {S : Type} [Fintype S]
/-- the bound of `wall_rate` for the other kind of walls, from down to up -/
theorem wall_rate_down (W : S → S → ℝ) (hW : ∀ s t, 0 ≤ W s t) (hs : ∀ s t, W s t = W t s) (g h : S → ℝ) (u r : ℝ) (hr : 0 < r)
    (hg : ∀ s, ∑ t, W s t * g t = u * ((∑ t, W s t) * g s)) (hn : ∑ s, (∑ t, W s t) * g s ^ 2 = 1)
    (hu : ∀ s, r ≤ g s → h s = 1) (hd : ∀ s, g s ≤ -r → h s = 0) (hh : ∀ s, -r < g s → g s < r → ∑ t, W s t * h t = (∑ t, W s t) * h s) :
    ∑ s with g s ≤ -r, ∑ t, W s t * h t ≤ (1 - u) / (4 * r ^ 2) := by
  have key := wall_rate W hW hs (fun s => -g s) (fun s => 1 - h s) u r hr
    (fun s => by simp only [mul_neg, Finset.sum_neg_distrib, hg s]) (by simpa using hn)
    (fun s hs' => by simp only [hd s (by linarith), sub_zero]) (fun s hs' => by simp only [hu s (by linarith), sub_self])
    (fun s h1 h2 => by
      have := hh s (by linarith) (by linarith)
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, this])
  refine le_of_eq_of_le ?_ key
  have hf : (Finset.univ.filter fun s => g s ≤ -r) = Finset.univ.filter fun s => r ≤ -g s :=
    Finset.filter_congr fun s _ => by constructor <;> intro h <;> linarith
  rw [hf]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  ring
end Rate

/-- **Exactly one more level** near the top: in `two_levels` there is only one if `δ < 1 / 5`. -/
theorem two_levels_unique {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (o : ι) (ho : u o = 1) (L : ℕ) {δ : ℝ} (hd : δ < 1 / 5)
    (h1 : |∑ i, u i ^ L - 2| ≤ δ) (h2 : |∑ i, u i ^ (2 * L) - 2| ≤ δ) : ∃! i, i ≠ o ∧ 1 - 2 * δ ≤ u i ^ L := by
  obtain ⟨i, hi, hi', hj⟩ := two_levels u hu o ho L (by linarith) h1 h2
  refine ⟨i, ⟨hi, hi'⟩, fun j ⟨hjo, hj'⟩ => ?_⟩
  by_contra hne
  have := Finset.single_le_sum (f := fun j => u j ^ L) (fun k _ => pow_nonneg (hu k) L) (Finset.mem_erase.2 ⟨hne, Finset.mem_erase.2 ⟨hjo, Finset.mem_univ j⟩⟩)
  have h3 : u j ^ L ≤ 3 * δ := this.trans hj
  linarith

end Magnet

#print axioms Magnet.cover_wall_le
#print axioms Magnet.wall_le_cover
#print axioms Magnet.cover_le_squares
#print axioms Magnet.ring_wall
#print axioms Magnet.ring_two_walls
#print axioms Magnet.ring_squares
#print axioms Magnet.ring_chi
#print axioms Magnet.two_levels
#print axioms Magnet.wall_rate
#print axioms Magnet.cover_any_wall_le
#print axioms Magnet.rings_any
#print axioms Magnet.wall_rate_down
#print axioms Magnet.two_levels_unique
