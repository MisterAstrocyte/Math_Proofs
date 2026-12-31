import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Sym
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The finite test from the warm side

These are the first four sections of the file CriticalTemperature.lean, unchanged. They belong to the paper "A polynomial-time algorithm for the
critical temperature of the three-dimensional Ising model" by Viet Dang, Dresden, 27 December 2026.

The Ising magnet: every atom of the lattice `ℤⁿ` carries a spin `σ_x = ±1`, and a state has the weight `exp (K Σ σ_x σ_y)`, where the sum runs over the
bonds. With `t = tanh K` a bond has the weight `1 + t σ_x σ_y`, up to a constant factor. `G t E a b` is the correlation `⟨σ_a σ_b⟩` in the magnet with the
finite set `E` of bonds.

`Magnet.finite_test`: one finite block of atoms whose number `test t B` is below `1` bounds the sum of all correlations of an atom, for every finite
piece of the lattice `ℤⁿ`, of any size and shape. There is no `sorry`. Made with Claude, an AI model by Anthropic.
-/

section BaseFile
/-! ### 1. Spins, bonds, and sums over all states -/

open Finset

namespace Magnet

variable {V : Type*}

/-- A spin as a number, `1` or `-1`. -/
def sp (x : ℤˣ) : ℝ := ((x : ℤ) : ℝ)

theorem sp_one : sp 1 = 1 := by simp [sp]
theorem sp_neg_one : sp (-1) = -1 := by simp [sp]
theorem sp_mul (x y : ℤˣ) : sp (x * y) = sp x * sp y := by simp [sp]
theorem sp_cases (x : ℤˣ) : sp x = 1 ∨ sp x = -1 := by rcases Int.units_eq_one_or x with h | h <;> simp [h, sp]
theorem sp_sq (x : ℤˣ) : sp x * sp x = 1 := by rcases sp_cases x with h | h <;> norm_num [h]
theorem sp_le (x : ℤˣ) : sp x ≤ 1 := by rcases sp_cases x with h | h <;> norm_num [h]
theorem neg_one_le_sp (x : ℤˣ) : -1 ≤ sp x := by rcases sp_cases x with h | h <;> norm_num [h]

/-- A product of spins: a function `χ` of the state with `χ (σ τ) = χ σ · χ τ`. -/
abbrev Prods (V : Type*) := (V → ℤˣ) →* ℤˣ

/-- The spin of the atom `x`. -/
def at' (x : V) : Prods V := Pi.evalMonoidHom (fun _ => ℤˣ) x

/-- The product of the two spins at the ends of a bond. -/
def bd : Sym2 V → Prods V := Sym2.lift ⟨fun x y => at' x * at' y, fun _ _ => mul_comm _ _⟩

theorem bd_mk (x y : V) : bd s(x, y) = at' x * at' y := rfl
theorem prods_sq (χ : Prods V) : χ * χ = 1 := by ext σ; simp

variable [Fintype V] [DecidableEq V]

/-- A product of spins, summed over all states, is never negative. -/
theorem sum_prods_nonneg (χ : Prods V) : 0 ≤ ∑ σ, sp (χ σ) := by
  by_cases h : ∀ σ, χ σ = 1
  · exact Finset.sum_nonneg fun σ _ => by rw [h σ, sp_one]; norm_num
  · push Not at h
    obtain ⟨τ, hτ⟩ := h
    have hτ' : χ τ = -1 := (Int.units_eq_one_or _).resolve_left hτ
    have h1 : ∑ σ, sp (χ σ) = ∑ σ, sp (χ (τ * σ)) := (Equiv.sum_comp (Equiv.mulLeft τ) fun σ => sp (χ σ)).symm
    have h2 : ∑ σ, sp (χ (τ * σ)) = -∑ σ, sp (χ σ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun σ _ => by rw [map_mul, hτ', sp_mul, sp_neg_one]; ring
    linarith

/-- **The first inequality of Griffiths**, in a general form. -/
theorem griffiths_one (a b : Sym2 V → ℝ) (E : Finset (Sym2 V)) (ha : ∀ e ∈ E, 0 ≤ a e) (hb : ∀ e ∈ E, 0 ≤ b e) :
    ∀ χ : Prods V, 0 ≤ ∑ σ, sp (χ σ) * ∏ e ∈ E, (a e + b e * sp (bd e σ)) := by
  induction E using Finset.induction_on with
  | empty => intro χ; simpa using sum_prods_nonneg χ
  | insert e E he ih =>
    intro χ
    have ih' := ih (fun x hx => ha x (Finset.mem_insert_of_mem hx)) (fun x hx => hb x (Finset.mem_insert_of_mem hx))
    have h : ∑ σ, sp (χ σ) * ∏ f ∈ insert e E, (a f + b f * sp (bd f σ)) =
        a e * (∑ σ, sp (χ σ) * ∏ f ∈ E, (a f + b f * sp (bd f σ))) +
        b e * (∑ σ, sp ((χ * bd e) σ) * ∏ f ∈ E, (a f + b f * sp (bd f σ))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.prod_insert he, MonoidHom.mul_apply, sp_mul]; ring
    rw [h]
    exact add_nonneg (mul_nonneg (ha e (Finset.mem_insert_self _ _)) (ih' χ)) (mul_nonneg (hb e (Finset.mem_insert_self _ _)) (ih' _))

/-- The sum over all states of a product `χ` of spins, with the weight `1 + J_e σ_x σ_y` for every bond `e = {x, y}`. -/
def SJ (J : Sym2 V → ℝ) (E : Finset (Sym2 V)) (χ : Prods V) : ℝ := ∑ σ, sp (χ σ) * ∏ e ∈ E, (1 + J e * sp (bd e σ))

/-- The same with the same strength `t = tanh K` for all bonds. -/
def S (t : ℝ) (E : Finset (Sym2 V)) (χ : Prods V) : ℝ := ∑ σ, sp (χ σ) * ∏ e ∈ E, (1 + t * sp (bd e σ))

variable {t : ℝ} (E : Finset (Sym2 V))

theorem S_nonneg (ht : 0 ≤ t) (χ : Prods V) : 0 ≤ S t E χ :=
  griffiths_one (fun _ => 1) (fun _ => t) E (fun _ _ => zero_le_one) (fun _ _ => ht) χ

theorem S_insert {e : Sym2 V} (he : e ∉ E) (χ : Prods V) : S t (insert e E) χ = S t E χ + t * S t E (χ * bd e) := by
  rw [S, S, S, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_insert he, MonoidHom.mul_apply, sp_mul]; ring

theorem S_one_pos (ht : 0 ≤ t) : 0 < S t E 1 := by
  induction E using Finset.induction_on with
  | empty => simp [S, sp_one]
  | insert e E he ih => rw [S_insert E he]; exact add_pos_of_pos_of_nonneg ih (mul_nonneg ht (S_nonneg E ht _))

/-- **The second inequality of Griffiths**: `⟨χψ⟩ ≥ ⟨χ⟩⟨ψ⟩`. -/
theorem griffiths_two' (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (hJ1 : ∀ e, J e ≤ 1) (χ ψ : Prods V) :
    SJ J E χ * SJ J E ψ ≤ SJ J E (χ * ψ) * SJ J E 1 := by
  have key : SJ J E (χ * ψ) * SJ J E 1 - SJ J E χ * SJ J E ψ =
      ∑ ρ : V → ℤˣ, (1 - sp (ψ ρ)) * ∑ σ, sp ((χ * ψ) σ) * ∏ e ∈ E, ((1 + J e ^ 2 * sp (bd e ρ)) + (J e * (1 + sp (bd e ρ))) * sp (bd e σ)) := by
    have h1 : SJ J E (χ * ψ) * SJ J E 1 - SJ J E χ * SJ J E ψ = ∑ σ, ∑ τ, (sp ((χ * ψ) σ) - sp (χ σ) * sp (ψ τ)) *
        ((∏ e ∈ E, (1 + J e * sp (bd e σ))) * ∏ e ∈ E, (1 + J e * sp (bd e τ))) := by
      rw [SJ, SJ, SJ, SJ, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [MonoidHom.one_apply, sp_one]; ring
    rw [h1, Finset.sum_congr rfl fun ρ _ => Finset.mul_sum _ _ _, Finset.sum_comm (s := (univ : Finset (V → ℤˣ))) (t := univ)
      (f := fun ρ σ => (1 - sp (ψ ρ)) * (sp ((χ * ψ) σ) * ∏ e ∈ E, ((1 + J e ^ 2 * sp (bd e ρ)) + (J e * (1 + sp (bd e ρ))) * sp (bd e σ))))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Equiv.sum_comp (Equiv.mulLeft σ)]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← Finset.prod_mul_distrib, Equiv.coe_mulLeft]
    have h2 : ∏ e ∈ E, ((1 + J e * sp (bd e σ)) * (1 + J e * sp (bd e (σ * ρ)))) =
        ∏ e ∈ E, ((1 + J e ^ 2 * sp (bd e ρ)) + (J e * (1 + sp (bd e ρ))) * sp (bd e σ)) := by
      refine Finset.prod_congr rfl fun e _ => ?_
      rw [map_mul, sp_mul]
      linear_combination (J e ^ 2 * sp (bd e ρ)) * sp_sq (bd e σ)
    rw [h2, map_mul, sp_mul, MonoidHom.mul_apply, sp_mul]
    ring
  have : 0 ≤ SJ J E (χ * ψ) * SJ J E 1 - SJ J E χ * SJ J E ψ := by
    rw [key]
    refine Finset.sum_nonneg fun ρ _ => mul_nonneg (by linarith [sp_le (ψ ρ)]) (griffiths_one _ _ E ?_ ?_ _)
    · intro e _
      nlinarith [neg_one_le_sp (bd e ρ), sq_nonneg (J e), mul_nonneg (hJ e) (hJ e), mul_le_one₀ (hJ1 e) (hJ e) (hJ1 e)]
    · intro e _
      exact mul_nonneg (hJ e) (by linarith [neg_one_le_sp (bd e ρ)])
  linarith

theorem griffiths_two (ht : 0 ≤ t) (ht1 : t ≤ 1) (χ ψ : Prods V) : S t E χ * S t E ψ ≤ S t E (χ * ψ) * S t E 1 :=
  griffiths_two' E (fun _ => t) (fun _ => ht) (fun _ => ht1) χ ψ

theorem SJ_nonneg (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (χ : Prods V) : 0 ≤ SJ J E χ :=
  griffiths_one (fun _ => 1) J E (fun _ _ => zero_le_one) (fun e _ => hJ e) χ

/-- The correlation `⟨σ_a σ_b⟩` in the magnet with the bonds `E`. -/
noncomputable def G (t : ℝ) (E : Finset (Sym2 V)) (a b : V) : ℝ := S t E (at' a * at' b) / S t E 1

theorem G_nonneg (ht : 0 ≤ t) (a b : V) : 0 ≤ G t E a b := div_nonneg (S_nonneg E ht _) (S_one_pos E ht).le

theorem G_self (ht : 0 ≤ t) (a : V) : G t E a a = 1 := by
  rw [G, prods_sq, div_self (S_one_pos E ht).ne']

theorem G_comm (a b : V) : G t E a b = G t E b a := by rw [G, G, mul_comm (at' a)]

/-- More bonds make every correlation larger. -/
theorem G_insert (ht : 0 ≤ t) (ht1 : t ≤ 1) (e : Sym2 V) (a b : V) : G t E a b ≤ G t (insert e E) a b := by
  by_cases he : e ∈ E
  · rw [Finset.insert_eq_of_mem he]
  · rw [G, G, div_le_div_iff₀ (S_one_pos E ht) (S_one_pos _ ht), S_insert E he, S_insert E he, one_mul]
    have := griffiths_two E ht ht1 (at' a * at' b) (bd e)
    nlinarith

theorem G_mono (ht : 0 ≤ t) (ht1 : t ≤ 1) {E F : Finset (Sym2 V)} (h : E ⊆ F) (a b : V) : G t E a b ≤ G t F a b := by
  have key : ∀ D : Finset (Sym2 V), G t E a b ≤ G t (E ∪ D) a b := fun D => by
    induction D using Finset.induction_on with
    | empty => rw [Finset.union_empty]
    | insert e D _ ih => rw [Finset.union_insert]; exact ih.trans (G_insert _ ht ht1 e a b)
  have := key (F \ E)
  rwa [Finset.union_sdiff_of_subset h] at this

/-- Every correlation grows when the magnet gets colder. -/
theorem G_mono_t {t' : ℝ} (ht : 0 ≤ t) (htt : t ≤ t') (ht1 : t' ≤ 1) (a b : V) : G t E a b ≤ G t' E a b := by
  rcases eq_or_lt_of_le htt with rfl | hlt
  · exact le_rfl
  have ht' : 0 ≤ t' := ht.trans htt
  have h1 : 0 < 1 - t * t' := by nlinarith
  set s : ℝ := (t' - t) / (1 - t * t') with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) h1.le
  have hs1 : 0 < 1 + t * s := by have := mul_nonneg ht hs0; linarith
  have hst : t + s = t' * (1 + t * s) := by rw [hs]; field_simp; ring
  let J : Finset (Sym2 V) → Sym2 V → ℝ := fun D e => if e ∈ D then t' else t
  have hJ : ∀ D e, 0 ≤ J D e := fun D e => by simp only [J]; split_ifs <;> assumption
  have hJ1 : ∀ D e, J D e ≤ 1 := fun D e => by simp only [J]; split_ifs <;> linarith
  -- making one bond stronger
  have hstep : ∀ D f, f ∉ D → f ∈ E → ∀ χ, (1 + t * s) * SJ (J (insert f D)) E χ = SJ (J D) E χ + s * SJ (J D) E (χ * bd f) := by
    intro D f hfD hfE χ
    rw [SJ, SJ, SJ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.mul_prod_erase _ _ hfE, ← Finset.mul_prod_erase E (fun e => 1 + J D e * sp (bd e σ)) hfE,
      Finset.prod_congr rfl (g := fun e => 1 + J D e * sp (bd e σ)) (fun e he => by
        have : e ≠ f := Finset.ne_of_mem_erase he
        simp only [J, Finset.mem_insert, this, false_or]), MonoidHom.mul_apply, sp_mul]
    have e1 : J (insert f D) f = t' := by simp [J]
    have e2 : J D f = t := by simp [J, hfD]
    rw [e1, e2]
    linear_combination (-(sp (χ σ) * sp (bd f σ) * ∏ e ∈ E.erase f, (1 + J D e * sp (bd e σ)))) * hst -
      (s * t * sp (χ σ) * ∏ e ∈ E.erase f, (1 + J D e * sp (bd e σ))) * sp_sq (bd f σ)
  have key : ∀ D : Finset (Sym2 V), S t E (at' a * at' b) * SJ (J D) E 1 ≤ SJ (J D) E (at' a * at' b) * S t E 1 := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      have : ∀ χ, SJ (J ∅) E χ = S t E χ := fun χ => by simp [SJ, S, J]
      rw [this, this]
    | insert f D hf ih =>
      by_cases hfE : f ∈ E
      · have h2 := hstep D f hf hfE (at' a * at' b)
        have h3 := hstep D f hf hfE 1
        rw [one_mul] at h3
        have h4 := griffiths_two' E (J D) (hJ D) (hJ1 D) (at' a * at' b) (bd f)
        have p1 := SJ_nonneg E (J D) (hJ D) 1
        have p2 := SJ_nonneg E (J D) (hJ D) (bd f)
        have p3 := S_one_pos E ht (V := V)
        have p4 := S_nonneg E ht (at' a * at' b)
        have p5 := SJ_nonneg E (J D) (hJ D) (at' a * at' b * bd f)
        have p6 : 0 < SJ (J D) E 1 := by
          refine lt_of_le_of_ne p1 fun h0 => ?_
          have h7 : SJ (J D) E 1 = ∑ σ, ∏ e ∈ E, (1 + J D e * sp (bd e σ)) := by simp [SJ, sp_one]
          have h8 : (0 : ℝ) < ∏ e ∈ E, (1 + J D e * sp (bd e (1 : V → ℤˣ))) := Finset.prod_pos fun e _ => by
            rw [map_one, sp_one]; have := hJ D e; linarith
          have h9 : ∏ e ∈ E, (1 + J D e * sp (bd e (1 : V → ℤˣ))) ≤ ∑ σ, ∏ e ∈ E, (1 + J D e * sp (bd e σ)) :=
            Finset.single_le_sum (f := fun σ : V → ℤˣ => ∏ e ∈ E, (1 + J D e * sp (bd e σ))) (fun σ _ => Finset.prod_nonneg fun e _ => by
              have u1 := hJ D e
              have u2 := hJ1 D e
              rcases sp_cases (bd e σ) with h | h <;> rw [h] <;> linarith) (Finset.mem_univ _)
          linarith
        -- compare after multiplying by the positive number `1 + t s`
        have h5 : S t E (at' a * at' b) * SJ (J D) E (bd f) ≤ SJ (J D) E (at' a * at' b * bd f) * S t E 1 := by
          have h6 : (S t E (at' a * at' b) * SJ (J D) E (bd f)) * SJ (J D) E 1 ≤ (SJ (J D) E (at' a * at' b * bd f) * S t E 1) * SJ (J D) E 1 := by
            nlinarith [mul_le_mul_of_nonneg_right ih p2, mul_le_mul_of_nonneg_right h4 p3.le]
          exact le_of_mul_le_mul_right h6 p6
        have h7 : (1 + t * s) * (S t E (at' a * at' b) * SJ (J (insert f D)) E 1) ≤ (1 + t * s) * (SJ (J (insert f D)) E (at' a * at' b) * S t E 1) := by
          calc (1 + t * s) * (S t E (at' a * at' b) * SJ (J (insert f D)) E 1)
              = S t E (at' a * at' b) * (SJ (J D) E 1 + s * SJ (J D) E (bd f)) := by rw [← h3]; ring
            _ ≤ (SJ (J D) E (at' a * at' b) + s * SJ (J D) E (at' a * at' b * bd f)) * S t E 1 := by
              nlinarith [mul_le_mul_of_nonneg_left h5 hs0]
            _ = _ := by rw [← h2]; ring
        exact le_of_mul_le_mul_left h7 hs1
      · have : ∀ χ, SJ (J (insert f D)) E χ = SJ (J D) E χ := fun χ => by
          refine Finset.sum_congr rfl fun σ _ => ?_
          congr 1
          refine Finset.prod_congr rfl fun e he => ?_
          have : e ≠ f := fun h => hfE (h ▸ he)
          simp only [J, Finset.mem_insert, this, false_or]
        rw [this, this]; exact ih
  have h2 := key E
  have h3 : ∀ χ, SJ (J E) E χ = S t' E χ := fun χ => by
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    exact Finset.prod_congr rfl fun e he => by simp [J, he]
  rw [h3, h3] at h2
  rwa [G, G, div_le_div_iff₀ (S_one_pos E ht) (S_one_pos E ht')]

/-- The step along one bond `e = {a, b}`: either `e` is not used, or it leads from `a` to `b`. -/
theorem G_step (ht : 0 ≤ t) {a b : V} (he : s(a, b) ∉ E) (z : V) :
    G t (insert s(a, b) E) a z = (G t E a z + t * G t E b z) / (1 + t * G t E a b) := by
  have h1 : at' a * at' z * bd s(a, b) = at' b * at' z := by
    rw [bd_mk, mul_mul_mul_comm, prods_sq, one_mul, mul_comm]
  have hS := S_one_pos E ht (V := V)
  rw [G, G, G, G, S_insert E he, S_insert E he, h1, one_mul, bd_mk]
  field_simp

/-- An atom without bonds has no correlation with the others. -/
theorem G_isolated (a z : V) (ha : ∀ e ∈ E, a ∉ e) (haz : a ≠ z) : G t E a z = 0 := by
  have : S t E (at' a * at' z) = 0 := by
    let τ : V → ℤˣ := Function.update 1 a (-1)
    have hτ : ∀ σ : V → ℤˣ, ∀ e ∈ E, bd e (τ * σ) = bd e σ := by
      intro σ e he
      induction e using Sym2.ind with
      | _ x y =>
        have h1 := ha _ he
        rw [Sym2.mem_iff, not_or] at h1
        rw [map_mul]
        have : bd s(x, y) τ = 1 := by
          rw [bd_mk, MonoidHom.mul_apply]
          show Function.update (1 : V → ℤˣ) a (-1) x * Function.update (1 : V → ℤˣ) a (-1) y = 1
          rw [Function.update_of_ne (Ne.symm h1.1), Function.update_of_ne (Ne.symm h1.2)]; simp
        rw [this, one_mul]
    have h2 : (at' a * at' z) τ = -1 := by
      rw [MonoidHom.mul_apply]
      show Function.update (1 : V → ℤˣ) a (-1) a * Function.update (1 : V → ℤˣ) a (-1) z = -1
      rw [Function.update_self, Function.update_of_ne (Ne.symm haz)]; simp
    have h3 : S t E (at' a * at' z) = -S t E (at' a * at' z) := by
      conv_lhs => rw [S, ← Equiv.sum_comp (Equiv.mulLeft τ)]
      rw [S, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Equiv.coe_mulLeft, map_mul, h2, sp_mul, sp_neg_one, Finset.prod_congr rfl fun e he => by rw [hτ σ e he]]
      ring
    linarith
  rw [G, this, zero_div]

end Magnet

end BaseFile

section WalkFile
/-! ### 2. Leaving a piece of the magnet

`F` is a set of bonds. A correlation `⟨σ_a σ_z⟩` in the whole magnet is at most the sum over all bonds `(x, y)` that do not belong to `F`,
where the first factor is the correlation of `a` and `x` in the piece `F` alone, and the second one is the correlation of `y` and `z` in the
magnet without the bond `(x, y)`.
-/

open Finset

namespace Magnet

variable {V : Type*} [Fintype V] [DecidableEq V] {t : ℝ}

/-- The sum over all ways to leave `F`: over the bonds of `E` outside `F`, each one in both directions. -/
noncomputable def exits (E F : Finset (Sym2 V)) (f : V → V → ℝ) : ℝ := ∑ x, ∑ y, if s(x, y) ∈ E \ F then f x y else 0

theorem exits_nonneg (E F : Finset (Sym2 V)) {f : V → V → ℝ} (hf : ∀ x y, 0 ≤ f x y) : 0 ≤ exits E F f :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by split_ifs; exacts [hf x y, le_rfl]

theorem exits_mono (E F : Finset (Sym2 V)) {f g : V → V → ℝ} (h : ∀ x y, s(x, y) ∈ E \ F → f x y ≤ g x y) : exits E F f ≤ exits E F g :=
  Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
    split_ifs with h'
    · exact h x y h'
    · exact le_rfl

theorem exits_add (E F : Finset (Sym2 V)) (f g : V → V → ℝ) : exits E F f + exits E F g = exits E F fun x y => f x y + g x y := by
  rw [exits, exits, exits, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp

theorem exits_mul (E F : Finset (Sym2 V)) (c : ℝ) (f : V → V → ℝ) : c * exits E F f = exits E F fun x y => c * f x y := by
  rw [exits, exits, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp

/-- If the first factor is `1` at `a` and `0` elsewhere, only the bonds at `a` are left. -/
theorem exits_single (E F : Finset (Sym2 V)) (a : V) (g : V → ℝ) (h : V → V → ℝ) (hg : ∀ x, g x = if a = x then 1 else 0) :
    (exits E F fun x y => t * g x * h x y) = ∑ y, if s(a, y) ∈ E \ F then t * h a y else 0 := by
  rw [exits, Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [hg a, if_pos rfl, mul_one]
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [hg x, if_neg (Ne.symm hx), mul_zero, zero_mul, ite_self]
  · intro h; exact absurd (Finset.mem_univ a) h

omit [Fintype V] [DecidableEq V] in
theorem not_diag {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) {a b : V} (h : s(a, b) ∈ E) : a ≠ b := fun h' => hE _ h (by simp [h'])

/-- One bond at a time: a walk that starts at `a` either never uses a bond, or uses a first one. -/
theorem first_bond (ht : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) : ∀ (E : Finset (Sym2 V)), (∀ e ∈ E, ¬ e.IsDiag) → ∀ a : V, #{e ∈ E | a ∈ e} = n → ∀ z,
    G t E a z ≤ (if a = z then 1 else 0) + ∑ y, if s(a, y) ∈ E then t * G t (E.erase s(a, y)) y z else 0 := by
  induction n with
  | zero =>
    intro E _ a hn z
    have h0 : ∀ e ∈ E, a ∉ e := fun e he h => by
      have : e ∈ ({e ∈ E | a ∈ e} : Finset (Sym2 V)) := Finset.mem_filter.2 ⟨he, h⟩
      rw [Finset.card_eq_zero.1 hn] at this
      exact Finset.notMem_empty _ this
    have h1 : 0 ≤ ∑ y, if s(a, y) ∈ E then t * G t (E.erase s(a, y)) y z else 0 :=
      Finset.sum_nonneg fun y _ => by split_ifs; exacts [mul_nonneg ht (G_nonneg _ ht _ _), le_rfl]
    split_ifs with h
    · subst h; rw [G_self E ht]; linarith
    · rw [G_isolated E a z h0 h]; linarith
  | succ n ih =>
    intro E hE a hn z
    obtain ⟨e, he⟩ : ({e ∈ E | a ∈ e} : Finset (Sym2 V)).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨heE, hae⟩ := Finset.mem_filter.1 he
    obtain ⟨b, rfl⟩ : ∃ b, e = s(a, b) := hae
    set E' := E.erase s(a, b) with hE'
    have hins : insert s(a, b) E' = E := Finset.insert_erase heE
    have hnot : s(a, b) ∉ E' := Finset.notMem_erase _ _
    have h1 : G t E a z ≤ G t E' a z + t * G t E' b z := by
      rw [← hins, G_step E' ht hnot]
      have h2 := mul_nonneg ht (G_nonneg E' ht a b)
      have h3 := G_nonneg E' ht a z
      have h4 := mul_nonneg ht (G_nonneg E' ht b z)
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg h2 h3, mul_nonneg h2 h4]
    have hcard : #{e ∈ E' | a ∈ e} = n := by
      have : ({e ∈ E' | a ∈ e} : Finset (Sym2 V)) = ({e ∈ E | a ∈ e} : Finset (Sym2 V)).erase s(a, b) := by
        rw [hE', Finset.filter_erase]
      rw [this, Finset.card_erase_of_mem he, hn]; rfl
    have h5 := ih E' (fun x hx => hE x (Finset.mem_of_mem_erase hx)) a hcard z
    have h6 : (∑ y, if s(a, y) ∈ E' then t * G t (E'.erase s(a, y)) y z else 0) + t * G t E' b z ≤
        ∑ y, if s(a, y) ∈ E then t * G t (E.erase s(a, y)) y z else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), ← Finset.add_sum_erase univ (fun y => if s(a, y) ∈ E then _ else _) (Finset.mem_univ b),
        if_neg hnot, if_pos heE, zero_add, add_comm]
      refine add_le_add le_rfl (Finset.sum_le_sum fun y hy => ?_)
      have hyb : s(a, y) ≠ s(a, b) := fun h => Finset.ne_of_mem_erase hy (Sym2.congr_right.1 h)
      by_cases hyE : s(a, y) ∈ E
      · rw [if_pos hyE, if_pos (Finset.mem_erase.2 ⟨hyb, hyE⟩)]
        exact mul_le_mul_of_nonneg_left (G_mono ht ht1 (Finset.erase_subset_erase _ (Finset.erase_subset _ _)) _ _) ht
      · rw [if_neg hyE, if_neg fun h => hyE (Finset.mem_of_mem_erase h)]
    linarith

/-- **Leaving a piece** (a sharper form of the inequality of Simon and Lieb). -/
theorem leave (ht : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) : ∀ (E F : Finset (Sym2 V)), (∀ e ∈ E, ¬ e.IsDiag) → F ⊆ E → #F = n → ∀ a z,
    G t E a z ≤ G t F a z + exits E F fun x y => t * G t F a x * G t (E.erase s(x, y)) y z := by
  induction n with
  | zero =>
    intro E F hE hF hn a z
    rw [Finset.card_eq_zero] at hn; subst hn
    have h0 : ∀ x, G t ∅ a x = if a = x then 1 else 0 := fun x => by
      split_ifs with h
      · rw [h, G_self _ ht]
      · exact G_isolated _ a x (fun e he => absurd he (Finset.notMem_empty e)) h
    refine (first_bond ht ht1 _ E hE a rfl z).trans (le_of_eq ?_)
    rw [h0 z, exits_single E ∅ a _ (fun x y => G t (E.erase s(x, y)) y z) h0, Finset.sdiff_empty]
  | succ n ih =>
    intro E F hE hF hn a z
    by_cases hex : ∃ b, s(a, b) ∈ F
    · obtain ⟨b, hb⟩ := hex
      set F' := F.erase s(a, b) with hF'
      set E' := E.erase s(a, b) with hE'
      have hbE := hF hb
      have hnE : s(a, b) ∉ E' := Finset.notMem_erase _ _
      have hnF : s(a, b) ∉ F' := Finset.notMem_erase _ _
      have hsub : F' ⊆ E' := Finset.erase_subset_erase _ hF
      have hcard : #F' = n := by rw [hF', Finset.card_erase_of_mem hb, hn]; rfl
      have ih' := ih E' F' (fun x hx => hE x (Finset.mem_of_mem_erase hx)) hsub hcard
      have hsd : E' \ F' = E \ F := by
        ext e
        simp only [hE', hF', Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, fun h4 => h3 ⟨h1, h4⟩⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨fun h => h2 (h ▸ hb), h1⟩, fun h => h2 h.2⟩
      set rE := 1 + t * G t E' a b with hrE
      set rF := 1 + t * G t F' a b with hrF
      have hrF0 : 0 < rF := by have := mul_nonneg ht (G_nonneg F' ht a b); linarith
      have hrr : rF ≤ rE := by have := mul_le_mul_of_nonneg_left (G_mono ht ht1 hsub a b) ht; linarith
      have hEz : G t E a z = (G t E' a z + t * G t E' b z) / rE := by
        conv_lhs => rw [← Finset.insert_erase hbE]
        exact G_step E' ht hnE z
      have hFx : ∀ x, G t F a x = (G t F' a x + t * G t F' b x) / rF := fun x => by
        conv_lhs => rw [← Finset.insert_erase hb]
        exact G_step F' ht hnF x
      -- the bound for the two ways, multiplied out
      have h1 : G t E' a z + t * G t E' b z ≤ rF * (G t F a z + exits E F fun x y => t * G t F a x * G t (E.erase s(x, y)) y z) := by
        have ha := ih' a z
        have hb := mul_le_mul_of_nonneg_left (ih' b z) ht
        have h2 : exits E' F' (fun x y => t * G t F' a x * G t (E'.erase s(x, y)) y z) + t * exits E' F' (fun x y => t * G t F' b x * G t (E'.erase s(x, y)) y z) ≤
            rF * exits E F fun x y => t * G t F a x * G t (E.erase s(x, y)) y z := by
          rw [exits_mul, exits_add, exits_mul, exits, exits, hsd]
          refine exits_mono E F fun x y _ => ?_
          have h3 : rF * (t * G t F a x * G t (E.erase s(x, y)) y z) = t * (G t F' a x + t * G t F' b x) * G t (E.erase s(x, y)) y z := by
            rw [hFx x]; field_simp
          have h4 : t * G t F' a x * G t (E'.erase s(x, y)) y z + t * (t * G t F' b x * G t (E'.erase s(x, y)) y z) =
            t * (G t F' a x + t * G t F' b x) * G t (E'.erase s(x, y)) y z := by ring
          rw [h3, h4]
          refine mul_le_mul_of_nonneg_left (G_mono ht ht1 (Finset.erase_subset_erase _ (Finset.erase_subset _ _)) _ _) ?_
          exact mul_nonneg ht (add_nonneg (G_nonneg _ ht _ _) (mul_nonneg ht (G_nonneg _ ht _ _)))
        have h5 : rF * G t F a z = G t F' a z + t * G t F' b z := by rw [hFx z]; field_simp
        rw [mul_add, h5]
        linarith
      rw [hEz, div_le_iff₀ (lt_of_lt_of_le hrF0 hrr), mul_comm _ rE]
      refine h1.trans (mul_le_mul_of_nonneg_right hrr (add_nonneg (G_nonneg _ ht _ _) (exits_nonneg _ _ fun x y => ?_)))
      exact mul_nonneg (mul_nonneg ht (G_nonneg _ ht _ _)) (G_nonneg _ ht _ _)
    · -- `a` has no bond in `F`
      have ha : ∀ e ∈ F, a ∉ e := fun e he h => by obtain ⟨b, rfl⟩ : ∃ b, e = s(a, b) := h; exact hex ⟨b, he⟩
      have h0 : ∀ x, G t F a x = if a = x then 1 else 0 := fun x => by
        split_ifs with h
        · rw [h, G_self _ ht]
        · exact G_isolated _ a x ha h
      refine (first_bond ht ht1 _ E hE a rfl z).trans (le_of_eq ?_)
      rw [h0 z, exits_single E F a _ (fun x y => G t (E.erase s(x, y)) y z) h0]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      have : s(a, y) ∈ E \ F ↔ s(a, y) ∈ E := by
        rw [Finset.mem_sdiff]; exact ⟨fun h => h.1, fun h => ⟨h, fun h' => hex ⟨y, h'⟩⟩⟩
      simp only [this]

end Magnet

end WalkFile

section CritFile
/-! ### 3. The same magnet inside a larger one, and the finite test -/

open Finset

namespace Magnet

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {t : ℝ}

theorem sum_prods_eq (χ : Prods V) : ∑ σ, sp (χ σ) = if (∀ σ, χ σ = 1) then (Fintype.card (V → ℤˣ) : ℝ) else 0 := by
  split_ifs with h
  · rw [Finset.sum_congr rfl fun σ _ => by rw [h σ, sp_one], Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · push Not at h
    obtain ⟨τ, hτ⟩ := h
    have hτ' : χ τ = -1 := (Int.units_eq_one_or _).resolve_left hτ
    have h1 : ∑ σ, sp (χ σ) = ∑ σ, sp (χ (τ * σ)) := (Equiv.sum_comp (Equiv.mulLeft τ) fun σ => sp (χ σ)).symm
    have h2 : ∑ σ, sp (χ (τ * σ)) = -∑ σ, sp (χ σ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun σ _ => by rw [map_mul, hτ', sp_mul, sp_neg_one]; ring
    linarith

theorem S_empty (χ : Prods V) : S t ∅ χ = if (∀ σ, χ σ = 1) then (Fintype.card (V → ℤˣ) : ℝ) else 0 := by
  rw [← sum_prods_eq, S]
  exact Finset.sum_congr rfl fun σ _ => by rw [Finset.prod_empty, mul_one]

/-- The state of a part of the magnet. -/
def restr (φ : W → V) : (V → ℤˣ) →* (W → ℤˣ) where
  toFun σ := σ ∘ φ
  map_one' := rfl
  map_mul' _ _ := rfl

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem bd_map (φ : W → V) (e : Sym2 W) : bd (e.map φ) = (bd e).comp (restr φ) := by
  induction e using Sym2.ind with
  | _ x y => rfl

theorem S_map {φ : W → V} (hφ : Function.Injective φ) (B : Finset (Sym2 W)) : ∀ χ : Prods W,
    S t (B.image (Sym2.map φ)) (χ.comp (restr φ)) * Fintype.card (W → ℤˣ) = S t B χ * Fintype.card (V → ℤˣ) := by
  induction B using Finset.induction_on with
  | empty =>
    intro χ
    have h : (∀ σ, (χ.comp (restr φ)) σ = 1) ↔ ∀ σ, χ σ = 1 := by
      constructor
      · intro h τ
        have := h (Function.extend φ τ 1)
        rwa [MonoidHom.comp_apply, show restr φ (Function.extend φ τ 1) = τ from funext fun w => hφ.extend_apply _ _ _] at this
      · intro h σ; exact h _
    rw [Finset.image_empty, S_empty, S_empty]
    simp only [h]
    split_ifs <;> ring
  | insert e B he ih =>
    intro χ
    have h1 : Sym2.map φ e ∉ B.image (Sym2.map φ) := by
      rw [Finset.mem_image]
      rintro ⟨f, hf, hfe⟩
      exact he (Sym2.map.injective hφ hfe ▸ hf)
    have h2 := ih χ
    have h3 := ih (χ * bd e)
    rw [MonoidHom.mul_comp, ← bd_map] at h3
    rw [Finset.image_insert, S_insert _ h1, S_insert _ he]
    linear_combination h2 + t * h3

/-- The correlations do not feel atoms without bonds, nor the names of the atoms. -/
theorem G_map (ht : 0 ≤ t) {φ : W → V} (hφ : Function.Injective φ) (B : Finset (Sym2 W)) (a b : W) :
    G t (B.image (Sym2.map φ)) (φ a) (φ b) = G t B a b := by
  have h1 := S_map (t := t) hφ B (at' a * at' b)
  have h2 := S_map (t := t) hφ B 1
  have c1 : (0 : ℝ) < Fintype.card (W → ℤˣ) := Nat.cast_pos.2 Fintype.card_pos
  have c2 : (0 : ℝ) < Fintype.card (V → ℤˣ) := Nat.cast_pos.2 Fintype.card_pos
  rw [G, G, div_eq_div_iff (S_one_pos _ ht).ne' (S_one_pos _ ht).ne']
  rw [show at' (φ a) * at' (φ b) = (at' a * at' b).comp (restr φ) from rfl, show (1 : Prods V) = (1 : Prods W).comp (restr φ) from rfl]
  refine mul_right_cancel₀ (mul_pos c1 c2).ne' ?_
  linear_combination (S t B 1 * Fintype.card (V → ℤˣ)) * h1 - (S t B (at' a * at' b) * Fintype.card (V → ℤˣ)) * h2

/-- **The finite test, general form.** For every bond `(x, y)` let there be a piece `F` around `y`, which does not use the bond `(x, y)`,
such that the sum over all ways to leave `F` is at most `lam < 1`. Then the sum of all correlations is bounded, however large the magnet is. -/
theorem criterion (ht : 0 ≤ t) (ht1 : t ≤ 1) (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (lam c : ℝ) (hl : lam < 1)
    (H : ∀ x y, s(x, y) ∈ E → ∃ F ⊆ E.erase s(x, y), ∑ z, G t F y z ≤ c ∧ exits (E.erase s(x, y)) F (fun u _ => t * G t F y u) ≤ lam) :
    ∀ x y, s(x, y) ∈ E → ∑ z, G t (E.erase s(x, y)) y z ≤ c / (1 - lam) := by
  intro x₁ y₁ h₁
  let P : Finset (V × V) := univ.filter fun p => s(p.1, p.2) ∈ E
  obtain ⟨⟨x, y⟩, hp, hmax⟩ := P.exists_max_image (fun p => ∑ z, G t (E.erase s(p.1, p.2)) p.2 z) ⟨(x₁, y₁), by simp [P, h₁]⟩
  have hxy : s(x, y) ∈ E := (Finset.mem_filter.1 hp).2
  set M := ∑ z, G t (E.erase s(x, y)) y z with hM
  have hM' : ∀ u v, s(u, v) ∈ E → ∑ z, G t (E.erase s(u, v)) v z ≤ M := fun u v h => hmax (u, v) (by simp [P, h])
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun z _ => G_nonneg _ ht _ _
  obtain ⟨F, hF, hc, hlam⟩ := H x y hxy
  set E' := E.erase s(x, y) with hE'
  have h1 : M ≤ ∑ z, G t F y z + ∑ z, exits E' F fun u v => t * G t F y u * G t (E'.erase s(u, v)) v z := by
    rw [hM, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z _ => leave ht ht1 _ E' F (fun e he => hE e (Finset.mem_of_mem_erase he)) hF rfl y z
  have h2 : (∑ z, exits E' F fun u v => t * G t F y u * G t (E'.erase s(u, v)) v z) =
      exits E' F fun u v => t * G t F y u * ∑ z, G t (E'.erase s(u, v)) v z := by
    simp only [exits]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs
    · rw [Finset.mul_sum]
    · exact Finset.sum_const_zero
  have h3 : (exits E' F fun u v => t * G t F y u * ∑ z, G t (E'.erase s(u, v)) v z) ≤ M * lam := by
    refine le_trans (exits_mono E' F (g := fun u _ => M * (t * G t F y u)) fun u v h => ?_) ?_
    · have h4 : s(u, v) ∈ E := Finset.mem_of_mem_erase (Finset.mem_sdiff.1 h).1
      have h5 : ∑ z, G t (E'.erase s(u, v)) v z ≤ M :=
        (Finset.sum_le_sum fun z _ => G_mono ht ht1 (Finset.erase_subset_erase _ (Finset.erase_subset _ _)) _ _).trans (hM' u v h4)
      rw [mul_comm M]
      exact mul_le_mul_of_nonneg_left h5 (mul_nonneg ht (G_nonneg _ ht _ _))
    · rw [← exits_mul]; exact mul_le_mul_of_nonneg_left hlam hM0
  have h6 : M ≤ c / (1 - lam) := by
    rw [le_div_iff₀ (by linarith)]
    rw [h2] at h1
    nlinarith
  exact (hM' x₁ y₁ h₁).trans h6

/-- The sum of all correlations with one atom, if every bond passes the finite test. -/
theorem criterion_sum (ht : 0 ≤ t) (ht1 : t ≤ 1) (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (C : ℝ)
    (H : ∀ x y, s(x, y) ∈ E → ∑ z, G t (E.erase s(x, y)) y z ≤ C) (a : V) :
    ∑ z, G t E a z ≤ 1 + #{y | s(a, y) ∈ E} * (t * C) := by
  have h1 : ∑ z, G t E a z ≤ ∑ z, ((if a = z then 1 else 0) + ∑ y, if s(a, y) ∈ E then t * G t (E.erase s(a, y)) y z else 0) :=
    Finset.sum_le_sum fun z _ => first_bond ht ht1 _ E hE a rfl z
  refine h1.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq univ a, if_pos (Finset.mem_univ a), Finset.sum_comm]
  refine add_le_add le_rfl ?_
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases h : s(a, y) ∈ E
  · simp only [if_pos h]
    rw [← Finset.mul_sum]
    simpa using mul_le_mul_of_nonneg_left (H a y h) ht
  · simp [h]

end Magnet

end CritFile

section LatticeFile
/-! ### 4. The lattice `ℤⁿ` and the finite test for a block of any shape -/

open Finset

namespace Magnet

/-- The atoms of the lattice in dimension `n` (for `n = 3`, the cubic lattice). -/
abbrev Zd (n : ℕ) := Fin n → ℤ

/-- The `2 n` directions. -/
abbrev Dir (n : ℕ) := Fin n × ℤˣ

variable {n : ℕ}

/-- The step in a direction. -/
def step (δ : Dir n) : Zd n := Pi.single δ.1 (δ.2 : ℤ)

/-- Two atoms are neighbours. -/
def Nb (x y : Zd n) : Prop := ∃ δ : Dir n, y = x + step δ

instance : DecidableRel (Nb (n := n)) := fun _ _ => inferInstanceAs (Decidable (∃ _, _))

theorem step_neg (i : Fin n) (s : ℤˣ) : step (i, -s) = -step (i, s) := by
  rw [step, step, ← Pi.single_neg]; simp

theorem Nb.symm {x y : Zd n} (h : Nb x y) : Nb y x := by
  obtain ⟨⟨i, s⟩, rfl⟩ := h
  exact ⟨(i, -s), by rw [step_neg]; abel⟩

theorem step_ne_zero (δ : Dir n) : step δ ≠ 0 := by
  intro h
  have := congrFun h δ.1
  simp [step] at this

theorem not_Nb_self (x : Zd n) : ¬ Nb x x := by
  rintro ⟨δ, h⟩
  exact step_ne_zero δ (by simpa using h.symm)

theorem step_injective : Function.Injective (step (n := n)) := by
  rintro ⟨i, s⟩ ⟨j, r⟩ h
  have h1 := congrFun h i
  by_cases hij : i = j
  · subst hij
    simp only [step, Pi.single_eq_same] at h1
    rw [Units.ext h1]
  · simp [step, Pi.single_eq_of_ne hij] at h1

/-- The bonds between the atoms of a finite set. -/
def bonds (A : Finset (Zd n)) : Finset (Sym2 A) :=
  univ.filter (· ∈ Sym2.fromRel (r := fun x y : A => Nb x.1 y.1) ⟨fun _ _ h => Nb.symm h⟩)

theorem mem_bonds {A : Finset (Zd n)} {x y : A} : s(x, y) ∈ bonds A ↔ Nb x.1 y.1 := by
  rw [bonds, Finset.mem_filter, Sym2.fromRel_prop]; simp

theorem bonds_not_diag (A : Finset (Zd n)) : ∀ e ∈ bonds A, ¬ e.IsDiag := by
  intro e he h
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_bonds] at he
    rw [Sym2.mk_isDiag_iff] at h
    exact not_Nb_self _ (h ▸ he)

/-- The symmetry of the lattice that moves `y` to `0` and the bond to `y` in the direction `δ` to the bond to `0` in the direction `(i₀, 1)`. -/
def turn (i₀ : Fin n) (δ : Dir n) (y v : Zd n) : Zd n :=
  fun j => (if j = i₀ then (δ.2 : ℤ) else 1) * (v (Equiv.swap i₀ δ.1 j) - y (Equiv.swap i₀ δ.1 j))

def turnDir (i₀ : Fin n) (δ ε : Dir n) : Dir n :=
  (Equiv.swap i₀ δ.1 ε.1, (if Equiv.swap i₀ δ.1 ε.1 = i₀ then δ.2 else 1) * ε.2)

theorem turn_self (i₀ : Fin n) (δ : Dir n) (y : Zd n) : turn i₀ δ y y = 0 := by
  funext j; simp [turn]

theorem turn_step (i₀ : Fin n) (δ ε : Dir n) (y v : Zd n) : turn i₀ δ y (v + step ε) = turn i₀ δ y v + step (turnDir i₀ δ ε) := by
  funext j
  obtain ⟨k, r⟩ := ε
  simp only [turn, turnDir, step, Pi.add_apply]
  by_cases h : j = Equiv.swap i₀ δ.1 k
  · subst h
    rw [Equiv.swap_apply_self, Pi.single_eq_same, Pi.single_eq_same]
    split_ifs <;> simp <;> ring
  · have h' : Equiv.swap i₀ δ.1 j ≠ k := fun h' => h (by rw [← h', Equiv.swap_apply_self])
    rw [Pi.single_eq_of_ne h', Pi.single_eq_of_ne h]
    ring

theorem turnDir_self (i₀ : Fin n) (δ : Dir n) : turnDir i₀ δ δ = (i₀, 1) := by
  simp [turnDir]

theorem turn_back (i₀ : Fin n) (δ : Dir n) (x : Zd n) : turn i₀ δ (x + step δ) x = step (i₀, -1) := by
  have h := turn_step i₀ δ δ (x + step δ) x
  rw [turn_self, turnDir_self] at h
  rw [step_neg]
  exact eq_neg_of_add_eq_zero_left h.symm

theorem turn_injective (i₀ : Fin n) (δ : Dir n) (y : Zd n) : Function.Injective (turn i₀ δ y) := by
  intro v w h
  funext j
  have h1 := congrFun h (Equiv.swap i₀ δ.1 j)
  simp only [turn, Equiv.swap_apply_self] at h1
  split_ifs at h1 with h2
  · have h3 : (δ.2 : ℤ) ≠ 0 := δ.2.ne_zero
    have := mul_left_cancel₀ h3 h1
    linarith
  · linarith

theorem turnDir_injective (i₀ : Fin n) (δ : Dir n) : Function.Injective (turnDir i₀ δ) := by
  rintro ⟨k, r⟩ ⟨l, q⟩ h
  simp only [turnDir, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hkl := (Equiv.swap i₀ δ.1).injective h1
  subst hkl
  rw [Prod.mk.injEq]
  exact ⟨rfl, mul_left_cancel h2⟩

/-- A block: a finite set `B` of atoms that holds `0`. The bond from `0` in the direction `-i₀` is taken away. -/
def blockBonds (B : Finset (Zd n)) (i₀ : Fin n) : Finset (Sym2 B) :=
  (bonds B).filter fun e => e.map Subtype.val ≠ s(0, step (i₀, -1))

/-- The number of directions in which one can leave the block at the atom `w` (without the bond that was taken away). -/
def ways (B : Finset (Zd n)) (i₀ : Fin n) (w : Zd n) : ℕ := #{δ : Dir n | w + step δ ∉ B ∧ ¬ (w = 0 ∧ δ = (i₀, -1))}

/-- The number of the finite test: the sum over all ways to leave the block. -/
noncomputable def test (t : ℝ) (B : Finset (Zd n)) (h0 : (0 : Zd n) ∈ B) (i₀ : Fin n) : ℝ :=
  ∑ w : B, ways B i₀ w.1 * (t * G t (blockBonds B i₀) ⟨0, h0⟩ w)

variable {t : ℝ}

/-- The block, laid around the atom `y` of the magnet `A` against the bond `(x, y)`. -/
theorem piece (ht : 0 ≤ t) (ht1 : t ≤ 1) (B : Finset (Zd n)) (h0 : (0 : Zd n) ∈ B) (i₀ : Fin n) (A : Finset (Zd n)) (x y : A)
    (hxy : s(x, y) ∈ bonds A) : ∃ F ⊆ (bonds A).erase s(x, y), ∑ z, G t F y z ≤ ∑ w, G t (blockBonds B i₀) ⟨0, h0⟩ w ∧
      exits ((bonds A).erase s(x, y)) F (fun u _ => t * G t F y u) ≤ test t B h0 i₀ := by
  obtain ⟨δ, hδ⟩ := mem_bonds.1 hxy
  set h : Zd n → Zd n := turn i₀ δ y.1 with hh
  have hinj : Function.Injective h := turn_injective _ _ _
  have hy : h y.1 = 0 := turn_self _ _ _
  have hx : h x.1 = step (i₀, -1) := by rw [hh, hδ]; exact turn_back _ _ _
  have hst : ∀ v ε, h (v + step ε) = h v + step (turnDir i₀ δ ε) := fun v ε => turn_step _ _ _ _ _
  have hnb : ∀ u v, Nb u v → Nb (h u) (h v) := by rintro u v ⟨ε, rfl⟩; exact ⟨_, hst u ε⟩
  let V' := {u : A // h u.1 ∈ B}
  let ι : V' → A := Subtype.val
  let ψ : V' → B := fun u => ⟨h u.1.1, u.2⟩
  have hι : Function.Injective ι := Subtype.val_injective
  have hψ : Function.Injective ψ := fun u v huv => Subtype.ext (Subtype.ext (hinj (congrArg Subtype.val huv)))
  let F' : Finset (Sym2 V') := univ.filter fun e => e.map ι ∈ (bonds A).erase s(x, y)
  let y' : V' := ⟨y, by rw [hy]; exact h0⟩
  have hψy : ψ y' = ⟨0, h0⟩ := Subtype.ext hy
  set F := F'.image (Sym2.map ι) with hF
  have hmemF : ∀ u v : V', s(ι u, ι v) ∈ (bonds A).erase s(x, y) → s(ι u, ι v) ∈ F := fun u v h1 =>
    Finset.mem_image.2 ⟨s(u, v), Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, rfl⟩
  have hsub : F'.image (Sym2.map ψ) ⊆ blockBonds B i₀ := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
    have hf' := (Finset.mem_filter.1 hf).2
    induction f using Sym2.ind with
    | _ u v =>
      rw [Sym2.map_mk, Finset.mem_erase, mem_bonds] at hf'
      rw [blockBonds, Finset.mem_filter, Sym2.map_mk, mem_bonds]
      refine ⟨hnb _ _ hf'.2, fun h1 => hf'.1 ?_⟩
      rw [Sym2.map_mk, Sym2.eq_iff] at h1
      rw [Sym2.eq_iff]
      rcases h1 with ⟨a, b⟩ | ⟨a, b⟩
      · right; exact ⟨Subtype.ext (hinj (a.trans hy.symm)), Subtype.ext (hinj (b.trans hx.symm))⟩
      · left; exact ⟨Subtype.ext (hinj (a.trans hx.symm)), Subtype.ext (hinj (b.trans hy.symm))⟩
  -- inside the block the correlations are at most those of the full block
  have hin : ∀ u : V', G t F y (ι u) ≤ G t (blockBonds B i₀) ⟨0, h0⟩ (ψ u) := fun u => by
    rw [← hψy, hF, show y = ι y' from rfl, G_map ht hι, ← G_map ht hψ]
    exact G_mono ht ht1 hsub _ _
  -- outside of the block there is no correlation
  have hout : ∀ u : A, h u.1 ∉ B → G t F y u = 0 := fun u hu => by
    rw [G_comm]
    refine G_isolated F u y (fun e he hue => ?_) (fun huy => hu (by rw [huy, hy]; exact h0))
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨v, _, hv⟩ := Sym2.mem_map.1 hue
    exact hu (hv ▸ v.2)
  -- a sum over the atoms of the magnet is a sum over the block
  have hsum : ∀ (f : A → ℝ) (g : B → ℝ), (∀ w, 0 ≤ g w) → (∀ u : A, h u.1 ∉ B → f u = 0) → (∀ u : V', f (ι u) ≤ g (ψ u)) → ∑ u, f u ≤ ∑ w, g w := by
    intro f g hg hf hfg
    calc ∑ u, f u = ∑ u : V', f (ι u) := by
          rw [← Finset.sum_subset (Finset.subset_univ (univ.filter fun u : A => h u.1 ∈ B)) fun u _ hu => hf u fun h' =>
            hu (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)]
          exact Finset.sum_subtype _ (fun u => by simp) f
      _ ≤ ∑ u : V', g (ψ u) := Finset.sum_le_sum fun u _ => hfg u
      _ = ∑ w ∈ univ.image ψ, g w := (Finset.sum_image fun a _ b _ hab => hψ hab).symm
      _ ≤ ∑ w, g w := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun w _ _ => hg w
  refine ⟨F, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
    exact (Finset.mem_filter.1 hf).2
  · exact hsum _ _ (fun w => G_nonneg _ ht _ _) hout hin
  · rw [exits, test]
    refine hsum (fun u => ∑ v, if s(u, v) ∈ (bonds A).erase s(x, y) \ F then t * G t F y u else 0) _
      (fun w => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg ht (G_nonneg _ ht _ _))) (fun u hu => ?_) fun u => ?_
    · refine Finset.sum_eq_zero fun v _ => ?_
      rw [hout u hu, mul_zero, ite_self]
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : #{v | s(ι u, v) ∈ (bonds A).erase s(x, y) \ F} ≤ ways B i₀ (ψ u).1 := by
        -- the direction of a bond that leaves the block
        have hd : ∀ v : A, s(ι u, v) ∈ (bonds A).erase s(x, y) \ F → ∃ ε : Dir n, v.1 = (ι u).1 + step ε := fun v hv =>
          mem_bonds.1 (Finset.mem_of_mem_erase (Finset.mem_sdiff.1 hv).1)
        have : Nonempty (Dir n) := ⟨(i₀, 1)⟩
        choose! ε hε using hd
        refine Finset.card_le_card_of_injOn (fun v => turnDir i₀ δ (ε v)) (fun v hv => ?_) fun v hv w hw hvw => ?_
        · have hv' := (Finset.mem_filter.1 hv).2
          have h1 := hε v hv'
          have h2 : h v.1 = h (ι u).1 + step (turnDir i₀ δ (ε v)) := by rw [h1]; exact hst _ _
          refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩)
          · intro h3
            have h4 : h v.1 ∈ B := by rw [h2]; exact h3
            exact (Finset.mem_sdiff.1 hv').2 (hmemF u ⟨v, h4⟩ (Finset.mem_sdiff.1 hv').1)
          · rintro ⟨h3, h4⟩
            have h5 : ι u = y := Subtype.ext (hinj ((show h (ι u).1 = 0 from h3).trans hy.symm))
            have h6 : v = x := by
              refine Subtype.ext (hinj ?_)
              rw [h2, hx, show turnDir i₀ δ (ε v) = (i₀, -1) from h4, show h (ι u).1 = 0 from h3, zero_add]
            refine (Finset.mem_erase.1 (Finset.mem_sdiff.1 hv').1).1 ?_
            rw [h5, h6, Sym2.eq_swap]
        · have h1 := hε v (Finset.mem_filter.1 hv).2
          have h2 := hε w (Finset.mem_filter.1 hw).2
          exact Subtype.ext (by rw [h1, h2, turnDir_injective _ _ hvw])
      exact mul_le_mul (Nat.cast_le.2 hcard) (mul_le_mul_of_nonneg_left (hin u) ht) (mul_nonneg ht (G_nonneg _ ht _ _)) (Nat.cast_nonneg _)

/-- **The finite test.** If the number `test t B` of one finite block `B` is below `1`, then at the temperature given by `t` and at every higher
temperature the sum of all correlations of an atom stays below a fixed bound, for every finite piece `A` of the lattice, of any size and shape. -/
theorem finite_test {t' : ℝ} (ht' : 0 ≤ t') (htt : t' ≤ t) (ht1 : t ≤ 1) (B : Finset (Zd n)) (h0 : (0 : Zd n) ∈ B) (i₀ : Fin n) (hB : test t B h0 i₀ < 1)
    (A : Finset (Zd n)) (a : A) :
    ∑ z, G t' (bonds A) a z ≤ 1 + 2 * n * (t * ((∑ w, G t (blockBonds B i₀) ⟨0, h0⟩ w) / (1 - test t B h0 i₀))) := by
  have ht : 0 ≤ t := ht'.trans htt
  have h1 := criterion ht ht1 (bonds A) (bonds_not_diag A) (test t B h0 i₀) (∑ w, G t (blockBonds B i₀) ⟨0, h0⟩ w) hB
    fun x y hxy => piece ht ht1 B h0 i₀ A x y hxy
  have h2 := criterion_sum ht ht1 (bonds A) (bonds_not_diag A) _ h1 a
  refine (Finset.sum_le_sum fun z _ => G_mono_t _ ht' htt ht1 a z).trans (h2.trans ?_)
  have h3 : #{y | s(a, y) ∈ bonds A} ≤ 2 * n := by
    have hd : ∀ v : A, s(a, v) ∈ bonds A → ∃ ε : Dir n, v.1 = a.1 + step ε := fun v hv => mem_bonds.1 hv
    have : Nonempty (Dir n) := ⟨(i₀, 1)⟩
    choose! ε hε using hd
    have h4 : Fintype.card (Dir n) = 2 * n := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_units_int, mul_comm]
    rw [← h4, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn ε (fun v _ => Finset.mem_coe.2 (Finset.mem_univ _)) fun v hv w hw hvw => ?_
    have h5 := hε v (Finset.mem_filter.1 hv).2
    have h6 := hε w (Finset.mem_filter.1 hw).2
    exact Subtype.ext (by rw [h5, h6, hvw])
  have h5 : 0 ≤ t * ((∑ w, G t (blockBonds B i₀) ⟨0, h0⟩ w) / (1 - test t B h0 i₀)) :=
    mul_nonneg ht (div_nonneg (Finset.sum_nonneg fun w _ => G_nonneg _ ht _ _) (by linarith))
  have h6 : ((#{y | s(a, y) ∈ bonds A} : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast h3
  linarith [mul_le_mul_of_nonneg_right h6 h5]

end Magnet

end LatticeFile
