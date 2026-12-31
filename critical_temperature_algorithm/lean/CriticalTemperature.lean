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
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.ZMod.Basic

/-!
# Two finite tests for the critical temperature of the three-dimensional magnet

This file belongs to the paper "A polynomial-time algorithm for the critical temperature of the three-dimensional Ising model"
by Viet Dang, Dresden, Germany.

The Ising magnet: every atom of the lattice `ℤⁿ` carries a spin `σ_x = ±1`, and a state has the weight `exp (K Σ σ_x σ_y)`, where the sum runs
over the bonds. The number `K` is the inverse temperature. The magnet is magnetic for `K > K_c` and not magnetic for `K < K_c`.

What is proved here:

* `Magnet.finite_test_corr`  the warm side. One finite block of atoms whose number `test t B` is below `1` bounds the sum of all correlations of an
  atom, for every finite piece of the lattice `ℤⁿ`, of any size and shape, at every temperature with `tanh K ≤ t`. So `K_c` is not below this `K`.
* `Magnet.cubic_lattice`     the cube of eight atoms passes the test. So the three-dimensional magnet is not magnetic for `K ≤ 0.2045`.
* `Magnet.infrared`          the cold side. The infrared bound of Fröhlich, Simon and Spencer in the sharper form with the correlation of the two
  spins of each bond, for every magnet in which every bond has a mirror.
* `Magnet.torus_infrared_exp`  the same for the torus with an even number of atoms in each direction, in the usual form with `exp (K Σ σ_x σ_y)`.

All of this follows from Lean's own axioms alone (see the last lines). There is no `sorry`.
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

section CubeFile
/-! ### 5. The test for the cube of eight atoms, and the critical temperature -/

open Finset

namespace Magnet

/-- The sum over all states of `n` atoms, one atom at a time (a form that Lean's kernel can calculate). -/
def sumAll : (n : ℕ) → ((Fin n → ℤˣ) → ℤ) → ℤ
  | 0, f => f Fin.elim0
  | n + 1, f => sumAll n (fun σ => f (Fin.cons 1 σ)) + sumAll n (fun σ => f (Fin.cons (-1) σ))

theorem sumAll_eq (n : ℕ) : ∀ f : (Fin n → ℤˣ) → ℤ, sumAll n f = ∑ σ, f σ := by
  induction n with
  | zero => intro f; rw [sumAll, Fintype.sum_unique]; congr 1
  | succ n ih =>
    intro f
    rw [sumAll, ih, ih, ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1) => ℤˣ) f, Fintype.sum_prod_type]
    have : (univ : Finset ℤˣ) = {1, -1} := by decide
    rw [this, Finset.sum_pair (by decide)]
    rfl

/-- The twelve bonds of a cube with the atoms `0, …, 7`. -/
def cubeList : List (Fin 8 × Fin 8) :=
  [(0, 1), (2, 3), (4, 5), (6, 7), (0, 2), (1, 3), (4, 6), (5, 7), (0, 4), (1, 5), (2, 6), (3, 7)]

def cube8 : Finset (Sym2 (Fin 8)) := (cubeList.map fun p => s(p.1, p.2)).toFinset

/-- The weight of a state, multiplied by `q ^ 12`, for `t = p / q`. -/
def weight (p q : ℤ) (σ : Fin 8 → ℤˣ) : ℤ := (cubeList.map fun e => q + p * ((σ e.1 : ℤ) * (σ e.2 : ℤ))).prod

theorem prod_scale {α : Type*} (x : α → ℝ) (p q : ℝ) (hq : q ≠ 0) (L : List α) :
    (L.map fun e => 1 + p / q * x e).prod * q ^ L.length = (L.map fun e => q + p * x e).prod := by
  induction L with
  | nil => simp
  | cons e L ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, List.length_cons, ← ih, pow_succ]
    field_simp

theorem S_cube8 (p q : ℤ) (hq : q ≠ 0) (χ : Prods (Fin 8)) :
    S ((p : ℝ) / q) cube8 χ * (q : ℝ) ^ 12 = ((∑ σ, ((χ σ : ℤˣ) : ℤ) * weight p q σ : ℤ) : ℝ) := by
  have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.2 hq
  rw [S, Finset.sum_mul, Int.cast_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Int.cast_mul, mul_assoc]
  congr 1
  have hnd : (cubeList.map fun p => s(p.1, p.2)).Nodup := by decide
  have h1 : ∏ e ∈ cube8, (1 + (p : ℝ) / q * sp (bd e σ)) =
      (cubeList.map fun e => 1 + (p : ℝ) / q * (((σ e.1 : ℤ) : ℝ) * ((σ e.2 : ℤ) : ℝ))).prod := by
    rw [cube8, List.prod_toFinset _ hnd, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun e _ => ?_)
    rw [Function.comp_apply, bd_mk, MonoidHom.mul_apply, sp_mul]; rfl
  rw [h1, show (12 : ℕ) = cubeList.length from rfl, prod_scale _ _ _ hq', weight, Int.cast_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun e _ => ?_)
  rw [Function.comp_apply]; push_cast; ring

/-- The cube `{0, 1}³` in the lattice. -/
def corner (i : Fin 8) : Zd 3 := ![(i.val % 2 : ℕ), (i.val / 2 % 2 : ℕ), (i.val / 4 : ℕ)]

def cube : Finset (Zd 3) := univ.image corner

theorem zero_mem_cube : (0 : Zd 3) ∈ cube := by decide

def cornerIn (i : Fin 8) : cube := ⟨corner i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

theorem cornerIn_injective : Function.Injective cornerIn := by
  intro i j h
  have : corner i = corner j := congrArg Subtype.val h
  revert i j; decide

theorem cornerIn_surjective : Function.Surjective cornerIn := by
  rintro ⟨x, hx⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
  exact ⟨i, rfl⟩

theorem cube_bonds : cube8.image (Sym2.map cornerIn) = blockBonds cube 0 := by decide +kernel

theorem cube_ways : ∀ i : Fin 8, ways cube 0 (corner i) = if i = 0 then 2 else 3 := by decide +kernel

/-- The kernel of Lean adds up the `256` states of the cube. -/
theorem cube_number : 2017 * sumAll 8 (fun σ => (2 + 3 * ∑ i : Fin 7, ((σ 0 : ℤ) * (σ i.succ : ℤ))) * weight 2017 10000 σ) <
    10000 * sumAll 8 (fun σ => weight 2017 10000 σ) := by decide +kernel

theorem cast_comb (a : ℤ) (b : Fin 7 → ℤ) : ((2 * a + 3 * ∑ i, b i : ℤ) : ℝ) = 2 * (a : ℝ) + 3 * ∑ i, (b i : ℝ) := by
  push_cast; rfl

/-- **The cube passes the test** at `t = 0.2017`. -/
theorem cube_test : test (2017 / 10000) cube zero_mem_cube 0 < 1 := by
  set t : ℝ := 2017 / 10000 with ht'
  have ht : 0 ≤ t := by rw [ht']; norm_num
  have ht2 : t = ((2017 : ℤ) : ℝ) / ((10000 : ℤ) : ℝ) := by rw [ht']; norm_num
  have hq : (10000 : ℤ) ≠ 0 := by norm_num
  have hb : Function.Bijective cornerIn := ⟨cornerIn_injective, cornerIn_surjective⟩
  have h1 : test t cube zero_mem_cube 0 = ∑ i : Fin 8, (if i = 0 then 2 else 3) * (t * G t cube8 0 i) := by
    rw [test, ← Equiv.sum_comp (Equiv.ofBijective _ hb)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Equiv.ofBijective_apply, show (cornerIn i).1 = corner i from rfl, cube_ways, ← cube_bonds,
      show (⟨0, zero_mem_cube⟩ : cube) = cornerIn 0 from Subtype.ext (by decide), G_map ht cornerIn_injective]
    split_ifs <;> norm_num
  have hD := S_one_pos cube8 ht
  have h2 : test t cube zero_mem_cube 0 * S t cube8 1 = t * (2 * S t cube8 1 + 3 * ∑ i : Fin 7, S t cube8 (at' 0 * at' i.succ)) := by
    rw [h1, Fin.sum_univ_succ, if_pos rfl, G_self _ ht]
    simp only [Fin.succ_ne_zero, if_false]
    have h3 : ∀ i : Fin 7, 3 * (t * G t cube8 0 i.succ) * S t cube8 1 = 3 * t * S t cube8 (at' 0 * at' i.succ) := fun i => by
      rw [G]; field_simp
    rw [add_mul, Finset.sum_mul, Finset.sum_congr rfl fun i _ => h3 i, ← Finset.mul_sum]
    ring
  have h4 : ∀ χ, S t cube8 χ * ((10000 : ℤ) : ℝ) ^ 12 = ((∑ σ, ((χ σ : ℤˣ) : ℤ) * weight 2017 10000 σ : ℤ) : ℝ) := fun χ => by
    rw [ht2]; exact S_cube8 _ _ hq χ
  have h5 : (2 * S t cube8 1 + 3 * ∑ i : Fin 7, S t cube8 (at' 0 * at' i.succ)) * ((10000 : ℤ) : ℝ) ^ 12 =
      ((sumAll 8 (fun σ => (2 + 3 * ∑ i : Fin 7, ((σ 0 : ℤ) * (σ i.succ : ℤ))) * weight 2017 10000 σ) : ℤ) : ℝ) := by
    have e2 : (2 * S t cube8 1 + 3 * ∑ i : Fin 7, S t cube8 (at' 0 * at' i.succ)) * ((10000 : ℤ) : ℝ) ^ 12 =
        ((2 * (∑ σ, (((1 : Prods (Fin 8)) σ : ℤˣ) : ℤ) * weight 2017 10000 σ) +
          3 * ∑ i : Fin 7, ∑ σ, (((at' (0 : Fin 8) * at' i.succ) σ : ℤˣ) : ℤ) * weight 2017 10000 σ : ℤ) : ℝ) := by
      rw [cast_comb, ← h4 1]
      simp only [← h4]
      rw [← Finset.sum_mul]
      ring
    rw [e2, sumAll_eq]
    refine congrArg Int.cast ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_mul, MonoidHom.one_apply]
    have : ∀ i : Fin 7, (((at' (0 : Fin 8) * at' i.succ) σ : ℤˣ) : ℤ) = (σ 0 : ℤ) * (σ i.succ : ℤ) := fun i => by
      rw [MonoidHom.mul_apply, Units.val_mul]; rfl
    simp only [this]
    push_cast
    ring
  have h6 : S t cube8 1 * ((10000 : ℤ) : ℝ) ^ 12 = ((sumAll 8 (fun σ => weight 2017 10000 σ) : ℤ) : ℝ) := by
    rw [h4, sumAll_eq]
    simp
  have h7 : ((2017 * sumAll 8 (fun σ => (2 + 3 * ∑ i : Fin 7, ((σ 0 : ℤ) * (σ i.succ : ℤ))) * weight 2017 10000 σ) : ℤ) : ℝ) <
      ((10000 * sumAll 8 (fun σ => weight 2017 10000 σ) : ℤ) : ℝ) := Int.cast_lt.2 cube_number
  rw [Int.cast_mul, Int.cast_mul, ← h5, ← h6] at h7
  have h8 : (0 : ℝ) < ((10000 : ℤ) : ℝ) ^ 12 := by positivity
  have h9 : test t cube zero_mem_cube 0 * S t cube8 1 < 1 * S t cube8 1 := by
    rw [h2, one_mul]
    refine lt_of_mul_lt_mul_right (a := ((10000 : ℤ) : ℝ) * ((10000 : ℤ) : ℝ) ^ 12) ?_ (by positivity)
    have e1 : t * ((10000 : ℤ) : ℝ) = ((2017 : ℤ) : ℝ) := by rw [ht2]; field_simp
    calc _ = (t * ((10000 : ℤ) : ℝ)) * ((2 * S t cube8 1 + 3 * ∑ i : Fin 7, S t cube8 (at' 0 * at' i.succ)) * ((10000 : ℤ) : ℝ) ^ 12) := by ring
      _ = ((2017 : ℤ) : ℝ) * ((2 * S t cube8 1 + 3 * ∑ i : Fin 7, S t cube8 (at' 0 * at' i.succ)) * ((10000 : ℤ) : ℝ) ^ 12) := by rw [e1]
      _ < _ := h7
      _ = _ := by ring
  exact lt_of_mul_lt_mul_right h9 hD.le

end Magnet

end CubeFile

section WarmFile
/-! ### The warm side in the usual form -/

open Finset

namespace Magnet

variable {n : ℕ}

/-- The correlation `⟨σ_a σ_z⟩` of the Ising magnet with the atoms `A ⊂ ℤⁿ` and free walls, in the usual form with the weight `exp (K Σ σ_x σ_y)`. -/
noncomputable def corr (K : ℝ) (A : Finset (Zd n)) (a z : A) : ℝ :=
  (∑ σ : A → ℤˣ, sp (σ a) * sp (σ z) * Real.exp (K * ∑ e ∈ bonds A, sp (bd e σ))) / ∑ σ : A → ℤˣ, Real.exp (K * ∑ e ∈ bonds A, sp (bd e σ))

theorem exp_spin (K : ℝ) (x : ℤˣ) : Real.exp (K * sp x) = Real.cosh K * (1 + Real.tanh K * sp x) := by
  have h : Real.cosh K ≠ 0 := (Real.cosh_pos K).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  rcases sp_cases x with h1 | h1 <;> rw [h1]
  · rw [mul_one, mul_one, mul_add, mul_one, mul_div_cancel₀ _ h, Real.cosh_add_sinh]
  · rw [mul_neg_one, mul_neg_one, mul_add, mul_one, mul_neg, mul_div_cancel₀ _ h, ← sub_eq_add_neg, Real.cosh_sub_sinh]

theorem corr_eq (K : ℝ) (A : Finset (Zd n)) (a z : A) : corr K A a z = G (Real.tanh K) (bonds A) a z := by
  have h : ∀ σ : A → ℤˣ, Real.exp (K * ∑ e ∈ bonds A, sp (bd e σ)) = Real.cosh K ^ #(bonds A) * ∏ e ∈ bonds A, (1 + Real.tanh K * sp (bd e σ)) := fun σ => by
    rw [Finset.mul_sum, Real.exp_sum, Finset.prod_congr rfl fun e _ => exp_spin K (bd e σ), Finset.prod_mul_distrib, Finset.prod_const]
  have hc : Real.cosh K ^ #(bonds A) ≠ 0 := pow_ne_zero _ (Real.cosh_pos K).ne'
  have h1 : ∑ σ : A → ℤˣ, sp (σ a) * sp (σ z) * Real.exp (K * ∑ e ∈ bonds A, sp (bd e σ)) = Real.cosh K ^ #(bonds A) * S (Real.tanh K) (bonds A) (at' a * at' z) := by
    rw [S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [h, MonoidHom.mul_apply, sp_mul]
    simp only [at', Pi.evalMonoidHom_apply]
    ring
  have h2 : ∑ σ : A → ℤˣ, Real.exp (K * ∑ e ∈ bonds A, sp (bd e σ)) = Real.cosh K ^ #(bonds A) * S (Real.tanh K) (bonds A) 1 := by
    rw [S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [h, MonoidHom.one_apply, sp_one, one_mul]
  rw [corr, h1, h2, G, mul_div_mul_left _ _ hc]

theorem tanh_le {K : ℝ} (hK : K ≤ 0.2045) : Real.tanh K ≤ 2017 / 10000 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos K), Real.sinh_eq, Real.cosh_eq]
  have h1 : Real.exp (2 * K) ≤ 1.50532 := by
    refine (Real.exp_le_exp.2 (show 2 * K ≤ 0.409 by linarith)).trans ?_
    refine (Real.exp_bound' (x := 0.409) (by norm_num) (by norm_num) (n := 8) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h2 : Real.exp K = Real.exp (2 * K) * Real.exp (-K) := by rw [← Real.exp_add]; congr 1; ring
  have h3 := Real.exp_pos (-K)
  rw [h2]
  nlinarith

theorem tanh_nonneg {K : ℝ} (hK : 0 ≤ K) : 0 ≤ Real.tanh K := by
  rw [Real.tanh_eq_sinh_div_cosh]
  refine div_nonneg ?_ (Real.cosh_pos K).le
  rw [Real.sinh_eq]
  have := Real.exp_le_exp.2 (show -K ≤ K by linarith)
  linarith

/-- **The finite test decides, in the usual form.** One finite block `B` with `test t B < 1` bounds the sum of all correlations for every
finite piece of the lattice `ℤⁿ` at every temperature with `tanh K ≤ t`. -/
theorem finite_test_corr {t : ℝ} (ht1 : t ≤ 1) (B : Finset (Zd n)) (h0 : (0 : Zd n) ∈ B) (i₀ : Fin n) (hB : test t B h0 i₀ < 1) :
    ∃ C : ℝ, ∀ K : ℝ, 0 ≤ K → Real.tanh K ≤ t → ∀ (A : Finset (Zd n)) (a : A), ∑ z, corr K A a z ≤ C :=
  ⟨_, fun K hK hKt A a => by
    simp only [corr_eq]
    exact finite_test (tanh_nonneg hK) hKt ht1 B h0 i₀ hB A a⟩

/-- **The three-dimensional magnet is not magnetic for `K ≤ 0.2045`.** For every finite piece of the cubic lattice, however large, the sum of
all correlations of an atom is below one fixed number. So the critical temperature satisfies `K_c ≥ 0.2045`. -/
theorem cubic_lattice : ∃ C : ℝ, ∀ K : ℝ, 0 ≤ K → K ≤ 0.2045 → ∀ (A : Finset (Zd 3)) (a : A), ∑ z, corr K A a z ≤ C := by
  obtain ⟨C, hC⟩ := finite_test_corr (by norm_num) cube zero_mem_cube 0 cube_test
  exact ⟨C, fun K hK hK' => hC K hK (tanh_le hK')⟩

end Magnet

end WarmFile

section MirrorFile
/-! ### 6. Mirrors: the largest weight belongs to the magnet without a twist

Every atom `x` gets an angle `h x`. The weight of a bond between `x` and `y` is `cos (ω (σ_x - σ_y) + h x - h y)`; for `h = 0` this is the
usual weight of the bond, `1` for equal and `cos 2ω` for opposite spins. A mirror cuts the magnet into two halves, and every bond that
crosses the cut joins an atom with its mirror image. The rule `cos (a - b) = cos a cos b + sin a sin b` and the inequality of Cauchy and
Schwarz give `Z(h)² ≤ Z(h₁) Z(h₂)`, where `h₁` and `h₂` are the two mirror-symmetric versions of `h`.
-/

open Finset

namespace Magnet

/-- The inequality of Cauchy and Schwarz at the mirror: `f` and `g` are the weights of the two halves, `a` and `b` the angles at the cut. -/
theorem mirror_sum {ι Ω : Type*} [Fintype Ω] [DecidableEq ι] (X : Finset ι) (f g : Ω → ℝ) (a b : ι → Ω → ℝ) :
    (∑ σ, ∑ τ, f σ * g τ * ∏ i ∈ X, Real.cos (a i σ - b i τ)) ^ 2 ≤
      (∑ σ, ∑ τ, f σ * f τ * ∏ i ∈ X, Real.cos (a i σ - a i τ)) * ∑ σ, ∑ τ, g σ * g τ * ∏ i ∈ X, Real.cos (b i σ - b i τ) := by
  -- the product of the crossing bonds is a sum of products of one factor for each half
  let c : (ι → Ω → ℝ) → Finset ι → Ω → ℝ := fun u D σ => (∏ i ∈ D, Real.cos (u i σ)) * ∏ i ∈ X \ D, Real.sin (u i σ)
  have h1 : ∀ (u v : ι → Ω → ℝ) (σ τ : Ω), ∏ i ∈ X, Real.cos (u i σ - v i τ) = ∑ D ∈ X.powerset, c u D σ * c v D τ := by
    intro u v σ τ
    simp only [Real.cos_sub]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun D _ => ?_
    simp only [c]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  have h2 : ∀ (p q : Ω → ℝ) (u v : ι → Ω → ℝ), ∑ σ, ∑ τ, p σ * q τ * ∏ i ∈ X, Real.cos (u i σ - v i τ) =
      ∑ D ∈ X.powerset, (∑ σ, p σ * c u D σ) * ∑ τ, q τ * c v D τ := by
    intro p q u v
    simp only [h1, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun σ _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => by ring
  rw [h2, h2, h2]
  have := Finset.sum_mul_sq_le_sq_mul_sq X.powerset (fun D => ∑ σ, f σ * c a D σ) fun D => ∑ τ, g τ * c b D τ
  simpa only [sq] using this

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A function of a bond, from a symmetric function of its two ends. -/
def onBond {α β : Type*} (d : α → α → β) (hd : ∀ a b, d a b = d b a) (u : V → α) : Sym2 V → β :=
  Sym2.lift ⟨fun x y => d (u x) (u y), fun _ _ => hd _ _⟩

omit [Fintype V] [DecidableEq V] in
theorem onBond_mk {α β : Type*} (d : α → α → β) (hd : ∀ a b, d a b = d b a) (u : V → α) (x y : V) : onBond d hd u s(x, y) = d (u x) (u y) := rfl

/-- A mirror for the bonds `E`: `θ` exchanges the half `P` with the other half, and a bond between the two halves joins an atom with its mirror image. -/
structure Mirror (E : Finset (Sym2 V)) where
  θ : V → V
  P : V → Prop
  dec : DecidablePred P
  inv : ∀ x, θ (θ x) = x
  swap : ∀ x, P (θ x) ↔ ¬ P x
  bond : ∀ e ∈ E, e.map θ ∈ E
  cross : ∀ x y, s(x, y) ∈ E → P x → ¬ P y → y = θ x

namespace Mirror

variable {E : Finset (Sym2 V)} (m : Mirror E)

instance : DecidablePred m.P := m.dec

/-- The bonds inside the half `P`. -/
def inner : Finset (Sym2 V) := E.filter fun e => ∀ x ∈ e, m.P x

/-- The atoms of the half `P` with a bond to their mirror image. -/
def cut : Finset V := univ.filter fun x => m.P x ∧ s(x, m.θ x) ∈ E

omit [Fintype V] [DecidableEq V] in
theorem θ_injective : Function.Injective m.θ := fun x y h => by rw [← m.inv x, h, m.inv]

omit [Fintype V] [DecidableEq V] in
theorem map_map (e : Sym2 V) : (e.map m.θ).map m.θ = e := by
  induction e using Sym2.ind with
  | _ x y => rw [Sym2.map_mk, Sym2.map_mk, m.inv, m.inv]

/-- The bonds are: those inside the half, their mirror images, and those through the mirror. -/
theorem parts : E = m.inner ∪ m.inner.image (Sym2.map m.θ) ∪ m.cut.image fun x => s(x, m.θ x) := by
  ext e
  constructor
  · intro he
    induction e using Sym2.ind with
    | _ x y =>
      by_cases hx : m.P x <;> by_cases hy : m.P y
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨he, fun z hz => ?_⟩))
        rcases Sym2.mem_iff.1 hz with rfl | rfl <;> assumption
      · have := m.cross x y he hx hy
        subst this
        exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx, he⟩, rfl⟩)
      · have := m.cross y x (Sym2.eq_swap ▸ he) hy hx
        subst this
        exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy, Sym2.eq_swap ▸ he⟩, Sym2.eq_swap⟩)
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨s(x, y).map m.θ, Finset.mem_filter.2 ⟨m.bond _ he, fun z hz => ?_⟩, m.map_map _⟩))
        rw [Sym2.map_mk] at hz
        rcases Sym2.mem_iff.1 hz with rfl | rfl
        · exact (m.swap x).2 hx
        · exact (m.swap y).2 hy
  · intro he
    rcases Finset.mem_union.1 he with he | he
    · rcases Finset.mem_union.1 he with he | he
      · exact (Finset.mem_filter.1 he).1
      · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
        exact m.bond _ (Finset.mem_filter.1 hf).1
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
      exact (Finset.mem_filter.1 hx).2.2

theorem disj1 : Disjoint m.inner (m.inner.image (Sym2.map m.θ)) := by
  rw [Finset.disjoint_left]
  rintro e he he'
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he'
  induction f using Sym2.ind with
  | _ x y =>
    have h1 := (Finset.mem_filter.1 he).2 (m.θ x) (Sym2.mem_map.2 ⟨x, Sym2.mem_mk_left _ _, rfl⟩)
    exact (m.swap x).1 h1 ((Finset.mem_filter.1 hf).2 x (Sym2.mem_mk_left _ _))

theorem disj2 : Disjoint (m.inner ∪ m.inner.image (Sym2.map m.θ)) (m.cut.image fun x => s(x, m.θ x)) := by
  rw [Finset.disjoint_left]
  rintro e he he'
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he'
  have hPx := (Finset.mem_filter.1 hx).2.1
  rcases Finset.mem_union.1 he with he | he
  · exact (m.swap x).1 ((Finset.mem_filter.1 he).2 (m.θ x) (Sym2.mem_mk_right _ _)) hPx
  · obtain ⟨f, hf, hfe⟩ := Finset.mem_image.1 he
    have : x ∈ f.map m.θ := hfe ▸ Sym2.mem_mk_left _ _
    obtain ⟨z, hz, rfl⟩ := Sym2.mem_map.1 this
    exact (m.swap z).1 hPx ((Finset.mem_filter.1 hf).2 z hz)

theorem cut_injOn : Set.InjOn (fun x => s(x, m.θ x)) (m.cut : Set V) := by
  intro x hx y hy h
  rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact h1
  · exact absurd (Finset.mem_filter.1 hy).2.1 ((m.swap y).1 (h1 ▸ (Finset.mem_filter.1 hx).2.1))

/-- A product over all bonds in terms of the half and its mirror image. -/
@[to_additive]
theorem prod_split {α β : Type*} [CommMonoid β] (d : α → α → β) (hd : ∀ a b, d a b = d b a) (u : V → α) :
    ∏ e ∈ E, onBond d hd u e = (∏ e ∈ m.inner, onBond d hd u e) * (∏ e ∈ m.inner, onBond d hd (u ∘ m.θ) e) * ∏ x ∈ m.cut, d (u x) (u (m.θ x)) := by
  conv_lhs => rw [m.parts]
  rw [Finset.prod_union m.disj2, Finset.prod_union m.disj1, Finset.prod_image fun a _ b _ h => Sym2.map.injective m.θ_injective h,
    Finset.prod_image m.cut_injOn]
  congr 1
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ x y => rfl

/-- Only the values on the half `P` matter. -/
@[to_additive inner_congr_sum]
theorem inner_congr {α β : Type*} [CommMonoid β] (d : α → α → β) (hd : ∀ a b, d a b = d b a) {u v : V → α} (h : ∀ x, m.P x → u x = v x) :
    ∏ e ∈ m.inner, onBond d hd u e = ∏ e ∈ m.inner, onBond d hd v e := by
  refine Finset.prod_congr rfl fun e he => ?_
  have he' := (Finset.mem_filter.1 he).2
  induction e using Sym2.ind with
  | _ x y => rw [onBond_mk, onBond_mk, h x (he' x (Sym2.mem_mk_left _ _)), h y (he' y (Sym2.mem_mk_right _ _))]

/-- The mirror-symmetric version of `u`: the half `P` is kept, and the other half becomes its mirror image. -/
def sym {α : Type*} (u : V → α) : V → α := fun x => if m.P x then u x else u (m.θ x)

omit [Fintype V] [DecidableEq V] in
theorem sym_in {α : Type*} (u : V → α) {x : V} (hx : m.P x) : m.sym u x = u x := if_pos hx
omit [Fintype V] [DecidableEq V] in
theorem sym_out {α : Type*} (u : V → α) {x : V} (hx : m.P x) : m.sym u (m.θ x) = u x := by
  rw [sym, if_neg ((m.swap x).1.mt (not_not.2 hx)), m.inv]

/-- A pair of states `(σ, τ)` as another pair `(μ, ν)`: `μ` is `σ` on the half `P` and the mirror image of `τ` on the other half. -/
def glue {α : Type*} : (V → α) × (V → α) ≃ (V → α) × (V → α) where
  toFun p := (fun x => if m.P x then p.1 x else p.2 (m.θ x), fun x => if m.P x then p.2 (m.θ x) else p.1 x)
  invFun p := (fun x => if m.P x then p.1 x else p.2 x, fun x => if m.P x then p.1 (m.θ x) else p.2 (m.θ x))
  left_inv p := by
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · by_cases h : m.P x <;> simp [h]
    · by_cases h : m.P x
      · have h' : ¬ m.P (m.θ x) := fun h1 => (m.swap x).1 h1 h
        simp [h, h', m.inv]
      · have h' : m.P (m.θ x) := (m.swap x).2 h
        simp [h, h', m.inv]
  right_inv p := by
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · by_cases h : m.P x
      · simp [h]
      · have h' : m.P (m.θ x) := (m.swap x).2 h
        simp [h, h', m.inv]
    · by_cases h : m.P x
      · have h' : ¬ m.P (m.θ x) := fun h1 => (m.swap x).1 h1 h
        simp [h, h', m.inv]
      · simp [h]

end Mirror

/-- The angle of the atom `x`. -/
def angle (ω : ℝ) (σ : V → ℤˣ) (h : V → ℝ) (x : V) : ℝ := ω * sp (σ x) + h x

noncomputable def cosd (a b : ℝ) : ℝ := Real.cos (a - b)

theorem cosd_comm (a b : ℝ) : cosd a b = cosd b a := by rw [cosd, cosd, ← Real.cos_neg]; congr 1; ring

/-- The sum of the weights of all states, with the twist `h`. -/
noncomputable def Zt (ω : ℝ) (E : Finset (Sym2 V)) (h : V → ℝ) : ℝ := ∑ σ : V → ℤˣ, ∏ e ∈ E, onBond cosd cosd_comm (angle ω σ h) e

variable {E : Finset (Sym2 V)}

/-- The sum over the states of the two halves separately. -/
theorem double (m : Mirror E) (ω : ℝ) (h k : V → ℝ) :
    ∑ σ : V → ℤˣ, ∑ τ : V → ℤˣ, (∏ e ∈ m.inner, onBond cosd cosd_comm (angle ω σ h) e) * (∏ e ∈ m.inner, onBond cosd cosd_comm (angle ω τ k) e) *
      ∏ x ∈ m.cut, Real.cos (angle ω σ h x - angle ω τ k x) =
    Fintype.card (V → ℤˣ) * ∑ μ : V → ℤˣ, (∏ e ∈ m.inner, onBond cosd cosd_comm (angle ω μ h) e) *
      (∏ e ∈ m.inner, onBond cosd cosd_comm (angle ω (μ ∘ m.θ) k) e) * ∏ x ∈ m.cut, Real.cos (angle ω μ h x - angle ω (μ ∘ m.θ) k x) := by
  let T : (V → ℤˣ) → ℝ := fun μ => (∏ e ∈ m.inner, onBond cosd cosd_comm (angle ω μ h) e) *
      (∏ e ∈ m.inner, onBond cosd cosd_comm (angle ω (μ ∘ m.θ) k) e) * ∏ x ∈ m.cut, Real.cos (angle ω μ h x - angle ω (μ ∘ m.θ) k x)
  let U : (V → ℤˣ) × (V → ℤˣ) → ℝ := fun p => (∏ e ∈ m.inner, onBond cosd cosd_comm (angle ω p.1 h) e) *
      (∏ e ∈ m.inner, onBond cosd cosd_comm (angle ω p.2 k) e) * ∏ x ∈ m.cut, Real.cos (angle ω p.1 h x - angle ω p.2 k x)
  have key : ∀ μ ν, U (m.glue.symm (μ, ν)) = T μ := by
    intro μ ν
    have h1 : ∀ x, m.P x → (m.glue.symm (μ, ν)).1 x = μ x := fun x hx => if_pos hx
    have h2 : ∀ x, m.P x → (m.glue.symm (μ, ν)).2 x = (μ ∘ m.θ) x := fun x hx => if_pos hx
    simp only [U, T]
    rw [m.inner_congr cosd cosd_comm (u := angle ω (m.glue.symm (μ, ν)).1 h) (v := angle ω μ h) fun x hx => by rw [angle, angle, h1 x hx],
      m.inner_congr cosd cosd_comm (u := angle ω (m.glue.symm (μ, ν)).2 k) (v := angle ω (μ ∘ m.θ) k) fun x hx => by rw [angle, angle, h2 x hx]]
    congr 1
    refine Finset.prod_congr rfl fun x hx => ?_
    have hPx := (Finset.mem_filter.1 hx).2.1
    rw [angle, angle, angle, angle, h1 x hPx, h2 x hPx]
  calc _ = ∑ σ, ∑ τ, U (σ, τ) := rfl
    _ = ∑ p, U p := (Fintype.sum_prod_type U).symm
    _ = ∑ p, U (m.glue.symm p) := (Equiv.sum_comp m.glue.symm U).symm
    _ = ∑ μ, ∑ ν, U (m.glue.symm (μ, ν)) := Fintype.sum_prod_type _
    _ = ∑ μ, ∑ _ν : V → ℤˣ, T μ := Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => key μ ν
    _ = Fintype.card (V → ℤˣ) * ∑ μ, T μ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

/-- **The mirror inequality**: `Z(h)² ≤ Z(h₁) Z(h₂)`. -/
theorem mirror_ineq (m : Mirror E) (ω : ℝ) (h : V → ℝ) : Zt ω E h ^ 2 ≤ Zt ω E (m.sym h) * Zt ω E (m.sym (h ∘ m.θ)) := by
  have hc : (0 : ℝ) < Fintype.card (V → ℤˣ) := Nat.cast_pos.2 Fintype.card_pos
  -- `Z` as a sum over the two halves
  have h1 : ∀ k : V → ℝ, Fintype.card (V → ℤˣ) * Zt ω E k = ∑ σ : V → ℤˣ, ∑ τ : V → ℤˣ, (∏ e ∈ m.inner, onBond cosd cosd_comm (angle ω σ k) e) *
      (∏ e ∈ m.inner, onBond cosd cosd_comm (angle ω τ (k ∘ m.θ)) e) * ∏ x ∈ m.cut, Real.cos (angle ω σ k x - angle ω τ (k ∘ m.θ) x) := by
    intro k
    rw [double, Zt]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [m.prod_split]
    rfl
  have h2 : ∀ k : V → ℝ, Fintype.card (V → ℤˣ) * Zt ω E (m.sym k) = ∑ σ : V → ℤˣ, ∑ τ : V → ℤˣ, (∏ e ∈ m.inner, onBond cosd cosd_comm (angle ω σ k) e) *
      (∏ e ∈ m.inner, onBond cosd cosd_comm (angle ω τ k) e) * ∏ x ∈ m.cut, Real.cos (angle ω σ k x - angle ω τ k x) := by
    intro k
    rw [h1]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [m.inner_congr cosd cosd_comm (u := angle ω σ (m.sym k)) (v := angle ω σ k) fun x hx => by rw [angle, angle, m.sym_in k hx],
      m.inner_congr cosd cosd_comm (u := angle ω τ (m.sym k ∘ m.θ)) (v := angle ω τ k) fun x hx => by rw [angle, angle, Function.comp_apply, m.sym_out k hx]]
    congr 1
    refine Finset.prod_congr rfl fun x hx => ?_
    have hPx := (Finset.mem_filter.1 hx).2.1
    rw [angle, angle, angle, angle, m.sym_in k hPx, Function.comp_apply, m.sym_out k hPx]
  have h3 := mirror_sum m.cut (fun σ : V → ℤˣ => ∏ e ∈ m.inner, onBond cosd cosd_comm (angle ω σ h) e)
    (fun τ : V → ℤˣ => ∏ e ∈ m.inner, onBond cosd cosd_comm (angle ω τ (h ∘ m.θ)) e) (fun x σ => angle ω σ h x) fun x τ => angle ω τ (h ∘ m.θ) x
  rw [← h1, ← h2, ← h2] at h3
  have h4 : (Fintype.card (V → ℤˣ) : ℝ) ^ 2 * Zt ω E h ^ 2 ≤ (Fintype.card (V → ℤˣ) : ℝ) ^ 2 * (Zt ω E (m.sym h) * Zt ω E (m.sym (h ∘ m.θ))) := by
    calc _ = ((Fintype.card (V → ℤˣ) : ℝ) * Zt ω E h) ^ 2 := by ring
      _ ≤ _ := h3
      _ = _ := by ring
  exact le_of_mul_le_mul_left h4 (by positivity)

end Magnet

end MirrorFile

section MaxFile
/-! ### The largest weight belongs to the magnet without a twist (Fröhlich, Simon, Spencer) -/

open Finset

namespace Magnet

variable {V : Type*} [Fintype V] [DecidableEq V] {E : Finset (Sym2 V)}

/-- `1` if the two numbers differ, otherwise `0`. -/
noncomputable def dn (a b : ℝ) : ℕ := if a = b then 0 else 1

theorem dn_comm (a b : ℝ) : dn a b = dn b a := by simp only [dn, eq_comm]

/-- The number of bonds whose two ends have different angles. -/
noncomputable def steps (E : Finset (Sym2 V)) (h : V → ℝ) : ℕ := ∑ e ∈ E, onBond dn dn_comm h e

theorem steps_sym (m : Mirror E) (h : V → ℝ) :
    steps E (m.sym h) + steps E (m.sym (h ∘ m.θ)) + 2 * ∑ x ∈ m.cut, dn (h x) (h (m.θ x)) = 2 * steps E h := by
  have h1 : ∀ k : V → ℝ, steps E (m.sym k) = 2 * ∑ e ∈ m.inner, onBond dn dn_comm k e := by
    intro k
    rw [steps, m.sum_split, m.inner_congr_sum dn dn_comm (u := m.sym k) (v := k) fun x hx => m.sym_in k hx,
      m.inner_congr_sum dn dn_comm (u := m.sym k ∘ m.θ) (v := k) fun x hx => m.sym_out k hx,
      Finset.sum_eq_zero (s := m.cut) fun x hx => by
        rw [m.sym_in k (Finset.mem_filter.1 hx).2.1, m.sym_out k (Finset.mem_filter.1 hx).2.1]; simp [dn]]
    ring
  rw [h1, h1, steps, m.sum_split]
  ring

theorem Zt_continuous (ω : ℝ) (E : Finset (Sym2 V)) : Continuous (Zt ω E) := by
  refine continuous_finsetSum _ fun σ _ => continuous_finsetProd _ fun e _ => ?_
  induction e using Sym2.ind with
  | _ x y =>
    have : (fun h : V → ℝ => onBond cosd cosd_comm (angle ω σ h) s(x, y)) = fun h => Real.cos ((ω * sp (σ x) + h x) - (ω * sp (σ y) + h y)) := rfl
    rw [this]
    exact Real.continuous_cos.comp (((continuous_const.add (continuous_apply x))).sub (continuous_const.add (continuous_apply y)))

omit [Fintype V] [DecidableEq V] in
/-- The weight of a bond without a twist: `1` for equal spins, `cos 2ω` for opposite spins. -/
theorem weight_zero (ω : ℝ) (σ : V → ℤˣ) (x y : V) :
    onBond cosd cosd_comm (angle ω σ 0) s(x, y) = (1 + Real.cos (2 * ω)) / 2 + (1 - Real.cos (2 * ω)) / 2 * sp (bd s(x, y) σ) := by
  rw [onBond_mk, cosd, angle, angle, bd_mk, MonoidHom.mul_apply, sp_mul]
  have e1 : ∀ z, at' z σ = σ z := fun z => rfl
  rw [e1, e1, Pi.zero_apply, Pi.zero_apply]
  rcases sp_cases (σ x) with h1 | h1 <;> rcases sp_cases (σ y) with h2 | h2 <;> rw [h1, h2]
  · rw [show ω * 1 + 0 - (ω * 1 + 0) = 0 by ring, Real.cos_zero]; ring
  · rw [show ω * 1 + 0 - (ω * -1 + 0) = 2 * ω by ring]; ring
  · rw [show ω * -1 + 0 - (ω * 1 + 0) = -(2 * ω) by ring, Real.cos_neg]; ring
  · rw [show ω * -1 + 0 - (ω * -1 + 0) = 0 by ring, Real.cos_zero]; ring

omit [Fintype V] [DecidableEq V] in
theorem weight_zero_pos {ω : ℝ} (hω : 0 < Real.cos (2 * ω)) (σ : V → ℤˣ) (e : Sym2 V) : 0 < onBond cosd cosd_comm (angle ω σ 0) e := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [weight_zero]
    rcases sp_cases (bd s(x, y) σ) with h | h <;> rw [h] <;> linarith

theorem Zt_zero_pos {ω : ℝ} (hω : 0 < Real.cos (2 * ω)) : 0 < Zt ω E 0 :=
  Finset.sum_pos (fun σ _ => Finset.prod_pos fun e _ => weight_zero_pos hω σ e) Finset.univ_nonempty

theorem Zt_flat (ω : ℝ) (h : V → ℝ) (hh : steps E h = 0) : Zt ω E h = Zt ω E 0 := by
  refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun e he => ?_
  have h1 := (Finset.sum_eq_zero_iff.1 hh) e he
  induction e using Sym2.ind with
  | _ x y =>
    rw [onBond_mk] at h1
    have h2 : h x = h y := by
      by_contra h3
      simp [dn, h3] at h1
    rw [onBond_mk, onBond_mk, cosd, cosd, angle, angle, angle, angle, h2, Pi.zero_apply, Pi.zero_apply]
    congr 1; ring

/-- **Domination**: if every bond has a mirror, a twist never makes the sum larger. -/
theorem domination {ω : ℝ} (hω : 0 < Real.cos (2 * ω)) (hm : ∀ x y, s(x, y) ∈ E → ∃ m : Mirror E, y = m.θ x)
    (h : V → ℝ) (hh : ∀ x, h x ∈ Set.Icc (-1 : ℝ) 1) : Zt ω E h ≤ Zt ω E 0 := by
  let Q : Set (V → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1
  have hQ : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : ∀ k : V → ℝ, k ∈ Q ↔ ∀ x, k x ∈ Set.Icc (-1 : ℝ) 1 := fun k => Set.mem_univ_pi
  have h0 : (0 : V → ℝ) ∈ Q := (hmem 0).2 fun x => ⟨by simp, by simp⟩
  obtain ⟨k₀, hk₀, hmax⟩ := hQ.exists_isMaxOn ⟨0, h0⟩ (continuous_abs.comp (Zt_continuous ω E)).continuousOn
  set M := |Zt ω E k₀| with hM
  have hle : ∀ k ∈ Q, |Zt ω E k| ≤ M := fun k hk => hmax hk
  have hZ0 := Zt_zero_pos (E := E) hω
  have hMpos : 0 < M := hZ0.trans_le ((le_abs_self _).trans (hle 0 h0))
  have key : ∀ n (k : V → ℝ), k ∈ Q → |Zt ω E k| = M → steps E k = n → M ≤ Zt ω E 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k hk hkM hkn
      rcases Nat.eq_zero_or_pos n with hn | hn
      · rw [hn] at hkn
        rw [← hkM, Zt_flat ω k hkn, abs_of_pos hZ0]
      · -- a bond with two different angles, and its mirror
        obtain ⟨e, he, hbad⟩ : ∃ e ∈ E, onBond dn dn_comm k e ≠ 0 := by
          by_contra h1
          push Not at h1
          have := Finset.sum_eq_zero h1
          rw [steps] at hkn
          omega
        obtain ⟨x, y, rfl⟩ : ∃ x y, e = s(x, y) := by induction e using Sym2.ind with | _ x y => exact ⟨x, y, rfl⟩
        obtain ⟨m, hxy⟩ := hm x y he
        have hcut : 1 ≤ ∑ z ∈ m.cut, dn (k z) (k (m.θ z)) := by
          rw [onBond_mk, hxy] at hbad
          by_cases hP : m.P x
          · refine le_trans (Nat.one_le_iff_ne_zero.2 hbad) (Finset.single_le_sum (f := fun z => dn (k z) (k (m.θ z))) (fun _ _ => Nat.zero_le _) ?_)
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hP, hxy ▸ he⟩
          · have h1 : m.P (m.θ x) := (m.swap x).2 hP
            refine le_trans (Nat.one_le_iff_ne_zero.2 ?_) (Finset.single_le_sum (f := fun z => dn (k z) (k (m.θ z))) (fun _ _ => Nat.zero_le _)
              (Finset.mem_filter.2 ⟨Finset.mem_univ (m.θ x), h1, ?_⟩))
            · show dn (k (m.θ x)) (k (m.θ (m.θ x))) ≠ 0
              rw [m.inv, dn_comm]; exact hbad
            · rw [m.inv, Sym2.eq_swap]; exact hxy ▸ he
        have hsym : ∀ l : V → ℝ, l ∈ Q → m.sym l ∈ Q := fun l hl => (hmem _).2 fun z => by
          rw [Mirror.sym]; split_ifs
          · exact (hmem l).1 hl z
          · exact (hmem l).1 hl _
        have hθ : k ∘ m.θ ∈ Q := (hmem _).2 fun z => (hmem k).1 hk _
        have hq1 := hle _ (hsym k hk)
        have hq2 := hle _ (hsym _ hθ)
        have hq3 := mirror_ineq m ω k
        have hq4 : |Zt ω E k| * |Zt ω E k| ≤ |Zt ω E (m.sym k)| * |Zt ω E (m.sym (k ∘ m.θ))| := by
          rw [abs_mul_abs_self, ← abs_mul, ← sq]
          exact hq3.trans (le_abs_self _)
        rw [hkM] at hq4
        have hq5 : |Zt ω E (m.sym k)| = M := by
          refine le_antisymm hq1 (le_of_not_gt fun h1 => ?_)
          nlinarith [abs_nonneg (Zt ω E (m.sym (k ∘ m.θ))), abs_nonneg (Zt ω E (m.sym k))]
        have hq6 : |Zt ω E (m.sym (k ∘ m.θ))| = M := by
          refine le_antisymm hq2 (le_of_not_gt fun h1 => ?_)
          nlinarith [abs_nonneg (Zt ω E (m.sym (k ∘ m.θ))), abs_nonneg (Zt ω E (m.sym k))]
        have hst := steps_sym m k
        rcases lt_or_ge (steps E (m.sym k)) n with h1 | h1
        · exact ih _ h1 _ (hsym k hk) hq5 rfl
        · exact ih (steps E (m.sym (k ∘ m.θ))) (by omega) _ (hsym _ hθ) hq6 rfl
  exact (le_abs_self _).trans ((hle h ((hmem h).2 hh)).trans (key _ k₀ hk₀ rfl rfl))

end Magnet

end MaxFile

section InfraredFile
/-! ### The infrared bound

For a small twist `ε k` the weight is expanded up to `ε²`. Since `Z(ε k) + Z(-ε k) ≤ 2 Z(0)`, the coefficient of `ε²` is not positive.
This coefficient holds the square of `Σ (σ_x - σ_y)(k x - k y)`, and also the correlation of the two spins of every bond.
-/

open Finset Asymptotics Filter Topology

namespace Magnet

/-- `f ε = c₀ + c₁ ε + c₂ ε² + o(ε²)`. -/
def Exp2 (f : ℝ → ℝ) (c₀ c₁ c₂ : ℝ) : Prop := (fun ε => f ε - (c₀ + c₁ * ε + c₂ * ε ^ 2)) =o[𝓝 0] fun ε => ε ^ 2

theorem Exp2.congr {f g : ℝ → ℝ} {a b c a' b' c' : ℝ} (h : Exp2 f a b c) (hf : ∀ x, f x = g x) (ha : a = a') (hb : b = b') (hc : c = c') : Exp2 g a' b' c' := by
  subst ha hb hc
  have : f = g := funext hf
  rwa [← this]

theorem exp2_const (a : ℝ) : Exp2 (fun _ => a) a 0 0 := by
  have : (fun ε : ℝ => a - (a + 0 * ε + 0 * ε ^ 2)) = fun _ => 0 := by funext ε; ring
  rw [Exp2, this]; exact isLittleO_zero _ _

theorem Exp2.add {f g : ℝ → ℝ} {a b c a' b' c' : ℝ} (hf : Exp2 f a b c) (hg : Exp2 g a' b' c') :
    Exp2 (fun ε => f ε + g ε) (a + a') (b + b') (c + c') := by
  refine (IsLittleO.add hf hg).congr_left fun ε => ?_
  ring

theorem isLittleO_cube : (fun ε : ℝ => ε ^ 3) =o[𝓝 0] fun ε : ℝ => ε ^ 2 := by
  have h : (fun ε : ℝ => ε * ε ^ 2) =o[𝓝 0] fun ε : ℝ => 1 * ε ^ 2 := by
    refine IsLittleO.mul_isBigO ?_ (isBigO_refl _ _)
    rw [isLittleO_one_iff]; exact tendsto_id
  exact (h.congr_left fun ε => by ring).congr_right fun ε => by ring

theorem Exp2.mul {f g : ℝ → ℝ} {a b c a' b' c' : ℝ} (hf : Exp2 f a b c) (hg : Exp2 g a' b' c') :
    Exp2 (fun ε => f ε * g ε) (a * a') (a * b' + b * a') (a * c' + b * b' + c * a') := by
  -- the two polynomials are bounded near `0`
  have hb : ∀ p q r : ℝ, (fun ε : ℝ => p + q * ε + r * ε ^ 2) =O[𝓝 0] fun _ => (1 : ℝ) := fun p q r => by
    have : Tendsto (fun ε : ℝ => p + q * ε + r * ε ^ 2) (𝓝 0) (𝓝 (p + q * 0 + r * 0 ^ 2)) := by
      apply Continuous.tendsto; continuity
    exact this.isBigO_one ℝ
  have hsq : (fun ε : ℝ => ε ^ 2) =O[𝓝 0] fun _ => (1 : ℝ) := by
    have : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := by apply Continuous.tendsto; continuity
    exact this.isBigO_one ℝ
  have h1 : (fun ε => (f ε - (a + b * ε + c * ε ^ 2)) * (a' + b' * ε + c' * ε ^ 2)) =o[𝓝 0] fun ε : ℝ => ε ^ 2 * 1 := IsLittleO.mul_isBigO hf (hb _ _ _)
  have h2 : (fun ε => (a + b * ε + c * ε ^ 2) * (g ε - (a' + b' * ε + c' * ε ^ 2))) =o[𝓝 0] fun ε : ℝ => 1 * ε ^ 2 := (hb _ _ _).mul_isLittleO hg
  have h3 : (fun ε => (f ε - (a + b * ε + c * ε ^ 2)) * (g ε - (a' + b' * ε + c' * ε ^ 2))) =o[𝓝 0] fun ε : ℝ => ε ^ 2 * 1 := IsLittleO.mul_isBigO hf (hg.isBigO.trans hsq)
  have h4 : (fun ε : ℝ => (b * c' + c * b') * ε ^ 3) =o[𝓝 0] fun ε : ℝ => ε ^ 2 := isLittleO_cube.const_mul_left _
  have h5 : (fun ε : ℝ => (c * c') * (ε ^ 2 * ε ^ 2)) =o[𝓝 0] fun ε : ℝ => ε ^ 2 * 1 := by
    refine IsLittleO.const_mul_left ?_ _
    have : (fun ε : ℝ => ε ^ 2) =o[𝓝 0] fun _ => (1 : ℝ) := by
      rw [isLittleO_one_iff]
      have : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := by apply Continuous.tendsto; continuity
      simpa using this
    exact (isBigO_refl _ _).mul_isLittleO this
  simp only [mul_one, one_mul] at h1 h2 h3 h5
  refine ((((h1.add h2).add h3).add h4).add h5).congr_left fun ε => ?_
  ring

theorem exp2_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b c : ι → ℝ) (h : ∀ i ∈ s, Exp2 (f i) (a i) (b i) (c i)) :
    Exp2 (fun ε => ∑ i ∈ s, f i ε) (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using exp2_const 0
  | insert i s hi ih =>
    refine ((h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).congr (fun ε => ?_) ?_ ?_ ?_ <;>
      rw [Finset.sum_insert hi]

/-- The product of the factors `w (1 + b ε + c ε²)`. -/
theorem exp2_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (w b c : ι → ℝ) (h : ∀ i ∈ s, Exp2 (f i) (w i) (w i * b i) (w i * c i)) :
    Exp2 (fun ε => ∏ i ∈ s, f i ε) (∏ i ∈ s, w i) ((∏ i ∈ s, w i) * ∑ i ∈ s, b i)
      ((∏ i ∈ s, w i) * (∑ i ∈ s, c i + ((∑ i ∈ s, b i) ^ 2 - ∑ i ∈ s, b i ^ 2) / 2)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using exp2_const 1
  | insert i s hi ih =>
    refine ((h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).congr (fun ε => ?_) ?_ ?_ ?_
    · rw [Finset.prod_insert hi]
    · rw [Finset.prod_insert hi]
    · rw [Finset.prod_insert hi, Finset.sum_insert hi]; ring
    · rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]; ring

/-- If `f ε ≤ c₀` for all small `ε`, then the coefficient of `ε²` is not positive. -/
theorem Exp2.nonpos {f : ℝ → ℝ} {c₀ c₁ c₂ : ℝ} (h : Exp2 f c₀ c₁ c₂) (hf : ∀ᶠ ε in 𝓝 (0 : ℝ), f ε ≤ c₀) : c₂ ≤ 0 := by
  by_contra hc
  push Not at hc
  have h1 := h.bound (show (0 : ℝ) < c₂ / 2 by linarith)
  have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), f ε ≤ c₀ ∧ ‖f ε - (c₀ + c₁ * ε + c₂ * ε ^ 2)‖ ≤ c₂ / 2 * ‖ε ^ 2‖ := hf.and h1
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 h2
  have h3 := hr' (y := r / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  have h4 := hr' (y := -(r / 2)) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith)
  have h5 := (abs_le.1 (Real.norm_eq_abs _ ▸ h3.2)).1
  have h6 := (abs_le.1 (Real.norm_eq_abs _ ▸ h4.2)).1
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h5 h6
  have h7 : 0 < c₂ * (r / 2) ^ 2 := by positivity
  nlinarith [h3.1, h4.1]

/-- `cos (α + d ε)` up to the second order. -/
theorem exp2_cos (α d : ℝ) : Exp2 (fun ε => Real.cos (α + d * ε)) (Real.cos α) (-(Real.sin α * d)) (-(Real.cos α * d ^ 2 / 2)) := by
  have hO : (fun ε : ℝ => Real.cos (α + d * ε) - (Real.cos α + -(Real.sin α * d) * ε + -(Real.cos α * d ^ 2 / 2) * ε ^ 2)) =O[𝓝 0] fun ε : ℝ => ε ^ 3 := by
    refine IsBigO.of_bound (|d| ^ 3) ?_
    have hsmall : ∀ᶠ ε in 𝓝 (0 : ℝ), |d * ε| ≤ 1 := by
      have : Tendsto (fun ε : ℝ => |d * ε|) (𝓝 0) (𝓝 |d * 0|) := by apply Continuous.tendsto; continuity
      rw [mul_zero, abs_zero] at this
      exact (this.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).mono fun ε h => le_of_lt h
    filter_upwards [hsmall] with ε hε
    have h1 := Real.cos_bound hε
    have h2 := Real.sin_bound hε
    have h3 : Real.cos (α + d * ε) - (Real.cos α + -(Real.sin α * d) * ε + -(Real.cos α * d ^ 2 / 2) * ε ^ 2) =
        Real.cos α * (Real.cos (d * ε) - (1 - (d * ε) ^ 2 / 2)) - Real.sin α * (Real.sin (d * ε) - (d * ε - (d * ε) ^ 3 / 6)) + Real.sin α * ((d * ε) ^ 3 / 6) := by
      rw [Real.cos_add]; ring
    have hy : 0 ≤ |d * ε| := abs_nonneg _
    have h4 : |d * ε| ^ 4 ≤ |d * ε| ^ 3 := pow_le_pow_of_le_one hy hε (by norm_num)
    have h5 : |d * ε| ^ 5 ≤ |d * ε| ^ 3 := pow_le_pow_of_le_one hy hε (by norm_num)
    have hc := Real.abs_cos_le_one α
    have hs := Real.abs_sin_le_one α
    have b1 : |Real.cos α * (Real.cos (d * ε) - (1 - (d * ε) ^ 2 / 2))| ≤ |d * ε| ^ 3 * (5 / 96) := by
      rw [abs_mul]
      calc _ ≤ 1 * (|d * ε| ^ 4 * (5 / 96)) := mul_le_mul hc h1 (abs_nonneg _) (by norm_num)
        _ ≤ _ := by linarith
    have b2 : |Real.sin α * (Real.sin (d * ε) - (d * ε - (d * ε) ^ 3 / 6))| ≤ |d * ε| ^ 3 / 100 := by
      rw [abs_mul]
      calc _ ≤ 1 * (|d * ε| ^ 5 / 100) := mul_le_mul hs h2 (abs_nonneg _) (by norm_num)
        _ ≤ _ := by linarith
    have b3 : |Real.sin α * ((d * ε) ^ 3 / 6)| ≤ |d * ε| ^ 3 / 6 := by
      rw [abs_mul, abs_div, abs_pow, abs_of_pos (show (0 : ℝ) < 6 by norm_num)]
      calc _ ≤ 1 * (|d * ε| ^ 3 / 6) := mul_le_mul hs le_rfl (by positivity) (by norm_num)
        _ = _ := one_mul _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, h3, abs_pow, ← mul_pow, ← abs_mul]
    have b4 := abs_add_le (Real.cos α * (Real.cos (d * ε) - (1 - (d * ε) ^ 2 / 2)) - Real.sin α * (Real.sin (d * ε) - (d * ε - (d * ε) ^ 3 / 6))) (Real.sin α * ((d * ε) ^ 3 / 6))
    have b5 := abs_sub (Real.cos α * (Real.cos (d * ε) - (1 - (d * ε) ^ 2 / 2))) (Real.sin α * (Real.sin (d * ε) - (d * ε - (d * ε) ^ 3 / 6)))
    have b6 : 0 ≤ |d * ε| ^ 3 := by positivity
    linarith
  exact hO.trans_isLittleO isLittleO_cube

end Magnet

end InfraredFile

section BoundFile
/-! ### The infrared bound with the correlation of the two spins of a bond -/

open Finset Asymptotics Filter Topology

namespace Magnet

variable {V : Type*} [Fintype V] [DecidableEq V] {E : Finset (Sym2 V)} {t : ℝ}

/-- `(u x - u y) (v x - v y)` for the bond between `x` and `y`. -/
def cross (u v : V → ℝ) : Sym2 V → ℝ :=
  onBond (fun p q : ℝ × ℝ => (p.1 - q.1) * (p.2 - q.2)) (fun p q => by ring) fun x => (u x, v x)

omit [Fintype V] [DecidableEq V] in
theorem cross_mk (u v : V → ℝ) (x y : V) : cross u v s(x, y) = (u x - u y) * (v x - v y) := rfl

omit [Fintype V] [DecidableEq V] in
theorem cross_self_nonneg (k : V → ℝ) (e : Sym2 V) : 0 ≤ cross k k e := by
  induction e using Sym2.ind with
  | _ x y => rw [cross_mk]; exact mul_self_nonneg _

/-- The spins of a state as numbers. -/
def nums (σ : V → ℤˣ) : V → ℝ := fun x => sp (σ x)

omit [Fintype V] [DecidableEq V] in
theorem cross_sq (σ : V → ℤˣ) (k : V → ℝ) (e : Sym2 V) : cross (nums σ) k e ^ 2 = 2 * (1 - sp (bd e σ)) * cross k k e := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [cross_mk, cross_mk, bd_mk, MonoidHom.mul_apply, sp_mul]
    have e1 : ∀ z, at' z σ = σ z := fun z => rfl
    rw [e1, e1, nums, nums]
    linear_combination (k x - k y) ^ 2 * sp_sq (σ x) + (k x - k y) ^ 2 * sp_sq (σ y)

omit [Fintype V] [DecidableEq V] in
/-- The weight of one bond for a small twist. -/
theorem bond_exp {ω T : ℝ} (hT : Real.sin (2 * ω) = Real.cos (2 * ω) * T) (σ : V → ℤˣ) (k : V → ℝ) (e : Sym2 V) :
    Exp2 (fun ε => onBond cosd cosd_comm (angle ω σ fun x => ε * k x) e) (onBond cosd cosd_comm (angle ω σ 0) e)
      (onBond cosd cosd_comm (angle ω σ 0) e * (-(T / 2) * cross (nums σ) k e)) (onBond cosd cosd_comm (angle ω σ 0) e * (-(1 / 2) * cross k k e)) := by
  induction e using Sym2.ind with
  | _ x y =>
    have h := exp2_cos (ω * (sp (σ x) - sp (σ y))) (k x - k y)
    have h0 : onBond cosd cosd_comm (angle ω σ 0) s(x, y) = Real.cos (ω * (sp (σ x) - sp (σ y))) := by
      rw [onBond_mk, cosd, angle, angle, Pi.zero_apply, Pi.zero_apply]; congr 1; ring
    refine h.congr (fun ε => ?_) h0.symm ?_ ?_
    · rw [onBond_mk, cosd, angle, angle]; congr 1; ring
    · rw [h0, cross_mk, nums, nums]
      rcases sp_cases (σ x) with h1 | h1 <;> rcases sp_cases (σ y) with h2 | h2 <;> rw [h1, h2]
      · rw [show ω * (1 - 1) = 0 by ring, Real.sin_zero]; ring
      · rw [show ω * (1 - -1) = 2 * ω by ring, hT]; ring
      · rw [show ω * (-1 - 1) = -(2 * ω) by ring, Real.sin_neg, Real.cos_neg, hT]; ring
      · rw [show ω * (-1 - -1) = 0 by ring, Real.sin_zero]; ring
    · rw [h0, cross_mk]; ring

/-- **The infrared bound.** Let every bond of a magnet have a mirror. Then for every function `k` of the atoms
`⟨(Σ (σ_x - σ_y) (k x - k y))²⟩ ≤ Σ (t + 1/t - 2 ⟨σ_x σ_y⟩) (k x - k y)²`, where both sums run over the bonds and `t = tanh K`. -/
theorem infrared (ht : 0 < t) (ht1 : t < 1) (hm : ∀ x y, s(x, y) ∈ E → ∃ m : Mirror E, y = m.θ x) (k : V → ℝ) :
    (∑ σ : V → ℤˣ, (∑ e ∈ E, cross (nums σ) k e) ^ 2 * ∏ e ∈ E, (1 + t * sp (bd e σ))) / S t E 1 ≤
      ∑ e ∈ E, (t + 1 / t - 2 * (S t E (bd e) / S t E 1)) * cross k k e := by
  -- the angle
  set r : ℝ := (1 - t) / (1 + t) with hr
  have hr0 : 0 < r := div_pos (by linarith) (by linarith)
  have hr1 : r ≤ 1 := by rw [hr, div_le_one (by linarith)]; linarith
  set ω : ℝ := Real.arccos r / 2 with hω
  have hcos : Real.cos (2 * ω) = r := by rw [hω, mul_div_cancel₀ _ (two_ne_zero), Real.cos_arccos (by linarith) hr1]
  set T : ℝ := Real.sin (2 * ω) / Real.cos (2 * ω) with hT
  have hcos0 : 0 < Real.cos (2 * ω) := by rw [hcos]; exact hr0
  have hsin : Real.sin (2 * ω) = Real.cos (2 * ω) * T := by rw [hT]; field_simp
  have hT2 : T ^ 2 * (1 - t) ^ 2 = 4 * t := by
    have h1 : Real.sin (2 * ω) ^ 2 = 1 - r ^ 2 := by rw [Real.sin_sq, hcos]
    rw [hT, div_pow, h1, hcos, hr]
    have h2 : (1 : ℝ) + t ≠ 0 := by linarith
    have h3 : (1 : ℝ) - t ≠ 0 := by linarith
    field_simp
    ring
  -- the expansion of `Z (ε k)`
  let w : (V → ℤˣ) → ℝ := fun σ => ∏ e ∈ E, onBond cosd cosd_comm (angle ω σ 0) e
  have hexp := exp2_sum (univ : Finset (V → ℤˣ)) (fun σ ε => ∏ e ∈ E, onBond cosd cosd_comm (angle ω σ fun x => ε * k x) e) _ _ _
    fun σ _ => exp2_prod E (fun e ε => onBond cosd cosd_comm (angle ω σ fun x => ε * k x) e) (fun e => onBond cosd cosd_comm (angle ω σ 0) e)
      (fun e => -(T / 2) * cross (nums σ) k e) (fun e => -(1 / 2) * cross k k e) fun e _ => bond_exp hsin σ k e
  have hsmall : ∀ᶠ ε in 𝓝 (0 : ℝ), ∑ σ : V → ℤˣ, ∏ e ∈ E, onBond cosd cosd_comm (angle ω σ fun x => ε * k x) e ≤ ∑ σ : V → ℤˣ, ∏ e ∈ E, onBond cosd cosd_comm (angle ω σ 0) e := by
    have h1 : ∀ x : V, ∀ᶠ ε in 𝓝 (0 : ℝ), ε * k x ∈ Set.Icc (-1 : ℝ) 1 := fun x => by
      have : Tendsto (fun ε : ℝ => ε * k x) (𝓝 0) (𝓝 (0 * k x)) := (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at this
      exact this (Icc_mem_nhds (by norm_num) (by norm_num))
    filter_upwards [Filter.eventually_all.2 h1] with ε hε
    exact domination hcos0 hm (fun x => ε * k x) hε
  have hneg := hexp.nonpos hsmall
  -- the weights without a twist
  have h1t : (0 : ℝ) < 1 + t := by linarith
  have hw : ∀ σ : V → ℤˣ, ∏ e ∈ E, onBond cosd cosd_comm (angle ω σ 0) e = (1 / (1 + t)) ^ #E * ∏ e ∈ E, (1 + t * sp (bd e σ)) := fun σ => by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    induction e using Sym2.ind with
    | _ x y =>
      rw [weight_zero, hcos, hr]
      field_simp
      ring
  have hS := S_one_pos E ht.le (V := V)
  have hS1 : ∑ σ : V → ℤˣ, ∏ e ∈ E, (1 + t * sp (bd e σ)) = S t E 1 := by
    rw [S]; exact Finset.sum_congr rfl fun σ _ => by rw [MonoidHom.one_apply, sp_one, one_mul]
  -- the second-order coefficient
  have hTpos : 0 < T ^ 2 := by
    have : 0 < T ^ 2 * (1 - t) ^ 2 := by rw [hT2]; linarith
    exact pos_of_mul_pos_left this (sq_nonneg _)
  have h2 : ∑ σ : V → ℤˣ, (∏ e ∈ E, (1 + t * sp (bd e σ))) * (T ^ 2 * (∑ e ∈ E, cross (nums σ) k e) ^ 2) ≤
      ∑ σ : V → ℤˣ, (∏ e ∈ E, (1 + t * sp (bd e σ))) * ∑ e ∈ E, (4 + T ^ 2 * (2 * (1 - sp (bd e σ)))) * cross k k e := by
    have h3 : (0 : ℝ) < (1 / (1 + t)) ^ #E := by positivity
    have h4 : (1 / (1 + t)) ^ #E * (∑ σ : V → ℤˣ, ((∏ e ∈ E, (1 + t * sp (bd e σ))) * (T ^ 2 * (∑ e ∈ E, cross (nums σ) k e) ^ 2) -
        (∏ e ∈ E, (1 + t * sp (bd e σ))) * ∑ e ∈ E, (4 + T ^ 2 * (2 * (1 - sp (bd e σ)))) * cross k k e)) ≤ 0 := by
      have h5 : (1 / (1 + t)) ^ #E * (∑ σ : V → ℤˣ, ((∏ e ∈ E, (1 + t * sp (bd e σ))) * (T ^ 2 * (∑ e ∈ E, cross (nums σ) k e) ^ 2) -
          (∏ e ∈ E, (1 + t * sp (bd e σ))) * ∑ e ∈ E, (4 + T ^ 2 * (2 * (1 - sp (bd e σ)))) * cross k k e)) =
          8 * ∑ σ : V → ℤˣ, (∏ e ∈ E, onBond cosd cosd_comm (angle ω σ 0) e) * (∑ e ∈ E, -(1 / 2) * cross k k e +
            ((∑ e ∈ E, -(T / 2) * cross (nums σ) k e) ^ 2 - ∑ e ∈ E, (-(T / 2) * cross (nums σ) k e) ^ 2) / 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [hw]
        have h6 : ∑ e ∈ E, (-(T / 2) * cross (nums σ) k e) ^ 2 = T ^ 2 / 4 * ∑ e ∈ E, (2 * (1 - sp (bd e σ))) * cross k k e := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ => by rw [mul_pow, cross_sq]; ring
        have h7 : ∑ e ∈ E, (4 + T ^ 2 * (2 * (1 - sp (bd e σ)))) * cross k k e = 4 * ∑ e ∈ E, cross k k e + T ^ 2 * ∑ e ∈ E, (2 * (1 - sp (bd e σ))) * cross k k e := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun e _ => by ring
        rw [h6, h7, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
      rw [h5]
      linarith
    have h8 := nonpos_of_mul_nonpos_right h4 h3
    rw [Finset.sum_sub_distrib] at h8
    linarith
  -- exchange the sums
  have h9 : ∑ σ : V → ℤˣ, (∏ e ∈ E, (1 + t * sp (bd e σ))) * ∑ e ∈ E, (4 + T ^ 2 * (2 * (1 - sp (bd e σ)))) * cross k k e =
      ∑ e ∈ E, ((4 + 2 * T ^ 2) * S t E 1 - 2 * T ^ 2 * S t E (bd e)) * cross k k e := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← hS1, S, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [h9] at h2
  rw [div_le_iff₀ hS, Finset.sum_mul]
  have h10 : T ^ 2 * ∑ σ : V → ℤˣ, (∑ e ∈ E, cross (nums σ) k e) ^ 2 * ∏ e ∈ E, (1 + t * sp (bd e σ)) ≤
      T ^ 2 * ∑ e ∈ E, (t + 1 / t - 2 * (S t E (bd e) / S t E 1)) * cross k k e * S t E 1 := by
    have h11 : (4 : ℝ) = T ^ 2 * (t + 1 / t - 2) := by
      have : t + 1 / t - 2 = (1 - t) ^ 2 / t := by field_simp; ring
      rw [this, ← mul_div_assoc, hT2]; field_simp
    calc _ = ∑ σ : V → ℤˣ, (∏ e ∈ E, (1 + t * sp (bd e σ))) * (T ^ 2 * (∑ e ∈ E, cross (nums σ) k e) ^ 2) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => by ring
      _ ≤ _ := h2
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          have h12 : S t E (bd e) / S t E 1 * S t E 1 = S t E (bd e) := div_mul_cancel₀ _ hS.ne'
          linear_combination (S t E 1 * cross k k e) * h11 + (2 * T ^ 2 * cross k k e) * h12
  exact le_of_mul_le_mul_left h10 hTpos

end Magnet

end BoundFile

section TorusFile
/-! ### The torus: every bond has a mirror -/

open Finset

namespace Magnet

variable {n m : ℕ} [NeZero m]

instance : NeZero (2 * m) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne m)⟩

/-- The atoms of the torus: `n` coordinates modulo the even number `2 m`. -/
abbrev Tor (n m : ℕ) := Fin n → ZMod (2 * m)

/-- The step from an atom to the next one in the direction `i`. -/
def one (i : Fin n) : Tor n m := Pi.single i 1

/-- The bonds of the torus. -/
def torusBonds (n m : ℕ) [NeZero m] : Finset (Sym2 (Tor n m)) := univ.image fun p : Tor n m × Fin n => s(p.1, p.1 + one p.2)

theorem mem_torusBonds {x y : Tor n m} : s(x, y) ∈ torusBonds n m ↔ ∃ i, y = x + one i ∨ x = y + one i := by
  rw [torusBonds, Finset.mem_image]
  constructor
  · rintro ⟨⟨u, i⟩, _, h⟩
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨i, Or.inl (by rw [← h2, ← h1])⟩
    · exact ⟨i, Or.inr (by rw [← h2, ← h1])⟩
  · rintro ⟨i, h | h⟩
    · exact ⟨(x, i), Finset.mem_univ _, by rw [h]⟩
    · exact ⟨(y, i), Finset.mem_univ _, by rw [h, Sym2.eq_swap]⟩

/-- `a` and `-a - 1` lie in different halves of the circle. -/
theorem val_other (a : ZMod (2 * m)) : a.val + (-a - 1).val + 1 = 2 * m := by
  have h : ((a.val + (-a - 1).val + 1 : ℕ) : ZMod (2 * m)) = 0 := by
    push_cast [ZMod.natCast_zmod_val]
    ring
  obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h
  have h1 := ZMod.val_lt a
  have h2 := ZMod.val_lt (-a - 1)
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  rcases c with _ | _ | c
  · omega
  · omega
  · have : 2 * m * (c + 1 + 1) = 2 * m * c + 2 * m + 2 * m := by ring
    have h3 : 0 ≤ 2 * m * c := Nat.zero_le _
    omega

omit [NeZero m] in
/-- Two numbers below `2 m` with the same rest are equal. -/
theorem eq_of_rest {a b : ℕ} (ha : a < 2 * m) (hb : b < 2 * m) (h : (a : ZMod (2 * m)) = b) : a = b := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this

/-- The mirror through the middle of the bond from `x` in the direction `i`. -/
def flip (x : Tor n m) (i : Fin n) (z : Tor n m) : Tor n m := Function.update z i (2 * x i + 1 - z i)

omit [NeZero m] in
theorem flip_same (x z : Tor n m) (i : Fin n) : flip x i z i = 2 * x i + 1 - z i := Function.update_self _ _ _
omit [NeZero m] in
theorem flip_other (x z : Tor n m) {i j : Fin n} (h : j ≠ i) : flip x i z j = z j := Function.update_of_ne h _ _

omit [NeZero m] in
theorem flip_flip (x z : Tor n m) (i : Fin n) : flip x i (flip x i z) = z := by
  funext j
  by_cases h : j = i
  · subst h; rw [flip_same, flip_same]; ring
  · rw [flip_other _ _ h, flip_other _ _ h]

omit [NeZero m] in
theorem flip_step_same (x z : Tor n m) (i : Fin n) : flip x i (z + one i) + one i = flip x i z := by
  funext j
  by_cases h : j = i
  · subst h; rw [Pi.add_apply, flip_same, flip_same, Pi.add_apply, one, Pi.single_eq_same]; ring
  · rw [Pi.add_apply, flip_other _ _ h, flip_other _ _ h, Pi.add_apply, one, Pi.single_eq_of_ne h, add_zero, add_zero]

omit [NeZero m] in
theorem flip_step_other (x z : Tor n m) {i k : Fin n} (hk : k ≠ i) : flip x i (z + one k) = flip x i z + one k := by
  funext j
  by_cases h : j = i
  · subst h; rw [Pi.add_apply, flip_same, flip_same, Pi.add_apply, one, Pi.single_eq_of_ne (Ne.symm hk), add_zero, add_zero]
  · rw [Pi.add_apply, flip_other _ _ h, flip_other _ _ h, Pi.add_apply]

/-- The mirror through the middle of a bond of the torus. -/
def torusMirror (x : Tor n m) (i : Fin n) : Mirror (torusBonds n m) where
  θ := flip x i
  P z := (x i - z i).val < m
  dec _ := inferInstance
  inv z := flip_flip x z i
  swap z := by
    have h := val_other (x i - z i)
    rw [flip_same, show x i - (2 * x i + 1 - z i) = -(x i - z i) - 1 by ring]
    omega
  bond e he := by
    induction e using Sym2.ind with
    | _ u v =>
      rw [Sym2.map_mk]
      obtain ⟨k, h | h⟩ := mem_torusBonds.1 he
      · by_cases hk : k = i
        · subst hk; exact mem_torusBonds.2 ⟨k, Or.inr (by rw [h, flip_step_same])⟩
        · exact mem_torusBonds.2 ⟨k, Or.inl (by rw [h, flip_step_other _ _ hk])⟩
      · by_cases hk : k = i
        · subst hk; exact mem_torusBonds.2 ⟨k, Or.inl (by rw [h, flip_step_same])⟩
        · exact mem_torusBonds.2 ⟨k, Or.inr (by rw [h, flip_step_other _ _ hk])⟩
  cross u v he hu hv := by
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    -- only the coordinate `i` can change the half
    have hother : ∀ k, k ≠ i → (one k : Tor n m) i = 0 := fun k hk => Pi.single_eq_of_ne (Ne.symm hk) _
    obtain ⟨k, h | h⟩ := mem_torusBonds.1 he
    · by_cases hk : k = i
      · subst hk
        set a := x k - u k with ha
        have ha' : x k - v k = a - 1 := by rw [h, Pi.add_apply, one, Pi.single_eq_same, ha]; ring
        rw [ha'] at hv
        have h0 : a = 0 := by
          by_contra hne
          have h1 : 0 < a.val := Nat.pos_of_ne_zero fun h2 => hne ((ZMod.val_eq_zero a).1 h2)
          have h2 := ZMod.val_lt a
          have h3 : (a - 1).val = a.val - 1 := by
            refine eq_of_rest (m := m) (ZMod.val_lt _) (by omega) ?_
            rw [ZMod.natCast_zmod_val, Nat.cast_sub (by omega), ZMod.natCast_zmod_val, Nat.cast_one]
          omega
        funext j
        by_cases hj : j = k
        · subst hj
          rw [flip_same, h, Pi.add_apply, one, Pi.single_eq_same]
          linear_combination (-2 : ZMod (2 * m)) * h0 + (2 : ZMod (2 * m)) * ha
        · rw [flip_other _ _ hj, h, Pi.add_apply, one, Pi.single_eq_of_ne hj, add_zero]
      · exact absurd (show (x i - v i).val < m by rw [h, Pi.add_apply, hother k hk, add_zero]; exact hu) hv
    · by_cases hk : k = i
      · subst hk
        set a := x k - u k with ha
        have ha' : x k - v k = a + 1 := by rw [ha, h, Pi.add_apply, one, Pi.single_eq_same]; ring
        rw [ha'] at hv
        have h3 : (a + 1).val = a.val + 1 := by
          refine eq_of_rest (m := m) (ZMod.val_lt _) (by omega) ?_
          rw [ZMod.natCast_zmod_val, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
        have h4 : a.val + 1 = m := by omega
        have h5 : a + 1 = (m : ZMod (2 * m)) :=
          (show a + 1 = ((a.val + 1 : ℕ) : ZMod (2 * m)) by rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]).trans
            (congrArg (Nat.cast : ℕ → ZMod (2 * m)) h4)
        have h6 : (2 : ZMod (2 * m)) * (m : ZMod (2 * m)) = 0 := by
          have := ZMod.natCast_self (2 * m)
          rwa [Nat.cast_mul, Nat.cast_ofNat] at this
        have h7 : u k = v k + 1 := by rw [h, Pi.add_apply, one, Pi.single_eq_same]
        funext j
        by_cases hj : j = k
        · subst hj
          rw [flip_same]
          linear_combination (-1 : ZMod (2 * m)) * h7 + (-2 : ZMod (2 * m)) * h5 - h6 + (2 : ZMod (2 * m)) * ha
        · rw [flip_other _ _ hj, h, Pi.add_apply, one, Pi.single_eq_of_ne hj, add_zero]
      · refine absurd (show (x i - v i).val < m from ?_) hv
        have : u i = v i := by rw [h, Pi.add_apply, hother k hk, add_zero]
        rw [← this]; exact hu

theorem torus_mirrors (x y : Tor n m) (h : s(x, y) ∈ torusBonds n m) : ∃ M : Mirror (torusBonds n m), y = M.θ x := by
  obtain ⟨i, h | h⟩ := mem_torusBonds.1 h
  · refine ⟨torusMirror x i, ?_⟩
    show y = flip x i x
    rw [h]; funext j
    by_cases hj : j = i
    · subst hj; rw [flip_same, Pi.add_apply, one, Pi.single_eq_same]; ring
    · rw [flip_other _ _ hj, Pi.add_apply, one, Pi.single_eq_of_ne hj, add_zero]
  · refine ⟨torusMirror y i, ?_⟩
    show y = flip y i x
    rw [h]; funext j
    by_cases hj : j = i
    · subst hj; rw [flip_same, Pi.add_apply, one, Pi.single_eq_same]; ring
    · rw [flip_other _ _ hj, Pi.add_apply, one, Pi.single_eq_of_ne hj, add_zero]

/-- **The infrared bound on the torus** with an even number `2 m` of atoms in each of the `n` directions, for every `0 < t = tanh K < 1`. -/
theorem torus_infrared {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (k : Tor n m → ℝ) :
    (∑ σ : Tor n m → ℤˣ, (∑ e ∈ torusBonds n m, cross (nums σ) k e) ^ 2 * ∏ e ∈ torusBonds n m, (1 + t * sp (bd e σ))) / S t (torusBonds n m) 1 ≤
      ∑ e ∈ torusBonds n m, (t + 1 / t - 2 * (S t (torusBonds n m) (bd e) / S t (torusBonds n m) 1)) * cross k k e :=
  infrared ht ht1 torus_mirrors k

/-- The mean value of `f` over the states of the torus, in the usual form with the weight `exp (K Σ σ_x σ_y)`. -/
noncomputable def mean (n m : ℕ) [NeZero m] (K : ℝ) (f : (Tor n m → ℤˣ) → ℝ) : ℝ :=
  (∑ σ, f σ * Real.exp (K * ∑ e ∈ torusBonds n m, sp (bd e σ))) / ∑ σ : Tor n m → ℤˣ, Real.exp (K * ∑ e ∈ torusBonds n m, sp (bd e σ))

/-- **The infrared bound on the torus, in the usual form**, for every `K > 0`. -/
theorem torus_infrared_exp {K : ℝ} (hK : 0 < K) (k : Tor n m → ℝ) :
    mean n m K (fun σ => (∑ e ∈ torusBonds n m, cross (nums σ) k e) ^ 2) ≤
      ∑ e ∈ torusBonds n m, (Real.tanh K + 1 / Real.tanh K - 2 * mean n m K fun σ => sp (bd e σ)) * cross k k e := by
  have h : ∀ f : (Tor n m → ℤˣ) → ℝ, ∑ σ, f σ * Real.exp (K * ∑ e ∈ torusBonds n m, sp (bd e σ)) =
      Real.cosh K ^ #(torusBonds n m) * ∑ σ, f σ * ∏ e ∈ torusBonds n m, (1 + Real.tanh K * sp (bd e σ)) := fun f => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum, Real.exp_sum, Finset.prod_congr rfl fun e _ => exp_spin K (bd e σ), Finset.prod_mul_distrib, Finset.prod_const]
    ring
  have hc : Real.cosh K ^ #(torusBonds n m) ≠ 0 := pow_ne_zero _ (Real.cosh_pos K).ne'
  have h1 : ∑ σ : Tor n m → ℤˣ, Real.exp (K * ∑ e ∈ torusBonds n m, sp (bd e σ)) = Real.cosh K ^ #(torusBonds n m) * S (Real.tanh K) (torusBonds n m) 1 := by
    have := h fun _ => 1
    simp only [one_mul] at this
    rw [this, S]
    congr 1
    exact Finset.sum_congr rfl fun σ _ => by rw [MonoidHom.one_apply, sp_one, one_mul]
  have h2 : ∀ f : (Tor n m → ℤˣ) → ℝ, mean n m K f = (∑ σ, f σ * ∏ e ∈ torusBonds n m, (1 + Real.tanh K * sp (bd e σ))) / S (Real.tanh K) (torusBonds n m) 1 := fun f => by
    rw [mean, h, h1, mul_div_mul_left _ _ hc]
  have ht : 0 < Real.tanh K := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    have := Real.exp_lt_exp.2 (show -K < K by linarith)
    exact div_pos (by linarith) (Real.cosh_pos K)
  have ht1 : Real.tanh K < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos K), Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (-K)]
  have h3 := torus_infrared ht ht1 k
  rw [h2]
  refine h3.trans (le_of_eq (Finset.sum_congr rfl fun e _ => ?_))
  rw [h2]; rfl

end Magnet

end TorusFile

#print axioms Magnet.finite_test_corr
#print axioms Magnet.cubic_lattice
#print axioms Magnet.infrared
#print axioms Magnet.torus_infrared_exp
