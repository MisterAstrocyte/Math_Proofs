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
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Weakly joined layers of Ising magnets

This file belongs to the paper "From d to d+1 dimensions: when weakly joined Ising layers order" by Viet Dang, Dresden, Germany.

A finite network of atoms with spins `±1`. Every bond `e` has its own coupling `K e ≥ 0`; `J e = tanh (K e)`.

* `Magnet.leave`         leaving a piece of the magnet: a sharper form of the inequality of Simon and Lieb, for couplings that differ from bond to bond.
* `Magnet.layers`        the finite form of Theorem 1 (a) of the paper, in terms of `J`.
* `Magnet.layers_exp`    the same in the usual form, with the weights `exp (Σ K_e σ_x σ_y)`.

The part up to `leave` is the proof of the author's paper on the critical temperature (27 December 2026) with one coupling for each bond.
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

variable {J : Sym2 V → ℝ} (E : Finset (Sym2 V))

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

theorem SJ_nonneg (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (χ : Prods V) : 0 ≤ SJ J E χ :=
  griffiths_one (fun _ => 1) J E (fun _ _ => zero_le_one) (fun e _ => hJ e) χ

theorem SJ_insert (J : Sym2 V → ℝ) {e : Sym2 V} (he : e ∉ E) (χ : Prods V) : SJ J (insert e E) χ = SJ J E χ + J e * SJ J E (χ * bd e) := by
  rw [SJ, SJ, SJ, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_insert he, MonoidHom.mul_apply, sp_mul]; ring

theorem SJ_one_pos (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) : 0 < SJ J E 1 := by
  induction E using Finset.induction_on with
  | empty => simp [SJ, sp_one]
  | insert e E he ih => rw [SJ_insert E J he]; exact add_pos_of_pos_of_nonneg ih (mul_nonneg (hJ e) (SJ_nonneg E J hJ _))

/-- The correlation `⟨σ_a σ_b⟩` in the magnet with the bonds `E`. -/
noncomputable def G (J : Sym2 V → ℝ) (E : Finset (Sym2 V)) (a b : V) : ℝ := SJ J E (at' a * at' b) / SJ J E 1

theorem G_nonneg (hJ : ∀ e, 0 ≤ J e) (a b : V) : 0 ≤ G J E a b := div_nonneg (SJ_nonneg E J hJ _) (SJ_one_pos E J hJ).le

theorem G_self (hJ : ∀ e, 0 ≤ J e) (a : V) : G J E a a = 1 := by
  rw [G, prods_sq, div_self (SJ_one_pos E J hJ).ne']

theorem G_comm (a b : V) : G J E a b = G J E b a := by rw [G, G, mul_comm (at' a)]

/-- More bonds make every correlation larger. -/
theorem G_insert (hJ : ∀ e, 0 ≤ J e) (hJ1 : ∀ e, J e ≤ 1) (e : Sym2 V) (a b : V) : G J E a b ≤ G J (insert e E) a b := by
  by_cases he : e ∈ E
  · rw [Finset.insert_eq_of_mem he]
  · rw [G, G, div_le_div_iff₀ (SJ_one_pos E J hJ) (SJ_one_pos _ J hJ), SJ_insert E J he, SJ_insert E J he, one_mul]
    have := griffiths_two' E J hJ hJ1 (at' a * at' b) (bd e)
    nlinarith [mul_le_mul_of_nonneg_left this (hJ e)]

theorem G_mono (hJ : ∀ e, 0 ≤ J e) (hJ1 : ∀ e, J e ≤ 1) {E F : Finset (Sym2 V)} (h : E ⊆ F) (a b : V) : G J E a b ≤ G J F a b := by
  have key : ∀ D : Finset (Sym2 V), G J E a b ≤ G J (E ∪ D) a b := fun D => by
    induction D using Finset.induction_on with
    | empty => rw [Finset.union_empty]
    | insert e D _ ih => rw [Finset.union_insert]; exact ih.trans (G_insert _ hJ hJ1 e a b)
  have := key (F \ E)
  rwa [Finset.union_sdiff_of_subset h] at this

/-- The step along one bond `e = {a, b}`: either `e` is not used, or it leads from `a` to `b`. -/
theorem G_step (hJ : ∀ e, 0 ≤ J e) {a b : V} (he : s(a, b) ∉ E) (z : V) :
    G J (insert s(a, b) E) a z = (G J E a z + J s(a, b) * G J E b z) / (1 + J s(a, b) * G J E a b) := by
  have h1 : at' a * at' z * bd s(a, b) = at' b * at' z := by
    rw [bd_mk, mul_mul_mul_comm, prods_sq, one_mul, mul_comm]
  have hS := SJ_one_pos E J hJ (V := V)
  rw [G, G, G, G, SJ_insert E J he, SJ_insert E J he, h1, one_mul, bd_mk]
  field_simp

/-- An atom without bonds has no correlation with the others. -/
theorem G_isolated (a z : V) (ha : ∀ e ∈ E, a ∉ e) (haz : a ≠ z) : G J E a z = 0 := by
  have : SJ J E (at' a * at' z) = 0 := by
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
    have h3 : SJ J E (at' a * at' z) = -SJ J E (at' a * at' z) := by
      conv_lhs => rw [SJ, ← Equiv.sum_comp (Equiv.mulLeft τ)]
      rw [SJ, ← Finset.sum_neg_distrib]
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

variable {V : Type*} [Fintype V] [DecidableEq V] {J : Sym2 V → ℝ}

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
    (exits E F fun x y => J s(x, y) * g x * h x y) = ∑ y, if s(a, y) ∈ E \ F then J s(a, y) * h a y else 0 := by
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
theorem first_bond (hJ : ∀ e, 0 ≤ J e) (hJ1 : ∀ e, J e ≤ 1) (n : ℕ) : ∀ (E : Finset (Sym2 V)), (∀ e ∈ E, ¬ e.IsDiag) → ∀ a : V, #{e ∈ E | a ∈ e} = n → ∀ z,
    G J E a z ≤ (if a = z then 1 else 0) + ∑ y, if s(a, y) ∈ E then J s(a, y) * G J (E.erase s(a, y)) y z else 0 := by
  induction n with
  | zero =>
    intro E _ a hn z
    have h0 : ∀ e ∈ E, a ∉ e := fun e he h => by
      have : e ∈ ({e ∈ E | a ∈ e} : Finset (Sym2 V)) := Finset.mem_filter.2 ⟨he, h⟩
      rw [Finset.card_eq_zero.1 hn] at this
      exact Finset.notMem_empty _ this
    have h1 : 0 ≤ ∑ y, if s(a, y) ∈ E then J s(a, y) * G J (E.erase s(a, y)) y z else 0 :=
      Finset.sum_nonneg fun y _ => by split_ifs; exacts [mul_nonneg (hJ _) (G_nonneg _ hJ _ _), le_rfl]
    split_ifs with h
    · subst h; rw [G_self E hJ]; linarith
    · rw [G_isolated E a z h0 h]; linarith
  | succ n ih =>
    intro E hE a hn z
    obtain ⟨e, he⟩ : ({e ∈ E | a ∈ e} : Finset (Sym2 V)).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨heE, hae⟩ := Finset.mem_filter.1 he
    obtain ⟨b, rfl⟩ : ∃ b, e = s(a, b) := hae
    set E' := E.erase s(a, b) with hE'
    have hins : insert s(a, b) E' = E := Finset.insert_erase heE
    have hnot : s(a, b) ∉ E' := Finset.notMem_erase _ _
    have h1 : G J E a z ≤ G J E' a z + J s(a, b) * G J E' b z := by
      rw [← hins, G_step E' hJ hnot]
      have h2 := mul_nonneg (hJ s(a, b)) (G_nonneg E' hJ a b)
      have h3 := G_nonneg E' hJ a z
      have h4 := mul_nonneg (hJ s(a, b)) (G_nonneg E' hJ b z)
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg h2 h3, mul_nonneg h2 h4]
    have hcard : #{e ∈ E' | a ∈ e} = n := by
      have : ({e ∈ E' | a ∈ e} : Finset (Sym2 V)) = ({e ∈ E | a ∈ e} : Finset (Sym2 V)).erase s(a, b) := by
        rw [hE', Finset.filter_erase]
      rw [this, Finset.card_erase_of_mem he, hn]; rfl
    have h5 := ih E' (fun x hx => hE x (Finset.mem_of_mem_erase hx)) a hcard z
    have h6 : (∑ y, if s(a, y) ∈ E' then J s(a, y) * G J (E'.erase s(a, y)) y z else 0) + J s(a, b) * G J E' b z ≤
        ∑ y, if s(a, y) ∈ E then J s(a, y) * G J (E.erase s(a, y)) y z else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), ← Finset.add_sum_erase univ (fun y => if s(a, y) ∈ E then _ else _) (Finset.mem_univ b),
        if_neg hnot, if_pos heE, zero_add, add_comm]
      refine add_le_add le_rfl (Finset.sum_le_sum fun y hy => ?_)
      have hyb : s(a, y) ≠ s(a, b) := fun h => Finset.ne_of_mem_erase hy (Sym2.congr_right.1 h)
      by_cases hyE : s(a, y) ∈ E
      · rw [if_pos hyE, if_pos (Finset.mem_erase.2 ⟨hyb, hyE⟩)]
        exact mul_le_mul_of_nonneg_left (G_mono hJ hJ1 (Finset.erase_subset_erase _ (Finset.erase_subset _ _)) _ _) (hJ _)
      · rw [if_neg hyE, if_neg fun h => hyE (Finset.mem_of_mem_erase h)]
    linarith

/-- **Leaving a piece** (a sharper form of the inequality of Simon and Lieb). -/
theorem leave (hJ : ∀ e, 0 ≤ J e) (hJ1 : ∀ e, J e ≤ 1) (n : ℕ) : ∀ (E F : Finset (Sym2 V)), (∀ e ∈ E, ¬ e.IsDiag) → F ⊆ E → #F = n → ∀ a z,
    G J E a z ≤ G J F a z + exits E F fun x y => J s(x, y) * G J F a x * G J (E.erase s(x, y)) y z := by
  induction n with
  | zero =>
    intro E F hE hF hn a z
    rw [Finset.card_eq_zero] at hn; subst hn
    have h0 : ∀ x, G J ∅ a x = if a = x then 1 else 0 := fun x => by
      split_ifs with h
      · rw [h, G_self _ hJ]
      · exact G_isolated _ a x (fun e he => absurd he (Finset.notMem_empty e)) h
    refine (first_bond hJ hJ1 _ E hE a rfl z).trans (le_of_eq ?_)
    rw [h0 z, exits_single E ∅ a _ (fun x y => G J (E.erase s(x, y)) y z) h0, Finset.sdiff_empty]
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
      set rE := 1 + J s(a, b) * G J E' a b with hrE
      set rF := 1 + J s(a, b) * G J F' a b with hrF
      have hrF0 : 0 < rF := by have := mul_nonneg (hJ s(a, b)) (G_nonneg F' hJ a b); linarith
      have hrr : rF ≤ rE := by have := mul_le_mul_of_nonneg_left (G_mono hJ hJ1 hsub a b) (hJ s(a, b)); linarith
      have hEz : G J E a z = (G J E' a z + J s(a, b) * G J E' b z) / rE := by
        conv_lhs => rw [← Finset.insert_erase hbE]
        exact G_step E' hJ hnE z
      have hFx : ∀ x, G J F a x = (G J F' a x + J s(a, b) * G J F' b x) / rF := fun x => by
        conv_lhs => rw [← Finset.insert_erase hb]
        exact G_step F' hJ hnF x
      -- the bound for the two ways, multiplied out
      have h1 : G J E' a z + J s(a, b) * G J E' b z ≤ rF * (G J F a z + exits E F fun x y => J s(x, y) * G J F a x * G J (E.erase s(x, y)) y z) := by
        have ha := ih' a z
        have hb := mul_le_mul_of_nonneg_left (ih' b z) (hJ s(a, b))
        have h2 : exits E' F' (fun x y => J s(x, y) * G J F' a x * G J (E'.erase s(x, y)) y z) + J s(a, b) * exits E' F' (fun x y => J s(x, y) * G J F' b x * G J (E'.erase s(x, y)) y z) ≤
            rF * exits E F fun x y => J s(x, y) * G J F a x * G J (E.erase s(x, y)) y z := by
          rw [exits_mul, exits_add, exits_mul, exits, exits, hsd]
          refine exits_mono E F fun x y _ => ?_
          have h3 : rF * (J s(x, y) * G J F a x * G J (E.erase s(x, y)) y z) = J s(x, y) * (G J F' a x + J s(a, b) * G J F' b x) * G J (E.erase s(x, y)) y z := by
            rw [hFx x]; field_simp
          have h4 : J s(x, y) * G J F' a x * G J (E'.erase s(x, y)) y z + J s(a, b) * (J s(x, y) * G J F' b x * G J (E'.erase s(x, y)) y z) =
            J s(x, y) * (G J F' a x + J s(a, b) * G J F' b x) * G J (E'.erase s(x, y)) y z := by ring
          rw [h3, h4]
          refine mul_le_mul_of_nonneg_left (G_mono hJ hJ1 (Finset.erase_subset_erase _ (Finset.erase_subset _ _)) _ _) ?_
          exact mul_nonneg (hJ _) (add_nonneg (G_nonneg _ hJ _ _) (mul_nonneg (hJ _) (G_nonneg _ hJ _ _)))
        have h5 : rF * G J F a z = G J F' a z + J s(a, b) * G J F' b z := by rw [hFx z]; field_simp
        rw [mul_add, h5]
        linarith
      rw [hEz, div_le_iff₀ (lt_of_lt_of_le hrF0 hrr), mul_comm _ rE]
      refine h1.trans (mul_le_mul_of_nonneg_right hrr (add_nonneg (G_nonneg _ hJ _ _) (exits_nonneg _ _ fun x y => ?_)))
      exact mul_nonneg (mul_nonneg (hJ _) (G_nonneg _ hJ _ _)) (G_nonneg _ hJ _ _)
    · -- `a` has no bond in `F`
      have ha : ∀ e ∈ F, a ∉ e := fun e he h => by obtain ⟨b, rfl⟩ : ∃ b, e = s(a, b) := h; exact hex ⟨b, he⟩
      have h0 : ∀ x, G J F a x = if a = x then 1 else 0 := fun x => by
        split_ifs with h
        · rw [h, G_self _ hJ]
        · exact G_isolated _ a x ha h
      refine (first_bond hJ hJ1 _ E hE a rfl z).trans (le_of_eq ?_)
      rw [h0 z, exits_single E F a _ (fun x y => G J (E.erase s(x, y)) y z) h0]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      have : s(a, y) ∈ E \ F ↔ s(a, y) ∈ E := by
        rw [Finset.mem_sdiff]; exact ⟨fun h => h.1, fun h => ⟨h, fun h' => hex ⟨y, h'⟩⟩⟩
      simp only [this]

end Magnet

end WalkFile

section LayerFile
/-! ### Layers

The atoms are pairs `(x, m)`: the position `x` and the layer `m`. A bond is either inside a layer, or it joins two layers. In the paper a bond between
layers joins the same position in two layers; the proof does not need this.
-/

open Finset

namespace Magnet

variable {B L : Type*} [Fintype B] [DecidableEq B] [Fintype L] [DecidableEq L] {J : Sym2 (B × L) → ℝ}

/-- The bonds of `E` with both ends in the layer `m`. -/
def inLayer (E : Finset (Sym2 (B × L))) (m : L) : Finset (Sym2 (B × L)) := E.filter fun e => ∀ v ∈ e, v.2 = m

theorem mem_inLayer {E : Finset (Sym2 (B × L))} {m : L} {u v : B × L} : s(u, v) ∈ inLayer E m ↔ s(u, v) ∈ E ∧ u.2 = m ∧ v.2 = m := by
  rw [inLayer, Finset.mem_filter]
  simp [Sym2.mem_iff]

/-- In the magnet of one layer there is no correlation with an atom of another layer. -/
theorem G_other (E : Finset (Sym2 (B × L))) (b u : B × L) (h : u.2 ≠ b.2) : G J (inLayer E b.2) b u = 0 := by
  rw [G_comm]
  refine G_isolated _ u b (fun e he hu => ?_) (fun h' => h (by rw [h']))
  exact h ((Finset.mem_filter.1 he).2 u hu)

/-- **Layers joined by bonds** (finite form of Theorem 1 (a)). Let every layer alone have a susceptibility of at most `c`, let every atom have at
most `D` bonds to other layers, let `J ≤ t` for these bonds, and let `t (D c - 1) < 1`. Then the sum of all correlations with one atom is at most
`c (1 + D t c / (1 - t (D c - 1)))`, however many layers there are and however large they are. -/
theorem layers (hJ : ∀ e, 0 ≤ J e) (hJ1 : ∀ e, J e ≤ 1) (E : Finset (Sym2 (B × L))) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (t c D : ℝ) (ht : 0 ≤ t)
    (hvert : ∀ u v : B × L, s(u, v) ∈ E → u.2 ≠ v.2 → J s(u, v) ≤ t)
    (hc : ∀ b : B × L, ∑ u, G J (inLayer E b.2) b u ≤ c)
    (hD : ∀ u : B × L, (#{v | s(u, v) ∈ E ∧ u.2 ≠ v.2} : ℝ) ≤ D)
    (hl : t * (D * c - 1) < 1) (a : B × L) :
    ∑ z, G J E a z ≤ c * (1 + D * t * (c / (1 - t * (D * c - 1)))) := by
  have hc0 : 0 ≤ c := (Finset.sum_nonneg fun u _ => G_nonneg _ hJ a u).trans (hc a)
  have hD0 : 0 ≤ D := (Nat.cast_nonneg _).trans (hD a)
  -- one step out of the layer of `b`, in a magnet `E'` with fewer bonds
  have hstep : ∀ (E' : Finset (Sym2 (B × L))) (b : B × L) (X : ℝ), E' ⊆ E → inLayer E b.2 ⊆ E' → 0 ≤ X →
      (∀ u v : B × L, s(u, v) ∈ E → u.2 ≠ v.2 → ∑ z, G J (E.erase s(u, v)) v z ≤ X) →
      ∑ z, G J E' b z ≤ c + t * X * ∑ u, G J (inLayer E b.2) b u * (#{v | s(u, v) ∈ E' ∧ u.2 ≠ v.2} : ℝ) := by
    intro E' b X hsub hF hX hXm
    set F := inLayer E b.2 with hFdef
    have h1 : ∑ z, G J E' b z ≤ ∑ z, G J F b z + ∑ z, exits E' F fun u v => J s(u, v) * G J F b u * G J (E'.erase s(u, v)) v z := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun z _ => leave hJ hJ1 _ E' F (fun e he => hE e (hsub he)) hF rfl b z
    have h2 : (∑ z, exits E' F fun u v => J s(u, v) * G J F b u * G J (E'.erase s(u, v)) v z) =
        exits E' F fun u v => J s(u, v) * G J F b u * ∑ z, G J (E'.erase s(u, v)) v z := by
      simp only [exits]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs
      · rw [Finset.mul_sum]
      · exact Finset.sum_const_zero
    have h3 : (exits E' F fun u v => J s(u, v) * G J F b u * ∑ z, G J (E'.erase s(u, v)) v z) ≤
        t * X * ∑ u, G J F b u * (#{v | s(u, v) ∈ E' ∧ u.2 ≠ v.2} : ℝ) := by
      rw [exits, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      have hG := G_nonneg F hJ b u
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases huv : s(u, v) ∈ E' \ F
      · rw [if_pos huv]
        obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.1 huv
        have hin := hsub hmem
        by_cases hub : u.2 = b.2
        · have hne : u.2 ≠ v.2 := fun h => hnot (mem_inLayer.2 ⟨hin, hub, h ▸ hub⟩)
          have h4 : ∑ z, G J (E'.erase s(u, v)) v z ≤ X :=
            (Finset.sum_le_sum fun z _ => G_mono hJ hJ1 (Finset.erase_subset_erase _ hsub) _ _).trans (hXm u v hin hne)
          have h5 := hvert u v hin hne
          rw [if_pos ⟨hmem, hne⟩, Nat.cast_one, mul_one]
          calc J s(u, v) * G J F b u * ∑ z, G J (E'.erase s(u, v)) v z ≤ (t * G J F b u) * X :=
                mul_le_mul (mul_le_mul_of_nonneg_right h5 hG) h4 (Finset.sum_nonneg fun z _ => G_nonneg _ hJ _ _) (mul_nonneg ht hG)
            _ = t * X * G J F b u := by ring
        · rw [G_other E b u hub]; simp
      · rw [if_neg huv]
        exact mul_nonneg (mul_nonneg ht hX) (mul_nonneg hG (Nat.cast_nonneg _))
    rw [h2] at h1
    have := hc b
    linarith
  -- the largest sum behind a vertical bond
  let P : Finset ((B × L) × (B × L)) := univ.filter fun p => s(p.1, p.2) ∈ E ∧ p.1.2 ≠ p.2.2
  have hmain : ∃ X : ℝ, 0 ≤ X ∧ X ≤ c / (1 - t * (D * c - 1)) ∧
      ∀ u v : B × L, s(u, v) ∈ E → u.2 ≠ v.2 → ∑ z, G J (E.erase s(u, v)) v z ≤ X := by
    rcases P.eq_empty_or_nonempty with hP | hP
    · refine ⟨0, le_rfl, div_nonneg hc0 (by linarith), fun u v h h' => ?_⟩
      have : (u, v) ∈ P := Finset.mem_filter.2 ⟨Finset.mem_univ _, h, h'⟩
      rw [hP] at this
      exact absurd this (Finset.notMem_empty _)
    · obtain ⟨⟨x, b⟩, hp, hmax⟩ := P.exists_max_image (fun p => ∑ z, G J (E.erase s(p.1, p.2)) p.2 z) hP
      obtain ⟨hxb, hne⟩ := (Finset.mem_filter.1 hp).2
      set M := ∑ z, G J (E.erase s(x, b)) b z with hM
      have hM0 : 0 ≤ M := Finset.sum_nonneg fun z _ => G_nonneg _ hJ _ _
      have hMm : ∀ u v : B × L, s(u, v) ∈ E → u.2 ≠ v.2 → ∑ z, G J (E.erase s(u, v)) v z ≤ M :=
        fun u v h h' => hmax (u, v) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h, h'⟩)
      refine ⟨M, hM0, ?_, hMm⟩
      have hF : inLayer E b.2 ⊆ E.erase s(x, b) := fun e he => by
        refine Finset.mem_erase.2 ⟨fun h => ?_, (Finset.mem_filter.1 he).1⟩
        rw [h] at he
        exact hne (mem_inLayer.1 he).2.1
      have h1 := hstep (E.erase s(x, b)) b M (Finset.erase_subset _ _) hF hM0 hMm
      -- the number of ways out: `D` everywhere, `D - 1` at `b` itself
      have h2 : ∑ u, G J (inLayer E b.2) b u * (#{v | s(u, v) ∈ E.erase s(x, b) ∧ u.2 ≠ v.2} : ℝ) ≤ D * c - 1 := by
        have h3 : ∀ u, G J (inLayer E b.2) b u * (#{v | s(u, v) ∈ E.erase s(x, b) ∧ u.2 ≠ v.2} : ℝ) ≤
            G J (inLayer E b.2) b u * D - if b = u then 1 else 0 := by
          intro u
          have hG := G_nonneg (inLayer E b.2) hJ b u
          by_cases hbu : b = u
          · subst hbu
            rw [if_pos rfl, G_self _ hJ, one_mul, one_mul]
            have h4 : #{v | s(b, v) ∈ E.erase s(x, b) ∧ b.2 ≠ v.2} + 1 ≤ #{v | s(b, v) ∈ E ∧ b.2 ≠ v.2} := by
              have h5 : x ∉ ({v | s(b, v) ∈ E.erase s(x, b) ∧ b.2 ≠ v.2} : Finset (B × L)) := fun h => by
                have := (Finset.mem_filter.1 h).2.1
                rw [Sym2.eq_swap] at this
                exact Finset.notMem_erase _ _ this
              rw [← Finset.card_insert_of_notMem h5]
              refine Finset.card_le_card fun v hv => ?_
              rcases Finset.mem_insert.1 hv with rfl | hv
              · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [Sym2.eq_swap], fun h => hne h.symm⟩
              · obtain ⟨_, h6, h7⟩ := Finset.mem_filter.1 hv
                exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_of_mem_erase h6, h7⟩
            have h8 : ((#{v | s(b, v) ∈ E.erase s(x, b) ∧ b.2 ≠ v.2} : ℕ) : ℝ) + 1 ≤ D := le_trans (by exact_mod_cast h4) (hD b)
            linarith
          · rw [if_neg hbu, sub_zero]
            refine mul_le_mul_of_nonneg_left (le_trans ?_ (hD u)) hG
            exact_mod_cast Finset.card_le_card fun v hv => by
              obtain ⟨_, h6, h7⟩ := Finset.mem_filter.1 hv
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_of_mem_erase h6, h7⟩
        refine (Finset.sum_le_sum fun u _ => h3 u).trans ?_
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_ite_eq univ b, if_pos (Finset.mem_univ b)]
        have := mul_le_mul_of_nonneg_right (hc b) hD0
        linarith
      rw [le_div_iff₀ (by linarith)]
      have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg ht hM0)
      nlinarith
  obtain ⟨X, hX0, hXle, hXm⟩ := hmain
  have h1 := hstep E a X (Finset.Subset.refl _) (Finset.filter_subset _ _) hX0 hXm
  have h2 : ∑ u, G J (inLayer E a.2) a u * (#{v | s(u, v) ∈ E ∧ u.2 ≠ v.2} : ℝ) ≤ c * D := by
    refine (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hD u) (G_nonneg _ hJ a u)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hc a) hD0
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg ht hX0)
  have h4 : t * X * (c * D) ≤ t * (c / (1 - t * (D * c - 1))) * (c * D) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXle ht) (mul_nonneg hc0 hD0)
  calc ∑ z, G J E a z ≤ c + t * (c / (1 - t * (D * c - 1))) * (c * D) := by linarith
    _ = c * (1 + D * t * (c / (1 - t * (D * c - 1)))) := by ring

/-! ### The usual form with exponentials -/

/-- The correlation of two spins in the magnet with the bonds `E` and the coupling `K e` on the bond `e`. -/
noncomputable def corr (K : Sym2 (B × L) → ℝ) (E : Finset (Sym2 (B × L))) (a z : B × L) : ℝ :=
  (∑ σ : B × L → ℤˣ, sp (σ a) * sp (σ z) * Real.exp (∑ e ∈ E, K e * sp (bd e σ))) / ∑ σ : B × L → ℤˣ, Real.exp (∑ e ∈ E, K e * sp (bd e σ))

theorem exp_spin (K : ℝ) (x : ℤˣ) : Real.exp (K * sp x) = Real.cosh K * (1 + Real.tanh K * sp x) := by
  have h : Real.cosh K ≠ 0 := (Real.cosh_pos K).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  rcases sp_cases x with hx | hx <;> rw [hx] <;> field_simp <;> rw [Real.cosh_eq, Real.sinh_eq] <;> ring_nf

theorem corr_eq (K : Sym2 (B × L) → ℝ) (E : Finset (Sym2 (B × L))) (a z : B × L) : corr K E a z = G (fun e => Real.tanh (K e)) E a z := by
  have h : ∀ χ : Prods (B × L), ∑ σ, sp (χ σ) * Real.exp (∑ e ∈ E, K e * sp (bd e σ)) = (∏ e ∈ E, Real.cosh (K e)) * SJ (fun e => Real.tanh (K e)) E χ := fun χ => by
    rw [SJ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Real.exp_sum, Finset.prod_congr rfl fun e _ => exp_spin (K e) (bd e σ), Finset.prod_mul_distrib]
    ring
  have hc : (∏ e ∈ E, Real.cosh (K e)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun e _ => (Real.cosh_pos _).ne'
  have h1 : ∑ σ : B × L → ℤˣ, Real.exp (∑ e ∈ E, K e * sp (bd e σ)) = (∏ e ∈ E, Real.cosh (K e)) * SJ (fun e => Real.tanh (K e)) E 1 := by
    rw [← h 1]
    exact Finset.sum_congr rfl fun σ _ => by rw [MonoidHom.one_apply, sp_one, one_mul]
  have h2 : ∑ σ : B × L → ℤˣ, sp (σ a) * sp (σ z) * Real.exp (∑ e ∈ E, K e * sp (bd e σ)) = (∏ e ∈ E, Real.cosh (K e)) * SJ (fun e => Real.tanh (K e)) E (at' a * at' z) := by
    rw [← h]
    exact Finset.sum_congr rfl fun σ _ => by rw [MonoidHom.mul_apply, sp_mul]; rfl
  rw [corr, h1, h2, mul_div_mul_left _ _ hc, G]

theorem tanh_nonneg {K : ℝ} (hK : 0 ≤ K) : 0 ≤ Real.tanh K := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  have := Real.exp_le_exp.2 (show -K ≤ K by linarith)
  exact div_nonneg (by linarith) (Real.cosh_pos K).le

theorem tanh_le_one (K : ℝ) : Real.tanh K ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_one (Real.cosh_pos K), Real.sinh_eq, Real.cosh_eq]
  linarith [Real.exp_pos (-K)]

/-- **Theorem 1 (a) for finite networks, in the usual form.** `K e ≥ 0` are the couplings. `t` bounds `tanh K` on the bonds between layers, `c` the
susceptibility of every layer alone, and `D` the number of bonds from an atom to other layers. If `t (D c - 1) < 1`, then the susceptibility of the whole is bounded. -/
theorem layers_exp (K : Sym2 (B × L) → ℝ) (hK : ∀ e, 0 ≤ K e) (E : Finset (Sym2 (B × L))) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (t c D : ℝ) (ht : 0 ≤ t)
    (hvert : ∀ u v : B × L, s(u, v) ∈ E → u.2 ≠ v.2 → Real.tanh (K s(u, v)) ≤ t)
    (hc : ∀ b : B × L, ∑ u, corr K (inLayer E b.2) b u ≤ c)
    (hD : ∀ u : B × L, (#{v | s(u, v) ∈ E ∧ u.2 ≠ v.2} : ℝ) ≤ D)
    (hl : t * (D * c - 1) < 1) (a : B × L) :
    ∑ z, corr K E a z ≤ c * (1 + D * t * (c / (1 - t * (D * c - 1)))) := by
  simp only [corr_eq] at hc ⊢
  exact layers (fun e => tanh_nonneg (hK e)) (fun e => tanh_le_one _) E hE t c D ht hvert hc hD hl a

end Magnet

end LayerFile

#print axioms Magnet.leave
#print axioms Magnet.layers
#print axioms Magnet.layers_exp
