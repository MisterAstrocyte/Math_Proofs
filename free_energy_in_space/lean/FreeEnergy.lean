import Covering
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Sym
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-
  Free energy of the magnet: the finite steps behind two theorems, for Lean 4 with Mathlib (checked with version 4.33.0 of both). 28 December 2026.
  Covering.lean has to be compiled before (it defines `Net`, `sp`).

  `Magnet.glue`          Two equal networks are joined by two chains of m+1 and n+1 bonds between equal atoms. The partition function at ANY COMPLEX coupling K is
                         2^(m+n) (cosh K ^ (m+n+2) Z² + sinh K ^ (m+n+2) Y²), with Z the partition function of one network and Y its sum with the two spins in front.
  `Magnet.omitted`       So if the glued network and Z are not zero at K, then (Y/Z)² tanh K ^ (m+n+2) ≠ -1.
  `Magnet.add_atom`      Adding one atom with three bonds: the sum over its spin.
  `Magnet.growth_upper`, `Magnet.growth_lower`   A positive test vector gives limits for the growth of the powers of a matrix with entries ≥ 0 (Collatz, Wielandt).
  `Magnet.one_step`      The sum over all states of a magnet with one more atom is 2 (1 + t² (sum of the three correlations of its neighbours)) times the sum without it.
  `Magnet.gain_window`   This gain grows if bonds are added, also bonds of strength 1 that tie atoms to a fixed atom (Griffiths' second inequality, proved here as well). So the gain in a magnet
                         lies between the gain in a part of it with free walls and the gain in a larger magnet in which all atoms outside the part are fixed.
  `Magnet.tied`          What a bond of strength 1 is.
  `Magnet.all_steps`     Many steps together.
  NOT CHECKED HERE: that the shifted cubes of the lattice fit into each other, the limits of large magnets, Schottky's theorem, percolation in slabs, and every number of the table.
  There is no `sorry`. Made with Claude, an AI model by Anthropic.
-/
namespace Magnet
open Finset

/-- the weight of a state at a complex coupling -/
noncomputable def cw (N : Net) (K : ℂ) (σ : N.V → ℤˣ) : ℂ := ∏ e, Complex.exp (K * ((sp (σ (N.a e)) : ℂ) * (sp (σ (N.b e)) : ℂ)))
/-- the partition function at a complex coupling -/
noncomputable def cZ (N : Net) (K : ℂ) : ℂ := ∑ σ, cw N K σ
/-- the same sum with the spins of the atoms `a` and `c` in front -/
noncomputable def cY (N : Net) (K : ℂ) (a c : N.V) : ℂ := ∑ σ, (sp (σ a) : ℂ) * (sp (σ c) : ℂ) * cw N K σ
/-- a chain of `m+1` bonds between two spins, summed over the `m` spins inside -/
noncomputable def chain (K : ℂ) : ℕ → ℤˣ → ℤˣ → ℂ
  | 0, s, t => Complex.exp (K * ((sp s : ℂ) * (sp t : ℂ)))
  | m + 1, s, t => ∑ u : ℤˣ, chain K m s u * Complex.exp (K * ((sp u : ℂ) * (sp t : ℂ)))
/-- the partition function of two copies of `N`, joined by a chain between the two atoms `a` and a chain between the two atoms `c` -/
noncomputable def glued (N : Net) (K : ℂ) (a c : N.V) (m n : ℕ) : ℂ :=
  ∑ σ : N.V → ℤˣ, ∑ τ : N.V → ℤˣ, cw N K σ * cw N K τ * chain K m (σ a) (τ a) * chain K n (σ c) (τ c)

theorem bond_exp (K : ℂ) (s t : ℤˣ) : Complex.exp (K * ((sp s : ℂ) * (sp t : ℂ))) = Complex.cosh K + Complex.sinh K * ((sp s : ℂ) * (sp t : ℂ)) := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp [Complex.cosh_add_sinh, ← sub_eq_add_neg, Complex.cosh_sub_sinh]

theorem sum_units (f : ℤˣ → ℂ) : ∑ u, f u = f 1 + f (-1) := by
  rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide)]

theorem chain_eq (K : ℂ) (m : ℕ) (s t : ℤˣ) :
    chain K m s t = 2 ^ m * (Complex.cosh K ^ (m + 1) + Complex.sinh K ^ (m + 1) * ((sp s : ℂ) * (sp t : ℂ))) := by
  induction m generalizing t with
  | zero => simp [chain, bond_exp]
  | succ m ih =>
    rw [chain, sum_units, ih, ih, bond_exp, bond_exp]
    simp only [sp_one, sp_neg_one, Complex.ofReal_one, Complex.ofReal_neg]
    ring

theorem cw_flip (N : Net) (K : ℂ) (σ : N.V → ℤˣ) : cw N K (-σ) = cw N K σ := by
  unfold cw
  refine Finset.prod_congr rfl fun e _ => ?_
  have h : ∀ x : ℤˣ, sp (-x) = - sp x := fun x => by simp [sp]
  simp [h]

/-- one spin alone has the mean value zero -/
theorem odd_zero (N : Net) (K : ℂ) (a : N.V) : ∑ σ, (sp (σ a) : ℂ) * cw N K σ = 0 := by
  have h := Equiv.sum_comp (Equiv.neg (N.V → ℤˣ)) (fun σ => (sp (σ a) : ℂ) * cw N K σ)
  have e : ∀ σ : N.V → ℤˣ, (sp ((Equiv.neg (N.V → ℤˣ)) σ a) : ℂ) * cw N K ((Equiv.neg (N.V → ℤˣ)) σ) = -((sp (σ a) : ℂ) * cw N K σ) := by
    intro σ
    have h : ∀ x : ℤˣ, sp (-x) = - sp x := fun x => by simp [sp]
    simp only [Equiv.neg_apply, Pi.neg_apply, cw_flip, h]
    push_cast; ring
  rw [Finset.sum_congr rfl fun σ _ => e σ, Finset.sum_neg_distrib] at h
  exact self_eq_neg.mp h.symm

/-- **Two copies joined by two chains**, at every complex coupling. -/
theorem glue (N : Net) (K : ℂ) (a c : N.V) (m n : ℕ) :
    glued N K a c m n = 2 ^ (m + n) * (Complex.cosh K ^ (m + n + 2) * cZ N K ^ 2 + Complex.sinh K ^ (m + n + 2) * cY N K a c ^ 2) := by
  set C := Complex.cosh K with hC
  set S := Complex.sinh K with hS
  have e : ∀ σ τ : N.V → ℤˣ, cw N K σ * cw N K τ * chain K m (σ a) (τ a) * chain K n (σ c) (τ c)
      = 2 ^ (m + n) * (C ^ (m + n + 2) * (cw N K σ * cw N K τ)
        + S ^ (m + 1) * C ^ (n + 1) * (((sp (σ a) : ℂ) * cw N K σ) * ((sp (τ a) : ℂ) * cw N K τ))
        + C ^ (m + 1) * S ^ (n + 1) * (((sp (σ c) : ℂ) * cw N K σ) * ((sp (τ c) : ℂ) * cw N K τ))
        + S ^ (m + n + 2) * (((sp (σ a) : ℂ) * (sp (σ c) : ℂ) * cw N K σ) * ((sp (τ a) : ℂ) * (sp (τ c) : ℂ) * cw N K τ))) := by
    intro σ τ
    rw [chain_eq, chain_eq, ← hC, ← hS]; ring
  unfold glued
  simp only [e, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, odd_zero]
  unfold cZ cY
  ring

/-- **The omitted value**: no zero of the glued network means that the square of the correlation misses `-1 / tanh^(m+n+2)`. -/
theorem omitted (N : Net) (K : ℂ) (a c : N.V) (m n : ℕ) (h : glued N K a c m n ≠ 0) (hZ : cZ N K ≠ 0) (hC : Complex.cosh K ≠ 0) :
    (cY N K a c / cZ N K) ^ 2 * Complex.tanh K ^ (m + n + 2) ≠ -1 := by
  intro h1
  apply h
  rw [glue]
  rw [Complex.tanh_eq_sinh_div_cosh, div_pow, div_pow] at h1
  have h2 : cY N K a c ^ 2 * Complex.sinh K ^ (m + n + 2) = -(cZ N K ^ 2 * Complex.cosh K ^ (m + n + 2)) := by
    field_simp at h1
    linear_combination h1
  linear_combination (2 : ℂ) ^ (m + n) * h2

/-- **One more atom** with bonds to three spins `x`, `y`, `z`. -/
theorem add_atom (K : ℝ) (x y z : ℤˣ) :
    ∑ s : ℤˣ, Real.exp (K * sp s * (sp x + sp y + sp z))
      = 2 * Real.cosh K ^ 3 * (1 + Real.tanh K ^ 2 * (sp x * sp y + sp x * sp z + sp y * sp z)) := by
  have hc : Real.cosh K ≠ 0 := (Real.cosh_pos K).ne'
  have b : ∀ s t : ℤˣ, Real.exp (K * sp s * sp t) = Real.cosh K + Real.sinh K * (sp s * sp t) := by
    intro s t
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
      simp [Real.cosh_add_sinh, ← sub_eq_add_neg, Real.cosh_sub_sinh]
  have e : ∀ s : ℤˣ, Real.exp (K * sp s * (sp x + sp y + sp z)) = (Real.cosh K + Real.sinh K * (sp s * sp x)) * (Real.cosh K + Real.sinh K * (sp s * sp y))
      * (Real.cosh K + Real.sinh K * (sp s * sp z)) := by
    intro s; rw [mul_add, mul_add, Real.exp_add, Real.exp_add, b, b, b]
  rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide), e, e, Real.tanh_eq_sinh_div_cosh]
  simp only [sp_one, sp_neg_one]
  field_simp
  ring

section Growth
variable {ι : Type} [Fintype ι] (M : ι → ι → ℝ)
/-- one layer more -/
def layer (v : ι → ℝ) : ι → ℝ := fun i => ∑ j, M i j * v j
/-- **Limit from above**: `M v ≤ u v` for a test vector gives growth at most `u` for every start `w ≤ v`. -/
theorem growth_upper (hM : ∀ i j, 0 ≤ M i j) (v w : ι → ℝ) (u : ℝ) (hu : 0 ≤ u) (h : ∀ i, layer M v i ≤ u * v i) (hw : ∀ i, w i ≤ v i) (n : ℕ) (i : ι) :
    ((layer M)^[n] w) i ≤ u ^ n * v i := by
  induction n generalizing i with
  | zero => simpa using hw i
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc layer M ((layer M)^[n] w) i ≤ ∑ j, M i j * (u ^ n * v j) := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hM i j)
      _ = u ^ n * layer M v i := by unfold layer; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ u ^ n * (u * v i) := mul_le_mul_of_nonneg_left (h i) (pow_nonneg hu n)
      _ = u ^ (n + 1) * v i := by ring
/-- **Limit from below**: `l v ≤ M v` gives growth at least `l` for every start `w ≥ v`. -/
theorem growth_lower (hM : ∀ i j, 0 ≤ M i j) (v w : ι → ℝ) (l : ℝ) (hl : 0 ≤ l) (h : ∀ i, l * v i ≤ layer M v i) (hw : ∀ i, v i ≤ w i) (n : ℕ) (i : ι) :
    l ^ n * v i ≤ ((layer M)^[n] w) i := by
  induction n generalizing i with
  | zero => simpa using hw i
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc l ^ (n + 1) * v i = l ^ n * (l * v i) := by ring
      _ ≤ l ^ n * layer M v i := mul_le_mul_of_nonneg_left (h i) (pow_nonneg hl n)
      _ = ∑ j, M i j * (l ^ n * v j) := by unfold layer; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ layer M ((layer M)^[n] w) i := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hM i j)
end Growth

/-! ### One more atom: Griffiths' inequality and the window for the gain
  The first part (up to `griffiths_two'`) is taken from the file CriticalTemperature.lean of an earlier paper of the author. -/
section Gain
variable {V : Type*}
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


variable (E : Finset (Sym2 V))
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

/-- the correlation of the spins of `a` and `b` in the magnet with the bonds `E` of strength `J e = tanh K_e` -/
noncomputable def GJ (J : Sym2 V → ℝ) (E : Finset (Sym2 V)) (a b : V) : ℝ := SJ J E (at' a * at' b) / SJ J E 1

/-- a bond of strength 1 ties two atoms: only states with equal spins count. An atom that is tied to a fixed atom `g` is a fixed atom. -/
theorem tied (x y : ℤˣ) : 1 + 1 * (sp x * sp y) = if x = y then 2 else 0 := by
  rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl <;> simp <;> norm_num

/-- More bonds (also bonds of strength 1) make every correlation larger. -/
theorem GJ_mono (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (hJ1 : ∀ e, J e ≤ 1) {E F : Finset (Sym2 V)} (h : E ⊆ F) (a b : V) : GJ J E a b ≤ GJ J F a b := by
  have one : ∀ (E : Finset (Sym2 V)) (e : Sym2 V), GJ J E a b ≤ GJ J (insert e E) a b := by
    intro E e
    by_cases he : e ∈ E
    · rw [Finset.insert_eq_of_mem he]
    · rw [GJ, GJ, div_le_div_iff₀ (SJ_one_pos E J hJ) (SJ_one_pos _ J hJ), SJ_insert E J he, SJ_insert E J he, one_mul]
      have h2 := griffiths_two' E J hJ hJ1 (at' a * at' b) (bd e)
      nlinarith [hJ e, mul_le_mul_of_nonneg_left h2 (hJ e)]
  have key : ∀ D : Finset (Sym2 V), GJ J E a b ≤ GJ J (E ∪ D) a b := fun D => by
    induction D using Finset.induction_on with
    | empty => rw [Finset.union_empty]
    | insert e D _ ih => rw [Finset.union_insert]; exact ih.trans (one _ e)
  have := key (F \ E)
  rwa [Finset.union_sdiff_of_subset h] at this

/-- the gain of one more atom with bonds of strength `t` to the atoms `x`, `y`, `z` -/
noncomputable def gain (J : Sym2 V → ℝ) (t : ℝ) (E : Finset (Sym2 V)) (x y z : V) : ℝ := 1 + t ^ 2 * (GJ J E x y + GJ J E x z + GJ J E y z)

/-- **The formula for one step**: the sum over all states of the magnet with the new atom is `2 · gain` times the sum without it. -/
theorem one_step (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (t : ℝ) (x y z : V) :
    ∑ σ : V → ℤˣ, ∑ s : ℤˣ, (∏ e ∈ E, (1 + J e * sp (bd e σ))) * ((1 + t * (sp s * sp (σ x))) * (1 + t * (sp s * sp (σ y))) * (1 + t * (sp s * sp (σ z))))
      = 2 * gain J t E x y z * SJ J E 1 := by
  have h0 := (SJ_one_pos E J hJ).ne'
  have e1 : ∀ σ : V → ℤˣ, ∑ s : ℤˣ, (∏ e ∈ E, (1 + J e * sp (bd e σ))) * ((1 + t * (sp s * sp (σ x))) * (1 + t * (sp s * sp (σ y))) * (1 + t * (sp s * sp (σ z))))
      = 2 * (sp ((1 : Prods V) σ) * ∏ e ∈ E, (1 + J e * sp (bd e σ))) + 2 * t ^ 2 * (sp ((at' x * at' y) σ) * ∏ e ∈ E, (1 + J e * sp (bd e σ)))
        + 2 * t ^ 2 * (sp ((at' x * at' z) σ) * ∏ e ∈ E, (1 + J e * sp (bd e σ))) + 2 * t ^ 2 * (sp ((at' y * at' z) σ) * ∏ e ∈ E, (1 + J e * sp (bd e σ))) := by
    intro σ
    rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide)]
    simp only [MonoidHom.mul_apply, MonoidHom.one_apply, sp_mul, sp_one, sp_neg_one, at', Pi.evalMonoidHom_apply]
    ring
  rw [Finset.sum_congr rfl fun σ _ => e1 σ, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  change 2 * SJ J E 1 + 2 * t ^ 2 * SJ J E (at' x * at' y) + 2 * t ^ 2 * SJ J E (at' x * at' z) + 2 * t ^ 2 * SJ J E (at' y * at' z) = _
  rw [gain, GJ, GJ, GJ]
  field_simp
  ring

/-- **The window for one step** (the comparison of steps in the paper): if `A` are the bonds of a part, `P` those of the magnet that is there, and `F` those with more atoms and with ties to a
    fixed atom, then the gain in `P` lies between the gains in `A` and `F`. -/
theorem gain_window (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (hJ1 : ∀ e, J e ≤ 1) (t : ℝ) {A P F : Finset (Sym2 V)} (h1 : A ⊆ P) (h2 : P ⊆ F) (x y z : V) :
    gain J t A x y z ≤ gain J t P x y z ∧ gain J t P x y z ≤ gain J t F x y z := by
  have m := fun {E F : Finset (Sym2 V)} (h : E ⊆ F) (a b : V) => GJ_mono J hJ hJ1 h a b
  constructor <;> unfold gain <;> gcongr
  exacts [m h1 x y, m h1 x z, m h1 y z, m h2 x y, m h2 x z, m h2 y z]

/-- **All steps together**: if every step multiplies by a number between `l` and `u`, then `n` steps multiply by a number between `l^n` and `u^n`. -/
theorem all_steps (Z : ℕ → ℝ) (l u : ℝ) (hl : 0 ≤ l) (hu : 0 ≤ u) (n : ℕ) (h1 : ∀ k < n, l * Z k ≤ Z (k + 1)) (h2 : ∀ k < n, Z (k + 1) ≤ u * Z k) :
    l ^ n * Z 0 ≤ Z n ∧ Z n ≤ u ^ n * Z 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (fun k hk => h1 k (by omega)) (fun k hk => h2 k (by omega))
    constructor
    · calc l ^ (n + 1) * Z 0 = l * (l ^ n * Z 0) := by ring
        _ ≤ l * Z n := mul_le_mul_of_nonneg_left a hl
        _ ≤ Z (n + 1) := h1 n (by omega)
    · calc Z (n + 1) ≤ u * Z n := h2 n (by omega)
        _ ≤ u * (u ^ n * Z 0) := mul_le_mul_of_nonneg_left b hu
        _ = u ^ (n + 1) * Z 0 := by ring
end Gain

end Magnet
#print axioms Magnet.glue
#print axioms Magnet.omitted
#print axioms Magnet.add_atom
#print axioms Magnet.growth_upper
#print axioms Magnet.growth_lower
#print axioms Magnet.one_step
#print axioms Magnet.gain_window
#print axioms Magnet.tied
#print axioms Magnet.all_steps
