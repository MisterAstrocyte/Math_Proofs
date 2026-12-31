import Flow

/-
  The clusters of a magnet and of percolation: two thirds. For Lean 4 with Mathlib (checked with version 4.33.0 of both). 28 December 2026.
  It belongs to the paper "Two thirds: how much the clusters of a magnet and of percolation can fluctuate".
  Covering.lean, Walls.lean, Windows.lean, CircleTheorem.lean, Scaling.lean and Flow.lean (from earlier papers) have to be compiled before.

  THE SETTING. `Net` is a finite network of atoms and bonds. `ω` is the set of the open bonds, `cl N ω v` the cluster of the atom `v`, `mass N f ω c` the sum of the numbers `f v` over the
  atoms of the cluster `c` (for `f = 1` the number of its atoms), `squares` the sum of the squares of the masses of all clusters, `fourths` the sum of their fourth powers.
  Two models:  `fk N K` is the mean value in the random-cluster model with two colours, weight `∏ p ∏ (1 - p) 2 ^ (number of clusters)`, `p = 1 - exp (-2 K)`: the magnet of Ising.
               `perc p`  is the mean value for independent bonds: ordinary percolation.

  THE THEOREMS
    `Magnet.fk_expansion`           The expansion of Fortuin and Kasteleyn for a finite network.
    `Magnet.second_moment`, `fourth_moment`, `field_clusters`   ⟨S²⟩ = E Σ m²,  ⟨S⁴⟩ = E (3 (Σ m²)² - 2 Σ m⁴),  ⟨exp h S⟩ = E ∏ cosh (h m), with S = Σ f σ.
    `Magnet.cluster_variance`       The magnet, K ≥ 0, f ≥ 0:   Var (Σ m²) ≤ (2/3) E Σ m⁴.
    `Magnet.cluster_variance_count` The magnet, f = 1, two atoms or more:   Var (Σ n²) ≤ (2/3) (E Σ n⁴ - E Σ n²).
    `Magnet.cluster_gauss`          The magnet:   E ∏ cosh (h m) ≤ exp (h² E Σ m² / 2).
    `Magnet.cluster_tail`           The magnet:   P (Σ m² ≥ u² E Σ m²) ≤ 2 exp (-u²/2)  for u ≥ 0.
    `Magnet.van_den_berg_kesten`    The inequality of van den Berg and Kesten for events "there is an open set of bonds from a family".
    `Magnet.percolation_four`       Percolation:   P (x, y, z, t are joined in pairs, or all four) ≤ P(x~y) P(z~t) + P(x~z) P(y~t) + P(x~t) P(y~z).
    `Magnet.percolation_variance`   Percolation:   Var (Σ m²) ≤ (2/3) E Σ m⁴.

  There is no `sorry`. The last lines print the axioms: only propext, Classical.choice and Quot.sound.
  WHAT A READER HAS TO CHECK: the definitions `Net`, `sp`, `Z` (Covering.lean), `num`, `mean` (Windows.lean), `smag`, `total` (Scaling.lean), `joined`, `Cl`, `cl`, `mass`, `popen`, `wfk`, `fk`,
  `squares`, `fourths`, `wp`, `perc`, `ind`, `conn`, `even4` (this file), and the statements of the theorems.
  NOT CHECKED HERE: the sharper form of the variance inequality, more than four atoms and the tail for percolation, the infinite lattice, all numbers.
  Made with Claude, an AI model by Anthropic.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace Magnet
open Finset

/-! ### 1. Independent signs -/
section signs
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- a sum with one free sign is zero -/
theorem flip_sum (c : ι) (G : (ι → ℤˣ) → ℝ) (hG : ∀ τ, G (τ * Pi.mulSingle c (-1)) = G τ) : ∑ τ : ι → ℤˣ, sp (τ c) * G τ = 0 := by
  have h := Equiv.sum_comp (Equiv.mulRight (Pi.mulSingle c (-1) : ι → ℤˣ)) (fun τ => sp (τ c) * G τ)
  have e : ∀ τ : ι → ℤˣ, sp ((Equiv.mulRight (Pi.mulSingle c (-1) : ι → ℤˣ)) τ c) * G ((Equiv.mulRight (Pi.mulSingle c (-1) : ι → ℤˣ)) τ) = -(sp (τ c) * G τ) := by
    intro τ
    rw [Equiv.coe_mulRight, hG]
    have n : sp (-τ c) = -sp (τ c) := by simp [sp]
    simp [n]
  rw [Finset.sum_congr rfl fun τ _ => e τ, Finset.sum_neg_distrib] at h
  linarith

/-- the second and the fourth moment of a sum of numbers with independent signs -/
theorem sign_moments (m : ι → ℝ) (s : Finset ι) :
    (∑ τ : ι → ℤˣ, (∑ i ∈ s, m i * sp (τ i)) ^ 2 = (Fintype.card (ι → ℤˣ) : ℝ) * ∑ i ∈ s, m i ^ 2) ∧
    (∑ τ : ι → ℤˣ, (∑ i ∈ s, m i * sp (τ i)) ^ 4 = (Fintype.card (ι → ℤˣ) : ℝ) * (3 * (∑ i ∈ s, m i ^ 2) ^ 2 - 2 * ∑ i ∈ s, m i ^ 4)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨i2, i4⟩ := ih
    have inv : ∀ τ : ι → ℤˣ, (∑ i ∈ s, m i * sp ((τ * Pi.mulSingle a (-1) : ι → ℤˣ) i)) = ∑ i ∈ s, m i * sp (τ i) := fun τ =>
      Finset.sum_congr rfl fun i hi => by
        have : i ≠ a := fun h => ha (h ▸ hi)
        simp [Pi.mulSingle_eq_of_ne this]
    have f1 := flip_sum a (fun τ => ∑ i ∈ s, m i * sp (τ i)) inv
    have f3 := flip_sum a (fun τ => (∑ i ∈ s, m i * sp (τ i)) ^ 3) (fun τ => by simp only [inv])
    have sq : ∀ τ : ι → ℤˣ, sp (τ a) ^ 2 = 1 := fun τ => by rw [pow_two, sp_sq]
    have hc : ∀ x : ℝ, ∑ _τ : ι → ℤˣ, x = (Fintype.card (ι → ℤˣ) : ℝ) * x := fun x => by simp
    simp only [Finset.sum_insert ha]
    constructor
    · have e : ∀ τ : ι → ℤˣ, (m a * sp (τ a) + ∑ i ∈ s, m i * sp (τ i)) ^ 2 = m a ^ 2 + 2 * m a * (sp (τ a) * ∑ i ∈ s, m i * sp (τ i)) + (∑ i ∈ s, m i * sp (τ i)) ^ 2 := fun τ => by
        linear_combination m a ^ 2 * sq τ
      rw [Finset.sum_congr rfl fun τ _ => e τ, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, f1, i2, hc]
      ring
    · have e : ∀ τ : ι → ℤˣ, (m a * sp (τ a) + ∑ i ∈ s, m i * sp (τ i)) ^ 4 = m a ^ 4 + 4 * m a ^ 3 * (sp (τ a) * ∑ i ∈ s, m i * sp (τ i))
          + 6 * m a ^ 2 * (∑ i ∈ s, m i * sp (τ i)) ^ 2 + 4 * m a * (sp (τ a) * (∑ i ∈ s, m i * sp (τ i)) ^ 3) + (∑ i ∈ s, m i * sp (τ i)) ^ 4 := fun τ => by
        linear_combination (m a ^ 4 * (sp (τ a) ^ 2 + 1) + 4 * m a ^ 3 * sp (τ a) * (∑ i ∈ s, m i * sp (τ i)) + 6 * m a ^ 2 * (∑ i ∈ s, m i * sp (τ i)) ^ 2) * sq τ
      rw [Finset.sum_congr rfl fun τ _ => e τ]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [f1, f3, i2, i4, hc]
      ring

/-- the exponential of a sum of numbers with independent signs -/
theorem sign_exp (m : ι → ℝ) (h : ℝ) : ∑ τ : ι → ℤˣ, Real.exp (h * ∑ i, m i * sp (τ i)) = (Fintype.card (ι → ℤˣ) : ℝ) * ∏ i, Real.cosh (h * m i) := by
  have := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset ℤˣ)) (fun i s => Real.exp (h * (m i * sp s)))
  rw [Fintype.piFinset_univ] at this
  have e : ∀ τ : ι → ℤˣ, Real.exp (h * ∑ i, m i * sp (τ i)) = ∏ i, Real.exp (h * (m i * sp (τ i))) := fun τ => by
    rw [Finset.mul_sum, Real.exp_sum]
  rw [Finset.sum_congr rfl fun τ _ => e τ, ← this]
  have e2 : ∀ i, ∑ s : ℤˣ, Real.exp (h * (m i * sp s)) = 2 * Real.cosh (h * m i) := fun i => by
    rw [sum_sign, Real.cosh_eq]
    simp only [sp_one, sp_neg_one]
    ring_nf
  rw [Finset.prod_congr rfl fun i _ => e2 i, Finset.prod_mul_distrib]
  congr 1
  simp

/-- `cosh` of the length is at most the product of the `cosh` -/
theorem cosh_length (m : ι → ℝ) (h : ℝ) : Real.cosh (h * √(∑ i, m i ^ 2)) ≤ ∏ i, Real.cosh (h * m i) := by
  obtain ⟨s2, s4⟩ := sign_moments m Finset.univ
  have se := sign_exp m h
  have se' := sign_exp m (-h)
  set c : ℝ := (Fintype.card (ι → ℤˣ) : ℝ) with hc
  have c0 : 0 < c := by rw [hc]; exact_mod_cast Fintype.card_pos
  have X0 : 0 ≤ ∑ i, m i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases X0.eq_or_lt with h0 | h0
  · rw [← h0]
    simp only [Real.sqrt_zero, mul_zero, Real.cosh_zero]
    calc (1 : ℝ) = ∏ _i : ι, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) fun i _ => Real.one_le_cosh _
  · let p : (ι → ℤˣ) → ℝ := fun _ => c⁻¹
    let T : (ι → ℤˣ) → ℝ := fun τ => ∑ i, m i * sp (τ i)
    have eA : ∑ τ, p τ * T τ ^ 2 = ∑ i, m i ^ 2 := by
      simp only [p, T]; rw [← Finset.mul_sum, s2, ← mul_assoc, inv_mul_cancel₀ c0.ne', one_mul]
    have eB : ∑ τ, p τ * T τ ^ 4 = 3 * (∑ i, m i ^ 2) ^ 2 - 2 * ∑ i, m i ^ 4 := by
      simp only [p, T]; rw [← Finset.mul_sum, s4, ← mul_assoc, inv_mul_cancel₀ c0.ne', one_mul]
    have e1 : ∑ τ, p τ = 1 := by
      simp only [p, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact mul_inv_cancel₀ c0.ne'
    have eC : ∑ τ, p τ * Real.cosh (h * T τ) = ∏ i, Real.cosh (h * m i) := by
      have : ∀ τ, p τ * Real.cosh (h * T τ) = c⁻¹ * ((Real.exp (h * T τ) + Real.exp (-h * T τ)) / 2) := fun τ => by rw [Real.cosh_eq, neg_mul]
      rw [Finset.sum_congr rfl fun τ _ => this τ, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
      simp only [T]
      rw [se, se']
      have : ∏ i, Real.cosh (-h * m i) = ∏ i, Real.cosh (h * m i) := Finset.prod_congr rfl fun i _ => by rw [neg_mul, Real.cosh_neg]
      rw [this]
      field_simp
      ring
    have Y : ∑ i, m i ^ 4 ≤ (∑ i, m i ^ 2) ^ 2 := by
      rw [pow_two (∑ i, m i ^ 2), Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have : m i ^ 2 ≤ ∑ j, m j ^ 2 := Finset.single_le_sum (f := fun j => m j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      nlinarith [sq_nonneg (m i)]
    have k1 := cosh_lower p T (fun _ => (inv_pos.mpr c0).le) e1 (by rw [eA]; exact h0) h
    rw [eA, eB, eC] at k1
    exact (lower_ge_cosh _ _ h h0 (by nlinarith [pow_pos h0 2]) (by linarith)).trans k1

end signs

/-! ### 2. The clusters of Fortuin and Kasteleyn -/
section clusters
variable (N : Net) (K : N.E → ℝ)

/-- two atoms belong together if a chain of open bonds joins them; `ω` is the set of the open bonds -/
def joined (ω : Finset N.E) : Setoid N.V := Relation.EqvGen.setoid fun x y => ∃ e ∈ ω, N.a e = x ∧ N.b e = y

/-- the clusters -/
abbrev Cl (ω : Finset N.E) : Type := Quotient (joined N ω)
noncomputable instance (ω : Finset N.E) : Fintype (Cl N ω) := Fintype.ofFinite _
noncomputable instance (ω : Finset N.E) : DecidableEq (Cl N ω) := Classical.decEq _

/-- the cluster of an atom -/
def cl (ω : Finset N.E) (v : N.V) : Cl N ω := Quotient.mk (joined N ω) v

/-- the mass of a cluster: the sum of the numbers `f` over its atoms (`f = 1`: the number of its atoms) -/
noncomputable def mass (f : N.V → ℝ) (ω : Finset N.E) (c : Cl N ω) : ℝ := ∑ v, if cl N ω v = c then f v else 0

/-- the probability that a bond is open if its ends have equal spins -/
noncomputable def popen (e : N.E) : ℝ := 1 - Real.exp (-2 * K e)

/-- the weight of a set of open bonds: `∏ p · ∏ (1 - p) · 2 ^ (number of clusters)` -/
noncomputable def wfk (ω : Finset N.E) : ℝ := (∏ e ∈ ω, popen N K e) * (∏ e ∈ Finset.univ \ ω, (1 - popen N K e)) * 2 ^ Fintype.card (Cl N ω)

/-- the mean value in the random-cluster model with two colours -/
noncomputable def fk (G : Finset N.E → ℝ) : ℝ := (∑ ω, wfk N K ω * G ω) / ∑ ω, wfk N K ω

variable {N}

theorem joined_const (ω : Finset N.E) (σ : N.V → ℤˣ) (h : ∀ e ∈ ω, σ (N.a e) = σ (N.b e)) (x y : N.V) (hxy : Relation.EqvGen (fun x y => ∃ e ∈ ω, N.a e = x ∧ N.b e = y) x y) : σ x = σ y := by
  induction hxy with
  | rel x y r => obtain ⟨e, he, rfl, rfl⟩ := r; exact h e he
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ i1 i2 => exact i1.trans i2

/-- states that are constant on the clusters are choices of a sign for every cluster -/
theorem sum_compat (ω : Finset N.E) (F : (N.V → ℤˣ) → ℝ) :
    (∑ σ : N.V → ℤˣ, if ∀ e ∈ ω, σ (N.a e) = σ (N.b e) then F σ else 0) = ∑ τ : Cl N ω → ℤˣ, F fun v => τ (cl N ω v) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun τ _ => fun v => τ (cl N ω v)) ?_ ?_ ?_ ?_
  · intro τ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => ?_⟩
    exact congrArg τ (Quotient.sound (Relation.EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩))
  · intro τ _ τ' _ h
    funext c
    induction c using Quotient.ind with
    | _ v => exact congrFun h v
  · intro σ hσ
    have h := (Finset.mem_filter.mp hσ).2
    exact ⟨fun c => Quotient.lift σ (fun x y hxy => joined_const ω σ h x y hxy) c, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

/-- the magnetization of a state that is constant on the clusters -/
theorem smag_clusters (f : N.V → ℝ) (ω : Finset N.E) (τ : Cl N ω → ℤˣ) : smag N f (fun v => τ (cl N ω v)) = ∑ c, mass N f ω c * sp (τ c) := by
  unfold smag mass
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single (cl N ω v)]
  · simp
  · intro c _ hc
    rw [if_neg (Ne.symm hc), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

variable (N)

/-- one bond: with probability `p` it is open and binds the two spins -/
theorem bond_split (k : ℝ) (x y : ℤˣ) : Real.exp (k * (sp x * sp y)) = Real.exp k * ((if x = y then 1 - Real.exp (-2 * k) else 0) + (1 - (1 - Real.exp (-2 * k)))) := by
  by_cases h : x = y
  · subst h; rw [sp_sq, if_pos rfl]; ring_nf
  · have : sp x * sp y = -1 := by
      rcases Int.units_eq_one_or x with hx | hx <;> rcases Int.units_eq_one_or y with hy | hy <;> subst hx <;> subst hy <;> simp at h ⊢
    rw [this, if_neg h, zero_add, sub_sub_cancel, ← Real.exp_add]
    congr 1; ring

/-- **The expansion of Fortuin and Kasteleyn** -/
theorem fk_expansion (F : (N.V → ℤˣ) → ℝ) :
    num N K F = (∏ e, Real.exp (K e)) * ∑ ω : Finset N.E, ((∏ e ∈ ω, popen N K e) * ∏ e ∈ Finset.univ \ ω, (1 - popen N K e)) * ∑ τ : Cl N ω → ℤˣ, F fun v => τ (cl N ω v) := by
  unfold num
  have e : ∀ σ : N.V → ℤˣ, F σ * ∏ e, Real.exp (K e * (sp (σ (N.a e)) * sp (σ (N.b e)))) =
      ∑ ω : Finset N.E, (∏ e, Real.exp (K e)) * (((∏ e ∈ ω, popen N K e) * ∏ e ∈ Finset.univ \ ω, (1 - popen N K e)) * if ∀ e ∈ ω, σ (N.a e) = σ (N.b e) then F σ else 0) := by
    intro σ
    rw [Finset.prod_congr rfl fun e _ => bond_split (K e) (σ (N.a e)) (σ (N.b e)), Finset.prod_mul_distrib, Finset.prod_add, Finset.powerset_univ, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.prod_ite_zero]
    unfold popen
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun σ _ => e σ, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_compat]

theorem card_signs (ω : Finset N.E) : (Fintype.card (Cl N ω → ℤˣ) : ℝ) = 2 ^ Fintype.card (Cl N ω) := by simp

theorem fk_num (F : (N.V → ℤˣ) → ℝ) (G : Finset N.E → ℝ) (h : ∀ ω, ∑ τ : Cl N ω → ℤˣ, F (fun v => τ (cl N ω v)) = (Fintype.card (Cl N ω → ℤˣ) : ℝ) * G ω) :
    num N K F = (∏ e, Real.exp (K e)) * ∑ ω, wfk N K ω * G ω := by
  rw [fk_expansion]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [h, card_signs]; unfold wfk; ring

theorem fk_Z : Z N K = (∏ e, Real.exp (K e)) * ∑ ω, wfk N K ω := by
  rw [← num_one, fk_num N K (fun _ => 1) (fun _ => 1) (fun ω => by simp)]
  simp

/-- a mean value of the magnet is a mean value over the clusters -/
theorem mean_fk (F : (N.V → ℤˣ) → ℝ) (G : Finset N.E → ℝ) (h : ∀ ω, ∑ τ : Cl N ω → ℤˣ, F (fun v => τ (cl N ω v)) = (Fintype.card (Cl N ω → ℤˣ) : ℝ) * G ω) :
    mean N K F = fk N K G := by
  have hp : 0 < ∏ e, Real.exp (K e) := Finset.prod_pos fun _ _ => Real.exp_pos _
  unfold mean fk
  rw [fk_num N K F G h, fk_Z, mul_div_mul_left _ _ hp.ne']

/-- the sum of the squares of the masses of the clusters -/
noncomputable def squares (f : N.V → ℝ) (ω : Finset N.E) : ℝ := ∑ c, mass N f ω c ^ 2
/-- the sum of the fourth powers of the masses of the clusters -/
noncomputable def fourths (f : N.V → ℝ) (ω : Finset N.E) : ℝ := ∑ c, mass N f ω c ^ 4

theorem second_moment (f : N.V → ℝ) : mean N K (fun σ => smag N f σ ^ 2) = fk N K (squares N f) :=
  mean_fk N K _ _ fun ω => by simp only [smag_clusters]; exact (sign_moments _ Finset.univ).1

theorem fourth_moment (f : N.V → ℝ) : mean N K (fun σ => smag N f σ ^ 4) = fk N K (fun ω => 3 * squares N f ω ^ 2 - 2 * fourths N f ω) :=
  mean_fk N K _ _ fun ω => by simp only [smag_clusters]; exact (sign_moments _ Finset.univ).2

theorem field_clusters (f : N.V → ℝ) (h : ℝ) : mean N K (fun σ => Real.exp (h * smag N f σ)) = fk N K (fun ω => ∏ c, Real.cosh (h * mass N f ω c)) :=
  mean_fk N K _ _ fun ω => by simp only [smag_clusters]; exact sign_exp _ h

/-! ### 3. Inequalities for the sizes of the clusters -/

theorem wfk_nonneg (hK : ∀ e, 0 ≤ K e) (ω : Finset N.E) : 0 ≤ wfk N K ω := by
  have h1 : ∀ e, 0 ≤ popen N K e := fun e => by
    unfold popen; have : Real.exp (-2 * K e) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hK e]); linarith
  have h2 : ∀ e, 0 ≤ 1 - popen N K e := fun e => by unfold popen; rw [sub_sub_cancel]; exact (Real.exp_pos _).le
  exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun e _ => h1 e) (Finset.prod_nonneg fun e _ => h2 e)) (by positivity)

theorem wfk_sum_pos : 0 < ∑ ω, wfk N K ω := by
  have h := Z_pos N K
  rw [fk_Z] at h
  exact pos_of_mul_pos_right h (Finset.prod_pos fun _ _ => Real.exp_pos _).le

theorem fk_mono (hK : ∀ e, 0 ≤ K e) (G H : Finset N.E → ℝ) (h : ∀ ω, G ω ≤ H ω) : fk N K G ≤ fk N K H := by
  unfold fk
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (wfk_nonneg N K hK ω)) (wfk_sum_pos N K).le

theorem fk_lin (G H : Finset N.E → ℝ) (a b : ℝ) : fk N K (fun ω => a * G ω + b * H ω) = a * fk N K G + b * fk N K H := by
  unfold fk
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun ω _ => by ring

/-- the fourth moment is at most three times the square of the second one (the inequality of Lebowitz, summed) -/
theorem fourth_le (hK : ∀ e, 0 ≤ K e) (f : N.V → ℝ) (hf : ∀ v, 0 ≤ f v) :
    mean N K (fun σ => smag N f σ ^ 4) ≤ 3 * mean N K (fun σ => smag N f σ ^ 2) ^ 2 := by
  have lin : ∀ {ι : Type} [Fintype ι] (g : ι → (N.V → ℤˣ) → ℝ), mean N K (fun σ => ∑ i, g i σ) = ∑ i, mean N K (g i) := by
    intro ι _ g
    unfold mean num
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun σ _ => by rw [Finset.sum_mul]
  have smul : ∀ (a : ℝ) (g : (N.V → ℤˣ) → ℝ), mean N K (fun σ => a * g σ) = a * mean N K g := by
    intro a g
    unfold mean num
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun σ _ => by ring
  have m2 : mean N K (fun σ => smag N f σ ^ 2) = ∑ x, ∑ y, f x * f y * corr2 N K x y := by
    have e : (fun σ => smag N f σ ^ 2) = fun σ => ∑ x, ∑ y, f x * f y * (sp (σ x) * sp (σ y)) := by
      funext σ
      unfold smag
      rw [pow_two, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [e, lin]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lin]
    exact Finset.sum_congr rfl fun y _ => smul _ _
  have m4 : mean N K (fun σ => smag N f σ ^ 4) = ∑ x, ∑ y, ∑ z, ∑ t, f x * f y * (f z * f t) * corr4 N K x y z t := by
    have e : (fun σ => smag N f σ ^ 4) = fun σ => ∑ x, ∑ y, ∑ z, ∑ t, f x * f y * (f z * f t) * (sp (σ x) * sp (σ y) * (sp (σ z) * sp (σ t))) := by
      funext σ
      have q : smag N f σ ^ 2 = ∑ x, ∑ y, f x * f y * (sp (σ x) * sp (σ y)) := by
        unfold smag
        rw [pow_two, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      rw [show smag N f σ ^ 4 = smag N f σ ^ 2 * smag N f σ ^ 2 by ring]
      conv_lhs => rw [q]
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => by ring
    rw [e, lin]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lin]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [lin]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [lin]
    exact Finset.sum_congr rfl fun t _ => smul _ _
  set A := mean N K (fun σ => smag N f σ ^ 2) with hA
  have p1 : ∑ x, ∑ y, ∑ z, ∑ t, f x * f y * (f z * f t) * (corr2 N K x y * corr2 N K z t) = A ^ 2 := by
    rw [m2, pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  have p2 : ∑ x, ∑ y, ∑ z, ∑ t, f x * f y * (f z * f t) * (corr2 N K x z * corr2 N K y t) = A ^ 2 := by
    rw [← p1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => by ring
  have p3 : ∑ x, ∑ y, ∑ z, ∑ t, f x * f y * (f z * f t) * (corr2 N K x t * corr2 N K y z) = A ^ 2 := by
    rw [← p2]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => by ring
  rw [m4]
  calc _ ≤ ∑ x, ∑ y, ∑ z, ∑ t, (f x * f y * (f z * f t) * (corr2 N K x y * corr2 N K z t) + f x * f y * (f z * f t) * (corr2 N K x z * corr2 N K y t)
        + f x * f y * (f z * f t) * (corr2 N K x t * corr2 N K y z)) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun t _ => ?_
        have := mul_le_mul_of_nonneg_left (lebowitz N K hK x y z t) (mul_nonneg (mul_nonneg (hf x) (hf y)) (mul_nonneg (hf z) (hf t)))
        linarith
    _ = 3 * A ^ 2 := by
        simp only [Finset.sum_add_distrib]
        rw [p1, p2, p3]; ring

/-- **The fluctuation of the clusters.** On every finite network with couplings `K ≥ 0`, for all masses `f ≥ 0` of the atoms: the variance of the sum of the squares of the
cluster masses is at most two thirds of the mean of the sum of their fourth powers. -/
theorem cluster_variance (hK : ∀ e, 0 ≤ K e) (f : N.V → ℝ) (hf : ∀ v, 0 ≤ f v) :
    fk N K (fun ω => squares N f ω ^ 2) - fk N K (squares N f) ^ 2 ≤ 2 / 3 * fk N K (fourths N f) := by
  have h := fourth_le N K hK f hf
  rw [second_moment, fourth_moment] at h
  have l := fk_lin N K (fun ω => squares N f ω ^ 2) (fourths N f) 3 (-2)
  have e : (fun ω => 3 * squares N f ω ^ 2 - 2 * fourths N f ω) = fun ω => 3 * squares N f ω ^ 2 + -2 * fourths N f ω := by funext ω; ring
  rw [e, l] at h
  linarith

/-- **The same for the numbers of atoms**, with the term that the circle theorem of Lee and Yang adds: `Var (Σ n²) ≤ (2/3) (E Σ n⁴ - E Σ n²)`. -/
theorem cluster_variance_count (hK : ∀ e, 0 ≤ K e) (h2 : 2 ≤ Fintype.card N.V) :
    fk N K (fun ω => squares N (fun _ => 1) ω ^ 2) - fk N K (squares N fun _ => 1) ^ 2 ≤ 2 / 3 * (fk N K (fourths N fun _ => 1) - fk N K (squares N fun _ => 1)) := by
  obtain ⟨-, -, -, -, -, h⟩ := plane_fence N K hK h2
  have a : mean N K (fun σ => total N σ ^ 2) = fk N K (squares N fun _ => 1) := by rw [← second_moment]; simp only [total_smag]
  have b : mean N K (fun σ => total N σ ^ 4) = fk N K (fun ω => 3 * squares N (fun _ => 1) ω ^ 2 - 2 * fourths N (fun _ => 1) ω) := by rw [← fourth_moment]; simp only [total_smag]
  have l := fk_lin N K (fun ω => squares N (fun _ => 1) ω ^ 2) (fourths N fun _ => 1) 3 (-2)
  have e : (fun ω => 3 * squares N (fun _ => 1) ω ^ 2 - 2 * fourths N (fun _ => 1) ω) = fun ω => 3 * squares N (fun _ => 1) ω ^ 2 + -2 * fourths N (fun _ => 1) ω := by funext ω; ring
  rw [e, l] at b
  simp only [a, b] at h
  linarith

/-- **The bell curve is an upper limit for the clusters**: `E ∏ cosh (h m) ≤ exp (h² E Σ m² / 2)`. -/
theorem cluster_gauss (hK : ∀ e, 0 ≤ K e) (f : N.V → ℝ) (hf : ∀ v, 0 ≤ f v) (h : ℝ) :
    fk N K (fun ω => ∏ c, Real.cosh (h * mass N f ω c)) ≤ Real.exp (h ^ 2 / 2 * fk N K (squares N f)) := by
  have g := gauss_upper N K f hK hf h
  have hZ := Z_pos N K
  have m0 : ∀ h, mom N K f 0 h = num N K (fun σ => Real.exp (h * smag N f σ)) := fun h => by unfold mom; simp
  have mz : mom N K f 0 0 = Z N K := by rw [m0, ← num_one]; simp
  have m2 : mom N K f 2 0 / Z N K = fk N K (squares N f) := by rw [← second_moment]; unfold mom mean; simp
  rw [mz, m2, m0] at g
  rw [← field_clusters]
  unfold mean
  rw [div_le_iff₀ hZ]
  linarith

/-- **The tail.** The probability that the sum of the squares of the cluster masses is at least `u²` times its mean value is at most `2 exp (-u²/2)`. -/
theorem cluster_tail (hK : ∀ e, 0 ≤ K e) (f : N.V → ℝ) (hf : ∀ v, 0 ≤ f v) (hA : 0 < fk N K (squares N f)) (u : ℝ) (hu : 0 ≤ u) :
    fk N K (fun ω => open Classical in if u ^ 2 * fk N K (squares N f) ≤ squares N f ω then 1 else 0) ≤ 2 * Real.exp (-(u ^ 2 / 2)) := by
  classical
  set A := fk N K (squares N f) with hAd
  have sA : 0 < √A := Real.sqrt_pos.mpr hA
  have sq : √A ^ 2 = A := Real.sq_sqrt hA.le
  set h := u / √A with hh
  have h0 : 0 ≤ h := div_nonneg hu sA.le
  have hs : h ^ 2 / 2 * A = u ^ 2 / 2 := by rw [hh, div_pow, sq]; field_simp
  have g := cluster_gauss N K hK f hf h
  rw [← hAd, hs] at g
  have step : ∀ ω, Real.exp (u ^ 2) / 2 * (if u ^ 2 * A ≤ squares N f ω then (1 : ℝ) else 0) + 0 * (0 : ℝ) ≤ ∏ c, Real.cosh (h * mass N f ω c) := by
    intro ω
    have c1 := cosh_length (mass N f ω) h
    split_ifs with hx
    · have r : u * √A ≤ √(squares N f ω) := by
        rw [show u * √A = √(u ^ 2 * A) by rw [Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu]]
        exact Real.sqrt_le_sqrt hx
      have r2 : u ^ 2 ≤ h * √(squares N f ω) := by
        calc u ^ 2 = h * (u * √A) := by rw [hh]; field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left r h0
      have r3 : Real.exp (u ^ 2) / 2 ≤ Real.cosh (h * √(squares N f ω)) := by
        rw [Real.cosh_eq]
        have := Real.exp_le_exp.mpr r2
        have := Real.exp_pos (-(h * √(squares N f ω)))
        linarith
      have : squares N f ω = ∑ c, mass N f ω c ^ 2 := rfl
      rw [this] at r3
      linarith
    · have : (0 : ℝ) ≤ Real.cosh (h * √(∑ c, mass N f ω c ^ 2)) := (Real.cosh_pos _).le
      linarith
  have mono := fk_mono N K hK _ _ step
  rw [fk_lin N K (fun ω => if u ^ 2 * A ≤ squares N f ω then (1 : ℝ) else 0) (fun _ => 0) (Real.exp (u ^ 2) / 2) 0] at mono
  have fin := mono.trans g
  have e1 : Real.exp (u ^ 2 / 2) = Real.exp (u ^ 2) * Real.exp (-(u ^ 2 / 2)) := by rw [← Real.exp_add]; congr 1; ring
  rw [e1] at fin
  have ep := Real.exp_pos (u ^ 2)
  have : Real.exp (u ^ 2) * fk N K (fun ω => if u ^ 2 * A ≤ squares N f ω then (1 : ℝ) else 0) ≤ Real.exp (u ^ 2) * (2 * Real.exp (-(u ^ 2 / 2))) := by linarith
  convert le_of_mul_le_mul_left this ep

end clusters
/-! ### 4. Independent bonds: ordinary percolation -/
section percolation

open Classical in
/-- one if the statement holds, otherwise zero -/
noncomputable def ind (Q : Prop) : ℝ := if Q then 1 else 0
theorem ind_pos {Q : Prop} (h : Q) : ind Q = 1 := by unfold ind; exact if_pos h
theorem ind_neg {Q : Prop} (h : ¬Q) : ind Q = 0 := by unfold ind; exact if_neg h
theorem ind_nonneg (Q : Prop) : 0 ≤ ind Q := by unfold ind; split_ifs <;> norm_num
theorem ind_le (Q : Prop) : ind Q ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases h : P <;> by_cases h' : Q <;> simp [ind, h, h']

section bk
variable {E : Type} [Fintype E] [DecidableEq E] (p : E → ℝ)

/-- the probability that `ω` is the set of the open bonds, if every bond `e` is open with the probability `p e`, independently of the others -/
noncomputable def wp (ω : Finset E) : ℝ := (∏ e ∈ ω, p e) * ∏ e ∈ Finset.univ \ ω, (1 - p e)
/-- the mean value for independent bonds -/
noncomputable def perc (G : Finset E → ℝ) : ℝ := ∑ ω, wp p ω * G ω

theorem perc_one : ∑ ω, wp p ω = 1 := by
  have := Finset.prod_add (fun e => p e) (fun e => 1 - p e) (Finset.univ : Finset E)
  rw [Finset.powerset_univ] at this
  unfold wp
  rw [← this]
  exact Finset.prod_eq_one fun e _ => by ring

theorem wp_nonneg (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (ω : Finset E) : 0 ≤ wp p ω :=
  mul_nonneg (Finset.prod_nonneg fun e _ => (hp e).1) (Finset.prod_nonneg fun e _ => sub_nonneg.mpr (hp e).2)

/-- the weight of the bonds other than `e` -/
noncomputable def wr (e : E) (t : Finset E) : ℝ := (∏ i ∈ t, p i) * ∏ i ∈ (Finset.univ.erase e) \ t, (1 - p i)

theorem wr_nonneg (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (e : E) (ω : Finset E) : 0 ≤ wr p e ω :=
  mul_nonneg (Finset.prod_nonneg fun e _ => (hp e).1) (Finset.prod_nonneg fun e _ => sub_nonneg.mpr (hp e).2)

/-- one bond taken out of the mean value -/
theorem split_at (e : E) (G : Finset E → ℝ) :
    perc p G = ∑ t ∈ (Finset.univ.erase e).powerset, wr p e t * ((1 - p e) * G t + p e * G (insert e t)) := by
  unfold perc
  have hu : (Finset.univ : Finset (Finset E)) = (insert e (Finset.univ.erase e)).powerset := by rw [Finset.insert_erase (Finset.mem_univ e), Finset.powerset_univ]
  rw [hu, Finset.sum_powerset_insert (Finset.notMem_erase e _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have het : e ∉ t := fun h => Finset.notMem_erase e _ (Finset.mem_powerset.mp ht h)
  have w1 : wp p (insert e t) = p e * wr p e t := by
    unfold wp wr
    rw [Finset.prod_insert het]
    have : Finset.univ \ insert e t = (Finset.univ.erase e) \ t := by ext i; simp [not_or]
    rw [this]; ring
  have w2 : wp p t = (1 - p e) * wr p e t := by
    unfold wp wr
    have : Finset.univ \ t = insert e ((Finset.univ.erase e) \ t) := by
      ext i; by_cases h : i = e
      · subst h; simp [het]
      · simp [h]
    rw [this, Finset.prod_insert (by simp)]; ring
  rw [w1, w2]; ring

/-- the two events with the bonds of `S` doubled: the first event uses `ω`, the second one uses `η` on `S` and `ω` elsewhere; outside of `S` they have to use different bonds -/
def Both (A B : Finset E → Prop) (S ω η : Finset E) : Prop :=
  ∃ I J, A I ∧ B J ∧ I ⊆ ω ∧ (∀ e ∈ J, (e ∈ S → e ∈ η) ∧ (e ∉ S → e ∈ ω)) ∧ ∀ e ∈ I, e ∈ J → e ∈ S

theorem both_mono {A B : Finset E → Prop} {S ω η ω' η' : Finset E} (h1 : ω ⊆ ω') (h2 : η ⊆ η') (h : Both A B S ω η) : Both A B S ω' η' := by
  obtain ⟨I, J, a, b, c, d, f⟩ := h
  exact ⟨I, J, a, b, c.trans h1, fun e he => ⟨fun hs => h2 ((d e he).1 hs), fun hs => h1 ((d e he).2 hs)⟩, f⟩

theorem both_step {A B : Finset E → Prop} {S ω η : Finset E} {e : E} (heω : e ∉ ω) (h : Both A B S ω η) : Both A B (insert e S) ω η := by
  obtain ⟨I, J, a, b, c, d, f⟩ := h
  refine ⟨I, J, a, b, c, fun i hi => ⟨fun hs => ?_, fun hs => (d i hi).2 fun h' => hs (Finset.mem_insert_of_mem h')⟩, fun i h1 h2 => Finset.mem_insert_of_mem (f i h1 h2)⟩
  by_cases hS : i ∈ S
  · exact (d i hi).1 hS
  · rcases Finset.mem_insert.mp hs with h' | h'
    · subst h'; exact absurd ((d i hi).2 hS) heω
    · exact absurd h' hS

theorem both_open {A B : Finset E → Prop} {S ω η : Finset E} {e : E} (heS : e ∉ S) (h : Both A B S (insert e ω) η) :
    Both A B (insert e S) (insert e ω) η ∨ Both A B (insert e S) ω (insert e η) := by
  obtain ⟨I, J, a, b, c, d, f⟩ := h
  by_cases hJ : e ∈ J
  · right
    have hI : e ∉ I := fun h' => heS (f e h' hJ)
    refine ⟨I, J, a, b, fun i hi => (Finset.mem_insert.mp (c hi)).resolve_left (fun h' => hI (h' ▸ hi)), fun i hi => ⟨fun hs => ?_, fun hs => ?_⟩, fun i h1 h2 => Finset.mem_insert_of_mem (f i h1 h2)⟩
    · rcases Finset.mem_insert.mp hs with h' | h'
      · rw [h']; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem ((d i hi).1 h')
    · have h' : i ∉ S := fun h' => hs (Finset.mem_insert_of_mem h')
      exact (Finset.mem_insert.mp ((d i hi).2 h')).resolve_left fun h'' => hs (h'' ▸ Finset.mem_insert_self _ _)
  · left
    refine ⟨I, J, a, b, c, fun i hi => ⟨fun hs => ?_, fun hs => (d i hi).2 fun h' => hs (Finset.mem_insert_of_mem h')⟩, fun i h1 h2 => Finset.mem_insert_of_mem (f i h1 h2)⟩
    rcases Finset.mem_insert.mp hs with h' | h'
    · exact absurd (h' ▸ hi) hJ
    · exact (d i hi).1 h'

theorem both_other {A B : Finset E → Prop} {S ω η : Finset E} {e : E} (heS : e ∉ S) (h : Both A B S ω (insert e η)) : Both A B S ω η := by
  obtain ⟨I, J, a, b, c, d, f⟩ := h
  exact ⟨I, J, a, b, c, fun i hi => ⟨fun hs => (Finset.mem_insert.mp ((d i hi).1 hs)).resolve_left fun h' => heS (h' ▸ hs), (d i hi).2⟩, f⟩

theorem four_a (p a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) :
    (1 - p) * ((1 - p) * a0 + p * a1) + p * ((1 - p) * a2 + p * a3) ≤ (1 - p) * ((1 - p) * b0 + p * b1) + p * ((1 - p) * b2 + p * b3) := by
  have q : 0 ≤ 1 - p := by linarith
  gcongr
theorem four_b (p a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (h0 : a0 ≤ b0) (h1 : a1 ≤ b2) (h2 : a2 ≤ b1) (h3 : a3 ≤ b3) :
    (1 - p) * ((1 - p) * a0 + p * a1) + p * ((1 - p) * a2 + p * a3) ≤ (1 - p) * ((1 - p) * b0 + p * b1) + p * ((1 - p) * b2 + p * b3) := by
  have h := four_a p a0 a2 a1 a3 b0 b1 b2 b3 p0 p1 h0 h2 h1 h3
  linarith

/-- **The inequality of van den Berg and Kesten** for two events of the form "there is an open set of bonds of the family `A`": using different bonds for both is at most as likely as the
product of the probabilities. The proof doubles the bonds one after the other. -/
theorem van_den_berg_kesten (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (A B : Finset E → Prop) :
    perc p (fun ω => ind (∃ I J, A I ∧ B J ∧ I ⊆ ω ∧ J ⊆ ω ∧ Disjoint I J)) ≤ perc p (fun ω => ind (∃ I, A I ∧ I ⊆ ω)) * perc p (fun ω => ind (∃ J, B J ∧ J ⊆ ω)) := by
  let Φ : Finset E → ℝ := fun S => perc p fun ω => perc p fun η => ind (Both A B S ω η)
  have step : ∀ S e, e ∉ S → Φ S ≤ Φ (insert e S) := by
    intro S e he
    simp only [Φ]
    rw [split_at p e, split_at p e]
    refine Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (wr_nonneg p hp e t)
    have het : e ∉ t := fun h => Finset.notMem_erase e _ (Finset.mem_powerset.mp ht h)
    simp only [split_at p e]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u hu => ?_
    have heu : e ∉ u := fun h => Finset.notMem_erase e _ (Finset.mem_powerset.mp hu h)
    have a0 : Both A B S t u → Both A B (insert e S) t u := both_step het
    have c0 : Both A B S t (insert e u) → Both A B S t u := both_other he
    have c1 : Both A B S (insert e t) (insert e u) → Both A B S (insert e t) u := both_other he
    have b1 : Both A B S (insert e t) u → _ := both_open he
    have m1 : Both A B (insert e S) t u → Both A B (insert e S) (insert e t) u := both_mono (Finset.subset_insert _ _) (Finset.Subset.refl _)
    have m2 : Both A B (insert e S) t u → Both A B (insert e S) t (insert e u) := both_mono (Finset.Subset.refl _) (Finset.subset_insert _ _)
    have m3 : Both A B (insert e S) (insert e t) u → Both A B (insert e S) (insert e t) (insert e u) := both_mono (Finset.Subset.refl _) (Finset.subset_insert _ _)
    have m4 : Both A B (insert e S) t (insert e u) → Both A B (insert e S) (insert e t) (insert e u) := both_mono (Finset.subset_insert _ _) (Finset.Subset.refl _)
    obtain ⟨p0, p1⟩ := hp e
    have r := wr_nonneg p hp e u
    have key : (1 - p e) * ((1 - p e) * ind (Both A B S t u) + p e * ind (Both A B S t (insert e u)))
        + p e * ((1 - p e) * ind (Both A B S (insert e t) u) + p e * ind (Both A B S (insert e t) (insert e u))) ≤
        (1 - p e) * ((1 - p e) * ind (Both A B (insert e S) t u) + p e * ind (Both A B (insert e S) t (insert e u)))
        + p e * ((1 - p e) * ind (Both A B (insert e S) (insert e t) u) + p e * ind (Both A B (insert e S) (insert e t) (insert e u))) := by
      have q1 : 0 ≤ p e * (1 - p e) := mul_nonneg p0 (by linarith)
      have q2 : 0 ≤ p e * p e := mul_nonneg p0 p0
      have q3 : 0 ≤ (1 - p e) * (1 - p e) := mul_self_nonneg _
      have n := fun Q => ind_nonneg Q
      have l := fun Q => ind_le Q
      by_cases x0 : Both A B S t u
      · rw [ind_pos (a0 x0), ind_pos (m1 (a0 x0)), ind_pos (m2 (a0 x0)), ind_pos (m3 (m1 (a0 x0)))]
        exact four_a _ _ _ _ _ _ _ _ _ p0 p1 (l _) (l _) (l _) (l _)
      · rw [ind_neg x0, ind_neg fun h => x0 (c0 h)]
        by_cases x1 : Both A B S (insert e t) u
        · rcases b1 x1 with h | h
          · rw [ind_pos h, ind_pos (m3 h)]; exact four_a _ _ _ _ _ _ _ _ _ p0 p1 (n _) (n _) (l _) (l _)
          · rw [ind_pos h, ind_pos (m4 h)]; exact four_b _ _ _ _ _ _ _ _ _ p0 p1 (n _) (n _) (l _) (l _)
        · rw [ind_neg x1, ind_neg fun h => x1 (c1 h)]; exact four_a _ _ _ _ _ _ _ _ _ p0 p1 (n _) (n _) (n _) (n _)
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left key r).trans (le_of_eq ?_)) <;> ring
  have all : ∀ S, Φ ∅ ≤ Φ S := fun S => by
    induction S using Finset.induction_on with
    | empty => exact le_refl _
    | insert e S he ih => exact ih.trans (step S e he)
  have h := all Finset.univ
  have e0 : Φ ∅ = perc p (fun ω => ind (∃ I J, A I ∧ B J ∧ I ⊆ ω ∧ J ⊆ ω ∧ Disjoint I J)) := by
    simp only [Φ]
    unfold perc
    refine Finset.sum_congr rfl fun ω _ => ?_
    have : ∀ η, Both A B ∅ ω η ↔ ∃ I J, A I ∧ B J ∧ I ⊆ ω ∧ J ⊆ ω ∧ Disjoint I J := fun η => by
      constructor
      · rintro ⟨I, J, a, b, c, d, f⟩
        exact ⟨I, J, a, b, c, fun i hi => (d i hi).2 (Finset.notMem_empty _), Finset.disjoint_left.mpr fun i h1 h2 => Finset.notMem_empty _ (f i h1 h2)⟩
      · rintro ⟨I, J, a, b, c, d, f⟩
        exact ⟨I, J, a, b, c, fun i hi => ⟨fun h => absurd h (Finset.notMem_empty _), fun _ => d hi⟩, fun i h1 h2 => absurd h2 (Finset.disjoint_left.mp f h1)⟩
    simp only [this]
    rw [← Finset.sum_mul, perc_one, one_mul]
  have e1 : Φ Finset.univ = perc p (fun ω => ind (∃ I, A I ∧ I ⊆ ω)) * perc p (fun ω => ind (∃ J, B J ∧ J ⊆ ω)) := by
    simp only [Φ]
    unfold perc
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    have : Both A B Finset.univ ω η ↔ (∃ I, A I ∧ I ⊆ ω) ∧ ∃ J, B J ∧ J ⊆ η := by
      constructor
      · rintro ⟨I, J, a, b, c, d, f⟩
        exact ⟨⟨I, a, c⟩, J, b, fun i hi => (d i hi).1 (Finset.mem_univ _)⟩
      · rintro ⟨⟨I, a, c⟩, J, b, d⟩
        exact ⟨I, J, a, b, c, fun i hi => ⟨fun _ => d hi, fun h => absurd (Finset.mem_univ _) h⟩, fun i _ _ => Finset.mem_univ _⟩
    simp only [this, ind_and]
    ring
  rw [e0, e1] at h
  exact h

end bk

section parity
variable (N : Net)

/-- the boundary of a set of bonds: for every atom the number of its bonds in the set, modulo two -/
def bd (J : Finset N.E) (v : N.V) : ZMod 2 := ∑ e ∈ J, ((if N.a e = v then 1 else 0) + (if N.b e = v then 1 else 0))
def pt (x v : N.V) : ZMod 2 := if x = v then 1 else 0

theorem two_zero (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

theorem bd_symm (I J : Finset N.E) (v : N.V) : bd N (symmDiff I J) v = bd N I v + bd N J v := by
  unfold bd
  have h := Finset.sum_union (s₁ := I \ J) (s₂ := J \ I) (f := fun e => ((if N.a e = v then (1 : ZMod 2) else 0) + (if N.b e = v then 1 else 0))) (by
    rw [Finset.disjoint_left]; intro i h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1)
  have h1 := Finset.sum_sdiff (s₁ := I ∩ J) (s₂ := I) (f := fun e => ((if N.a e = v then (1 : ZMod 2) else 0) + (if N.b e = v then 1 else 0))) Finset.inter_subset_left
  have h2 := Finset.sum_sdiff (s₁ := I ∩ J) (s₂ := J) (f := fun e => ((if N.a e = v then (1 : ZMod 2) else 0) + (if N.b e = v then 1 else 0))) Finset.inter_subset_right
  rw [Finset.sdiff_inter_self_left] at h1
  have e2 : J \ (I ∩ J) = J \ I := by ext i; simp
  rw [e2] at h2
  have e3 : symmDiff I J = I \ J ∪ J \ I := rfl
  rw [e3, h, ← h1, ← h2]
  set c := ∑ e ∈ I ∩ J, ((if N.a e = v then (1 : ZMod 2) else 0) + (if N.b e = v then 1 else 0))
  have := two_zero c
  linear_combination (-1 : ZMod 2) * this

/-- a chain of open bonds from `x` to `y` contains a set of open bonds with the boundary `{x, y}` -/
theorem chain {ω : Finset N.E} {x y : N.V} (h : Relation.EqvGen (fun x y => ∃ e ∈ ω, N.a e = x ∧ N.b e = y) x y) : ∃ J ⊆ ω, ∀ v, bd N J v = pt N x v + pt N y v := by
  induction h with
  | rel x y r =>
    obtain ⟨e, he, rfl, rfl⟩ := r
    exact ⟨{e}, Finset.singleton_subset_iff.mpr he, fun v => by simp [bd, pt]⟩
  | refl x => exact ⟨∅, Finset.empty_subset _, fun v => by simp [bd, two_zero]⟩
  | symm x y _ ih => obtain ⟨J, a, b⟩ := ih; exact ⟨J, a, fun v => by rw [b, add_comm]⟩
  | trans x y z _ _ i1 i2 =>
    obtain ⟨J, a, b⟩ := i1
    obtain ⟨J', a', b'⟩ := i2
    refine ⟨symmDiff J J', fun i hi => ?_, fun v => ?_⟩
    · rcases Finset.mem_symmDiff.mp hi with h | h
      · exact a h.1
      · exact a' h.1
    · rw [bd_symm, b, b']
      linear_combination two_zero (pt N y v)

/-- the sum of the boundary over a cluster is zero -/
theorem handshake {ω J : Finset N.E} (hJ : J ⊆ ω) (c : Cl N ω) : ∑ v, (if cl N ω v = c then bd N J v else 0) = 0 := by
  have : ∀ v, (if cl N ω v = c then bd N J v else 0) = ∑ e ∈ J, if cl N ω v = c then ((if N.a e = v then 1 else 0) + (if N.b e = v then 1 else 0)) else 0 := fun v => by
    unfold bd; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_comm]
  refine Finset.sum_eq_zero fun e he => ?_
  have h : cl N ω (N.a e) = cl N ω (N.b e) := Quotient.sound (Relation.EqvGen.rel _ _ ⟨e, hJ he, rfl, rfl⟩)
  have e1 : ∀ v, (if cl N ω v = c then ((if N.a e = v then (1 : ZMod 2) else 0) + (if N.b e = v then 1 else 0)) else 0) =
      (if N.a e = v then (if cl N ω v = c then 1 else 0) else 0) + (if N.b e = v then (if cl N ω v = c then 1 else 0) else 0) := fun v => by
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun v _ => e1 v, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [h]
  exact two_zero _

theorem pt_sum {ω : Finset N.E} (x : N.V) (c : Cl N ω) : ∑ v, (if cl N ω v = c then pt N x v else 0) = if cl N ω x = c then 1 else 0 := by
  unfold pt
  rw [Finset.sum_eq_single x]
  · simp
  · intro v _ hv; rw [if_neg (Ne.symm hv)]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The bonds can be shared.** If the atoms `x, y, z, t` are joined in pairs by open bonds, or all four, then for one of the three ways to form two pairs there are two sets of open bonds without a
common bond that join the two pairs. Here in the form: a set of bonds with the boundary `x + y + z + t` splits into two parts. -/
theorem share {J : Finset N.E} {x y z t : N.V} (h : ∀ v, bd N J v = pt N x v + pt N y v + (pt N z v + pt N t v)) :
    (∃ I I', (∀ v, bd N I v = pt N x v + pt N y v) ∧ (∀ v, bd N I' v = pt N z v + pt N t v) ∧ I ⊆ J ∧ I' ⊆ J ∧ Disjoint I I') ∨
    (∃ I I', (∀ v, bd N I v = pt N x v + pt N z v) ∧ (∀ v, bd N I' v = pt N y v + pt N t v) ∧ I ⊆ J ∧ I' ⊆ J ∧ Disjoint I I') ∨
    (∃ I I', (∀ v, bd N I v = pt N x v + pt N t v) ∧ (∀ v, bd N I' v = pt N y v + pt N z v) ∧ I ⊆ J ∧ I' ⊆ J ∧ Disjoint I I') := by
  have hs := handshake N (Finset.Subset.refl J) (cl N J x)
  have e : ∀ v, (if cl N J v = cl N J x then bd N J v else 0) = (if cl N J v = cl N J x then pt N x v else 0) + (if cl N J v = cl N J x then pt N y v else 0)
      + ((if cl N J v = cl N J x then pt N z v else 0) + (if cl N J v = cl N J x then pt N t v else 0)) := fun v => by rw [h]; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun v _ => e v] at hs
  simp only [Finset.sum_add_distrib, pt_sum, if_true] at hs
  have rest : ∀ {I : Finset N.E} {f g : N.V → ZMod 2}, I ⊆ J → (∀ v, bd N I v = f v) → (∀ v, bd N J v = f v + g v) → ∃ I', (∀ v, bd N I' v = g v) ∧ I' ⊆ J ∧ Disjoint I I' := by
    intro I f g hI hf hg
    refine ⟨J \ I, fun v => ?_, Finset.sdiff_subset, Finset.disjoint_sdiff⟩
    have s := Finset.sum_sdiff (f := fun e => ((if N.a e = v then (1 : ZMod 2) else 0) + (if N.b e = v then 1 else 0))) hI
    have s' : bd N (J \ I) v + bd N I v = bd N J v := s
    rw [hf, hg] at s'
    linear_combination s'
  by_cases c1 : cl N J y = cl N J x
  · obtain ⟨I, hI, b⟩ := chain N (Quotient.exact c1.symm)
    obtain ⟨I', b', hI', d⟩ := rest (g := fun v => pt N z v + pt N t v) hI b h
    exact Or.inl ⟨I, I', b, b', hI, hI', d⟩
  by_cases c2 : cl N J z = cl N J x
  · obtain ⟨I, hI, b⟩ := chain N (Quotient.exact c2.symm)
    obtain ⟨I', b', hI', d⟩ := rest (g := fun v => pt N y v + pt N t v) hI b fun v => by rw [h]; ring
    exact Or.inr (Or.inl ⟨I, I', b, b', hI, hI', d⟩)
  by_cases c3 : cl N J t = cl N J x
  · obtain ⟨I, hI, b⟩ := chain N (Quotient.exact c3.symm)
    obtain ⟨I', b', hI', d⟩ := rest (g := fun v => pt N y v + pt N z v) hI b fun v => by rw [h]; ring
    exact Or.inr (Or.inr ⟨I, I', b, b', hI, hI', d⟩)
  · rw [if_neg c1, if_neg c2, if_neg c3] at hs
    simp at hs

variable (p : N.E → ℝ)
/-- the probability that two atoms are joined by open bonds -/
noncomputable def conn (x y : N.V) : ℝ := perc p fun ω => ind (cl N ω x = cl N ω y)

/-- the event that the four atoms are joined in pairs, or all four -/
noncomputable def even4 (x y z t : N.V) (ω : Finset N.E) : ℝ :=
  ind ((cl N ω x = cl N ω y ∧ cl N ω z = cl N ω t) ∨ (cl N ω x = cl N ω z ∧ cl N ω y = cl N ω t) ∨ (cl N ω x = cl N ω t ∧ cl N ω y = cl N ω z))

theorem conn_iff {ω : Finset N.E} {x y : N.V} : (∃ I, (∀ v, bd N I v = pt N x v + pt N y v) ∧ I ⊆ ω) ↔ cl N ω x = cl N ω y := by
  constructor
  · rintro ⟨I, b, hI⟩
    have hs := handshake N hI (cl N ω x)
    have e : ∀ v, (if cl N ω v = cl N ω x then bd N I v else 0) = (if cl N ω v = cl N ω x then pt N x v else 0) + (if cl N ω v = cl N ω x then pt N y v else 0) := fun v => by rw [b]; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun v _ => e v] at hs
    simp only [Finset.sum_add_distrib, pt_sum, if_true] at hs
    by_contra h
    rw [if_neg (Ne.symm h)] at hs
    simp at hs
  · intro h
    obtain ⟨J, a, b⟩ := chain N (Quotient.exact h)
    exact ⟨J, b, a⟩

/-- **Four atoms in ordinary percolation**: the inequality of Lebowitz holds for independent bonds, too. -/
theorem percolation_four (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (x y z t : N.V) :
    perc p (even4 N x y z t) ≤ conn N p x y * conn N p z t + conn N p x z * conn N p y t + conn N p x t * conn N p y z := by
  classical
  let D : N.V → N.V → Finset N.E → Prop := fun x y I => ∀ v, bd N I v = pt N x v + pt N y v
  have bk : ∀ x y z t, perc p (fun ω => ind (∃ I J, D x y I ∧ D z t J ∧ I ⊆ ω ∧ J ⊆ ω ∧ Disjoint I J)) ≤ conn N p x y * conn N p z t := by
    intro x y z t
    have h := van_den_berg_kesten p hp (D x y) (D z t)
    have e : ∀ x y, perc p (fun ω => ind (∃ I, D x y I ∧ I ⊆ ω)) = conn N p x y := fun x y => by
      unfold conn; congr 1; funext ω; simp only [D, conn_iff]
    rw [e, e] at h
    exact h
  have add : ∀ F G H : Finset N.E → ℝ, perc p F + perc p G + perc p H = perc p fun ω => F ω + G ω + H ω := fun F G H => by
    unfold perc; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun ω _ => by ring
  refine le_trans ?_ (add_le_add (add_le_add (bk x y z t) (bk x z y t)) (bk x t y z))
  rw [add]
  unfold perc
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (wp_nonneg p hp ω)
  unfold even4
  by_cases h0 : (cl N ω x = cl N ω y ∧ cl N ω z = cl N ω t) ∨ (cl N ω x = cl N ω z ∧ cl N ω y = cl N ω t) ∨ (cl N ω x = cl N ω t ∧ cl N ω y = cl N ω z)
  swap
  · rw [ind_neg h0]; exact add_nonneg (add_nonneg (ind_nonneg _) (ind_nonneg _)) (ind_nonneg _)
  rw [ind_pos h0]
  have glue : ∀ {x y z t : N.V}, cl N ω x = cl N ω y → cl N ω z = cl N ω t → ∃ J ⊆ ω, ∀ v, bd N J v = pt N x v + pt N y v + (pt N z v + pt N t v) := by
    intro x y z t a b
    obtain ⟨J, j1, j2⟩ := chain N (Quotient.exact a)
    obtain ⟨J', j1', j2'⟩ := chain N (Quotient.exact b)
    refine ⟨symmDiff J J', fun i hi => ?_, fun v => by rw [bd_symm, j2, j2']⟩
    rcases Finset.mem_symmDiff.mp hi with h | h
    · exact j1 h.1
    · exact j1' h.1
  have J : ∃ J ⊆ ω, ∀ v, bd N J v = pt N x v + pt N y v + (pt N z v + pt N t v) := by
    rcases h0 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact glue a b
    · obtain ⟨J, j1, j2⟩ := glue a b; exact ⟨J, j1, fun v => by rw [j2]; ring⟩
    · obtain ⟨J, j1, j2⟩ := glue a b; exact ⟨J, j1, fun v => by rw [j2]; ring⟩
  obtain ⟨J, j1, j2⟩ := J
  show (1 : ℝ) ≤ ind _ + ind _ + ind _
  rcases share N j2 with ⟨I, I', a, b, c, d, e⟩ | ⟨I, I', a, b, c, d, e⟩ | ⟨I, I', a, b, c, d, e⟩
  · rw [ind_pos (⟨I, I', a, b, c.trans j1, d.trans j1, e⟩ : ∃ I J, D x y I ∧ D z t J ∧ I ⊆ ω ∧ J ⊆ ω ∧ Disjoint I J)]
    linarith [ind_nonneg (∃ I J, D x z I ∧ D y t J ∧ I ⊆ ω ∧ J ⊆ ω ∧ Disjoint I J), ind_nonneg (∃ I J, D x t I ∧ D y z J ∧ I ⊆ ω ∧ J ⊆ ω ∧ Disjoint I J)]
  · rw [ind_pos (⟨I, I', a, b, c.trans j1, d.trans j1, e⟩ : ∃ I J, D x z I ∧ D y t J ∧ I ⊆ ω ∧ J ⊆ ω ∧ Disjoint I J)]
    linarith [ind_nonneg (∃ I J, D x y I ∧ D z t J ∧ I ⊆ ω ∧ J ⊆ ω ∧ Disjoint I J), ind_nonneg (∃ I J, D x t I ∧ D y z J ∧ I ⊆ ω ∧ J ⊆ ω ∧ Disjoint I J)]
  · rw [ind_pos (⟨I, I', a, b, c.trans j1, d.trans j1, e⟩ : ∃ I J, D x t I ∧ D y z J ∧ I ⊆ ω ∧ J ⊆ ω ∧ Disjoint I J)]
    linarith [ind_nonneg (∃ I J, D x y I ∧ D z t J ∧ I ⊆ ω ∧ J ⊆ ω ∧ Disjoint I J), ind_nonneg (∃ I J, D x z I ∧ D y t J ∧ I ⊆ ω ∧ J ⊆ ω ∧ Disjoint I J)]

/-- the mean of a product of four independent signs is one if they are equal in pairs, otherwise zero -/
theorem sign_four {ι : Type} [Fintype ι] [DecidableEq ι] (a b c d : ι) :
    ∑ τ : ι → ℤˣ, sp (τ a) * sp (τ b) * (sp (τ c) * sp (τ d)) ≤ (Fintype.card (ι → ℤˣ) : ℝ) * ind ((a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
  have two : ∀ i j : ι, i ≠ j → ∑ τ : ι → ℤˣ, sp (τ i) * sp (τ j) = 0 := fun i j h => flip_sum i (fun τ => sp (τ j)) fun τ => by simp [Pi.mulSingle_eq_of_ne (Ne.symm h)]
  have one : ∀ x : ℝ, 0 ≤ (Fintype.card (ι → ℤˣ) : ℝ) * ind ((a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c)) := fun _ => mul_nonneg (Nat.cast_nonneg _) (ind_nonneg _)
  have full : ∀ F : (ι → ℤˣ) → ℝ, (∀ τ, F τ = 1) → ∑ τ, F τ = (Fintype.card (ι → ℤˣ) : ℝ) := fun F h => by rw [Finset.sum_congr rfl fun τ _ => h τ]; simp
  by_cases h1 : a = b
  · subst h1
    have e : ∀ τ : ι → ℤˣ, sp (τ a) * sp (τ a) * (sp (τ c) * sp (τ d)) = sp (τ c) * sp (τ d) := fun τ => by rw [sp_sq, one_mul]
    by_cases h2 : c = d
    · subst h2
      rw [ind_pos (Or.inl ⟨rfl, rfl⟩), mul_one, full _ fun τ => by rw [e, sp_sq]]
    · rw [Finset.sum_congr rfl fun τ _ => e τ, two c d h2]; exact one 0
  by_cases h2 : a = c
  · subst h2
    have e : ∀ τ : ι → ℤˣ, sp (τ a) * sp (τ b) * (sp (τ a) * sp (τ d)) = sp (τ b) * sp (τ d) := fun τ => by linear_combination sp (τ b) * sp (τ d) * sp_sq (τ a)
    by_cases h3 : b = d
    · subst h3
      rw [ind_pos (Or.inr (Or.inl ⟨rfl, rfl⟩)), mul_one, full _ fun τ => by rw [e, sp_sq]]
    · rw [Finset.sum_congr rfl fun τ _ => e τ, two b d h3]; exact one 0
  by_cases h3 : a = d
  · subst h3
    have e : ∀ τ : ι → ℤˣ, sp (τ a) * sp (τ b) * (sp (τ c) * sp (τ a)) = sp (τ b) * sp (τ c) := fun τ => by linear_combination sp (τ b) * sp (τ c) * sp_sq (τ a)
    by_cases h4 : b = c
    · subst h4
      rw [ind_pos (Or.inr (Or.inr ⟨rfl, rfl⟩)), mul_one, full _ fun τ => by rw [e, sp_sq]]
    · rw [Finset.sum_congr rfl fun τ _ => e τ, two b c h4]; exact one 0
  · have := flip_sum a (fun τ : ι → ℤˣ => sp (τ b) * (sp (τ c) * sp (τ d))) fun τ => by
      simp [Pi.mulSingle_eq_of_ne (Ne.symm h1), Pi.mulSingle_eq_of_ne (Ne.symm h2), Pi.mulSingle_eq_of_ne (Ne.symm h3)]
    have e : ∀ τ : ι → ℤˣ, sp (τ a) * sp (τ b) * (sp (τ c) * sp (τ d)) = sp (τ a) * (sp (τ b) * (sp (τ c) * sp (τ d))) := fun τ => by ring
    rw [Finset.sum_congr rfl fun τ _ => e τ, this]; exact one 0

theorem three_pairs {V : Type} [Fintype V] (f : V → ℝ) (C : V → V → ℝ) :
    ∑ x, ∑ y, ∑ z, ∑ t, f x * f y * (f z * f t) * (C x y * C z t + C x z * C y t + C x t * C y z) = 3 * (∑ x, ∑ y, f x * f y * C x y) ^ 2 := by
  have p1 : ∑ x, ∑ y, ∑ z, ∑ t, f x * f y * (f z * f t) * (C x y * C z t) = (∑ x, ∑ y, f x * f y * C x y) ^ 2 := by
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  have p2 : ∑ x, ∑ y, ∑ z, ∑ t, f x * f y * (f z * f t) * (C x z * C y t) = (∑ x, ∑ y, f x * f y * C x y) ^ 2 := by
    rw [← p1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => by ring
  have p3 : ∑ x, ∑ y, ∑ z, ∑ t, f x * f y * (f z * f t) * (C x t * C y z) = (∑ x, ∑ y, f x * f y * C x y) ^ 2 := by
    rw [← p2]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => by ring
  simp only [mul_add, Finset.sum_add_distrib]
  rw [p1, p2, p3]; ring

/-- for a fixed set of open bonds: the squares and the fourth powers of the masses as sums over two and four atoms -/
theorem squares_pairs (f : N.V → ℝ) (ω : Finset N.E) : squares N f ω = ∑ x, ∑ y, f x * f y * ind (cl N ω x = cl N ω y) := by
  unfold squares mass
  have : ∀ c : Cl N ω, (∑ v, if cl N ω v = c then f v else 0) ^ 2 = ∑ x, ∑ y, (if cl N ω x = c then f x else 0) * (if cl N ω y = c then f y else 0) := fun c => by rw [pow_two, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl fun c _ => this c, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (cl N ω x)]
  · rw [if_pos rfl]
    by_cases h : cl N ω x = cl N ω y
    · rw [ind_pos h, if_pos h.symm]; ring
    · rw [ind_neg h, if_neg (Ne.symm h)]; ring
  · intro c _ hc; rw [if_neg (Ne.symm hc), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem fourths_four (f : N.V → ℝ) (hf : ∀ v, 0 ≤ f v) (ω : Finset N.E) :
    3 * squares N f ω ^ 2 - 2 * fourths N f ω ≤ ∑ x, ∑ y, ∑ z, ∑ t, f x * f y * (f z * f t) * even4 N x y z t ω := by
  have c0 : (0 : ℝ) < (Fintype.card (Cl N ω → ℤˣ) : ℝ) := by exact_mod_cast Fintype.card_pos
  have h := (sign_moments (mass N f ω) Finset.univ).2
  have q : ∀ τ : Cl N ω → ℤˣ, (∑ c, mass N f ω c * sp (τ c)) ^ 4 = ∑ x, ∑ y, ∑ z, ∑ t, f x * f y * (f z * f t) * (sp (τ (cl N ω x)) * sp (τ (cl N ω y)) * (sp (τ (cl N ω z)) * sp (τ (cl N ω t)))) := by
    intro τ
    rw [← smag_clusters]
    have q2 : smag N f (fun v => τ (cl N ω v)) ^ 2 = ∑ x, ∑ y, f x * f y * (sp (τ (cl N ω x)) * sp (τ (cl N ω y))) := by
      unfold smag
      rw [pow_two, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [show smag N f (fun v => τ (cl N ω v)) ^ 4 = smag N f (fun v => τ (cl N ω v)) ^ 2 * smag N f (fun v => τ (cl N ω v)) ^ 2 by ring, q2]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => by ring
  have sw : ∑ τ : Cl N ω → ℤˣ, (∑ c, mass N f ω c * sp (τ c)) ^ 4 =
      ∑ x, ∑ y, ∑ z, ∑ t, f x * f y * (f z * f t) * ∑ τ : Cl N ω → ℤˣ, sp (τ (cl N ω x)) * sp (τ (cl N ω y)) * (sp (τ (cl N ω z)) * sp (τ (cl N ω t))) := by
    rw [Finset.sum_congr rfl fun τ _ => q τ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => by rw [Finset.mul_sum]
  have up : (Fintype.card (Cl N ω → ℤˣ) : ℝ) * (3 * squares N f ω ^ 2 - 2 * fourths N f ω) ≤ (Fintype.card (Cl N ω → ℤˣ) : ℝ) * ∑ x, ∑ y, ∑ z, ∑ t, f x * f y * (f z * f t) * even4 N x y z t ω := by
    calc _ = ∑ τ : Cl N ω → ℤˣ, (∑ c, mass N f ω c * sp (τ c)) ^ 4 := h.symm
      _ ≤ ∑ x, ∑ y, ∑ z, ∑ t, f x * f y * (f z * f t) * ((Fintype.card (Cl N ω → ℤˣ) : ℝ) * even4 N x y z t ω) := by
          rw [sw]
          exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun t _ =>
            mul_le_mul_of_nonneg_left (sign_four _ _ _ _) (mul_nonneg (mul_nonneg (hf x) (hf y)) (mul_nonneg (hf z) (hf t)))
      _ = _ := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => by ring
  exact le_of_mul_le_mul_left up c0

/-- **The fluctuation of the clusters in ordinary percolation.** For independent bonds on every finite network and all masses `f ≥ 0` of the atoms the same inequality holds as for the magnet. -/
theorem percolation_variance (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (f : N.V → ℝ) (hf : ∀ v, 0 ≤ f v) :
    perc p (fun ω => squares N f ω ^ 2) - perc p (squares N f) ^ 2 ≤ 2 / 3 * perc p (fourths N f) := by
  have lin : ∀ {ι : Type} [Fintype ι] (g : ι → Finset N.E → ℝ), perc p (fun ω => ∑ i, g i ω) = ∑ i, perc p (g i) := by
    intro ι _ g
    unfold perc
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ω _ => by rw [Finset.mul_sum]
  have smul : ∀ (a : ℝ) (g : Finset N.E → ℝ), perc p (fun ω => a * g ω) = a * perc p g := by
    intro a g
    unfold perc
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by ring
  have m2 : perc p (squares N f) = ∑ x, ∑ y, f x * f y * conn N p x y := by
    rw [show squares N f = fun ω => ∑ x, ∑ y, f x * f y * ind (cl N ω x = cl N ω y) from funext (squares_pairs N f), lin]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lin]
    exact Finset.sum_congr rfl fun y _ => smul _ _
  have m4 : perc p (fun ω => ∑ x, ∑ y, ∑ z, ∑ t, f x * f y * (f z * f t) * even4 N x y z t ω) = ∑ x, ∑ y, ∑ z, ∑ t, f x * f y * (f z * f t) * perc p (even4 N x y z t) := by
    rw [lin]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lin]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [lin]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [lin]
    exact Finset.sum_congr rfl fun t _ => smul _ _
  have h1 : perc p (fun ω => 3 * squares N f ω ^ 2 - 2 * fourths N f ω) ≤ 3 * perc p (squares N f) ^ 2 := by
    calc _ ≤ perc p (fun ω => ∑ x, ∑ y, ∑ z, ∑ t, f x * f y * (f z * f t) * even4 N x y z t ω) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (fourths_four N f hf ω) (wp_nonneg p hp ω)
      _ ≤ ∑ x, ∑ y, ∑ z, ∑ t, f x * f y * (f z * f t) * (conn N p x y * conn N p z t + conn N p x z * conn N p y t + conn N p x t * conn N p y z) := by
          rw [m4]
          exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun t _ =>
            mul_le_mul_of_nonneg_left (percolation_four N p hp x y z t) (mul_nonneg (mul_nonneg (hf x) (hf y)) (mul_nonneg (hf z) (hf t)))
      _ = _ := by rw [three_pairs, m2]
  have h2 : perc p (fun ω => 3 * squares N f ω ^ 2 - 2 * fourths N f ω) = 3 * perc p (fun ω => squares N f ω ^ 2) - 2 * perc p (fourths N f) := by
    unfold perc
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  rw [h2] at h1
  linarith

end parity
end percolation

end Magnet

#print axioms Magnet.fk_expansion
#print axioms Magnet.second_moment
#print axioms Magnet.fourth_moment
#print axioms Magnet.field_clusters
#print axioms Magnet.cluster_variance
#print axioms Magnet.cluster_variance_count
#print axioms Magnet.cluster_gauss
#print axioms Magnet.cluster_tail
#print axioms Magnet.van_den_berg_kesten
#print axioms Magnet.percolation_four
#print axioms Magnet.percolation_variance
