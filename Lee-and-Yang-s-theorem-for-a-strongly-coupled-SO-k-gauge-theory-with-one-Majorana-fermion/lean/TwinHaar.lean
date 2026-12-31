import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Twin

/-
  The magnet and its twin with a smooth symmetry, part two: the group SO(k) with Haar's measure, and real couplings. For Lean 4 with Mathlib
  (checked with version 4.33.0 of both). 27 December 2026. The first part, Twin.lean, has to be compiled before.

  WHAT IS ADDED HERE
    Twin.lean proves everything for an abstract average over matrices with determinant one (`Twin.Gauge`) and for abstract numbers. This file shows that
    the integral over SO(k) with Haar's measure is such an average (`haarGauge`), and puts in exp, tanh, cosh, √3 and complex roots.

  THE THEOREMS (k is the number of colours, K are any real couplings, all sums over spins run over all ways to put 1 or -1 on the atoms)
    `ising_partition_function`     Σ_σ exp(Σ_e K_e σσ') = ∏_e cosh K_e · Zso      for every finite network and every even k ≥ 2
    `ising_is_gauge_theory`        the same with products of pairs of spins on the left and pairs of baryons on the right
    `ising_correlations`           the same as mean values
    `ising_one_point_each`         networks that need no rings, for example the honeycomb
    `cubic_ising_every_even`       the cubic lattice with four points for each atom, for every even k
    `cubic_ising_is_gauge_theory`  the same with the directions of a tetrahedron, for k = 6, 12, 18, …
    `ring_needs_six`               with these directions 6 is needed
    `odd_colours_are_free`         odd k: one free fermion
    `even_colours_are_ising`       even k and any hopping of rank one: some Ising model with complex weights

  WHAT TO READ if you want to trust the result: in this file `SO`, `haar`, `haarGauge`, `amp`, `network`, `Zso`, `Zplain`, `Zflat`, `Zcubic`, `Zring` and the
  statements, in Twin.lean `Berezin`, `step`, `build`, `Lattice`, `leg`, `hop`, `avg`, `Zgauge`, `baryon`, `dec`, `cubic`, `legs`, `legsP`. The proofs are checked by Lean.
-/

section
/- Determinant one in the usual sense gives determinant one in the sense of the exterior algebra (`Twin.DetOne`). -/
namespace Twin

/-- a ring in the sense of Lean's core library is a ring in the sense of Mathlib, with the same sum, product, 0, 1 and minus -/
@[reducible] def toRing (A : Type) [Lean.Grind.Ring A] : Ring A where
  add := fun a b => a + b
  add_assoc := Lean.Grind.Semiring.add_assoc
  zero := 0
  zero_add := fun a => by rw [Lean.Grind.Semiring.add_comm]; exact Lean.Grind.Semiring.add_zero a
  add_zero := Lean.Grind.Semiring.add_zero
  add_comm := Lean.Grind.Semiring.add_comm
  mul := fun a b => a * b
  mul_assoc := Lean.Grind.Semiring.mul_assoc
  one := 1
  one_mul := Lean.Grind.Semiring.one_mul
  mul_one := Lean.Grind.Semiring.mul_one
  left_distrib := Lean.Grind.Semiring.left_distrib
  right_distrib := Lean.Grind.Semiring.right_distrib
  zero_mul := Lean.Grind.Semiring.zero_mul
  mul_zero := Lean.Grind.Semiring.mul_zero
  neg := fun a => -a
  sub := fun a b => a - b
  sub_eq_add_neg := Lean.Grind.Ring.sub_eq_add_neg
  neg_add_cancel := Lean.Grind.Ring.neg_add_cancel
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem prodL_eq {A : Type} [i : Lean.Grind.Ring A] {α : Type} (l : List α) (f : α → A) :
    prodL l f = @List.prod A (toRing A).toMul (toRing A).toOne (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [prodL_cons, ih]; rfl
theorem sumL_eq {A : Type} [i : Lean.Grind.Ring A] {α : Type} (l : List α) (f : α → A) :
    sumL l f = @List.sum A (toRing A).toAdd (toRing A).toZero (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [sumL_cons, ih]; rfl

theorem detOne_of_det {R : Type} [CommRing R] {k : ℕ} (m : Matrix (Fin k) (Fin k) R) (hm : m.det = 1) :
    DetOne (List.finRange k) (fun a b => m a b) := by
  intro A iA c hadd hmul h1 hc η ha hs
  let _ : Ring A := toRing A
  have hadd' : ∀ r s : R, c (r + s) = c r + c s := hadd
  have hmul' : ∀ r s : R, c (r * s) = c r * c s := hmul
  have h1' : c 1 = 1 := h1
  have hc' : ∀ (r : R) (a : A), c r * a = a * c r := hc
  have ha' : ∀ i j, η i * η j = -(η j * η i) := ha
  have hs' : ∀ i, η i * η i = 0 := hs
  let φ : R →+* A := RingHom.mk' { toFun := c, map_one' := h1', map_mul' := hmul' } hadd'
  let _ : Algebra R A := φ.toAlgebra' hc'
  have smul_def : ∀ (r : R) (a : A), r • a = c r * a := fun r a => rfl
  -- a row v becomes the fermion Σ_b v_b η_b
  let T : (Fin k → R) →ₗ[R] A := ∑ b, (LinearMap.proj b).smulRight (η b)
  have T_apply : ∀ v, T v = ∑ b, c (v b) * η b := by
    intro v; simp [T, LinearMap.sum_apply, smul_def]
  have hT : ∀ v w, T v * T w = -(T w * T v) := by
    intro v w
    rw [T_apply, T_apply, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc c (v a) * η a * (c (w b) * η b) = c (v a) * (η a * c (w b)) * η b := by simp only [mul_assoc]
      _ = c (v a) * (c (w b) * η a) * η b := by rw [← hc' (w b) (η a)]
      _ = (c (v a) * c (w b)) * (η a * η b) := by simp only [mul_assoc]
      _ = (c (w b) * c (v a)) * -(η b * η a) := by rw [hc' (v a) (c (w b)), ha' a b]
      _ = -(c (w b) * (c (v a) * η b) * η a) := by simp only [mul_neg, mul_assoc]
      _ = -(c (w b) * (η b * c (v a)) * η a) := by rw [hc' (v a) (η b)]
      _ = _ := by simp only [mul_assoc]
  have hTT : ∀ v, T v * T v = 0 := by
    intro v
    rw [T_apply, Finset.sum_mul_sum]
    have e : ∀ a b, c (v a) * η a * (c (v b) * η b) = -(c (v b) * η b * (c (v a) * η a)) := by
      intro a b
      calc c (v a) * η a * (c (v b) * η b) = c (v a) * (η a * c (v b)) * η b := by simp only [mul_assoc]
        _ = c (v a) * (c (v b) * η a) * η b := by rw [← hc' (v b) (η a)]
        _ = (c (v a) * c (v b)) * (η a * η b) := by simp only [mul_assoc]
        _ = (c (v b) * c (v a)) * -(η b * η a) := by rw [hc' (v a) (c (v b)), ha' a b]
        _ = -(c (v b) * (c (v a) * η b) * η a) := by simp only [mul_neg, mul_assoc]
        _ = -(c (v b) * (η b * c (v a)) * η a) := by rw [hc' (v a) (η b)]
        _ = _ := by simp only [mul_assoc]
    have d : ∀ a, c (v a) * η a * (c (v a) * η a) = 0 := by
      intro a
      calc c (v a) * η a * (c (v a) * η a) = c (v a) * (η a * c (v a)) * η a := by simp only [mul_assoc]
        _ = c (v a) * (c (v a) * η a) * η a := by rw [← hc' (v a) (η a)]
        _ = c (v a) * c (v a) * (η a * η a) := by simp only [mul_assoc]
        _ = 0 := by rw [hs', mul_zero]
    rw [← Finset.sum_product']
    refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ _; show _ + _ = (0 : A); rw [e a b]; exact neg_add_cancel _
    · rintro ⟨a, b⟩ _ h0 h1; apply h0
      have : a = b := (Prod.mk.inj h1).2
      subst this; exact d a
    · intro _ _; exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    · intro _ _; rfl
  -- the product of all rows is an alternating function of the rows
  let f : MultilinearMap R (fun _ : Fin k => Fin k → R) A := (MultilinearMap.mkPiAlgebraFin R k A).compLinearMap fun _ => T
  have f_apply : ∀ v, f v = ((List.finRange k).map fun i => T (v i)).prod := by
    intro v; simp only [f, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_eq_map]
  have f_prodL : ∀ v, f v = prodL (List.finRange k) fun i => T (v i) := by
    intro v; rw [f_apply, prodL_eq]
  let F : (Fin k → R) [⋀^Fin k]→ₗ[R] A := { f with
    map_eq_zero_of_eq' := by
      intro v i j hv hij
      show f v = 0
      rw [f_prodL]
      have p1 : (List.finRange k).Perm (i :: j :: ((List.finRange k).erase i).erase j) := by
        refine (List.perm_cons_erase (List.mem_finRange i)).trans (List.Perm.cons i ?_)
        exact List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hij)).mpr (List.mem_finRange j))
      obtain ⟨b, hb⟩ := perm_sign p1
      rw [hb A (fun i => T (v i)) (fun a b => hT _ _)]
      simp only [prodL_cons]
      have : T (v i) * (T (v j) * prodL (((List.finRange k).erase i).erase j) fun i => T (v i)) = 0 := by
        rw [← hv, ← mul_assoc, hTT, zero_mul]
      show (sg b : A) * (T (v i) * (T (v j) * prodL (((List.finRange k).erase i).erase j) fun i => T (v i))) = 0
      rw [this, mul_zero] }
  have F_apply : ∀ v, F v = prodL (List.finRange k) fun i => T (v i) := f_prodL
  let e₀ : Fin k → Fin k → R := fun i => Pi.single i 1
  let D : (Fin k → R) [⋀^Fin k]→ₗ[R] A := (LinearMap.toSpanSingleton R A (F e₀)).compAlternatingMap Matrix.detRowAlternating
  have D_apply : ∀ v : Fin k → Fin k → R, D v = Matrix.det (Matrix.of v) • F e₀ := fun v => rfl
  have key : F = D := by
    refine Module.Basis.ext_alternating (Pi.basisFun R (Fin k)) fun v hv => ?_
    let σ : Equiv.Perm (Fin k) := Equiv.ofBijective v (Finite.injective_iff_bijective.mp hv)
    have e : (fun i => Pi.basisFun R (Fin k) (v i)) = e₀ ∘ σ := by
      funext i; simp [e₀, σ, Pi.basisFun_apply]
    rw [e, F.map_perm, D.map_perm]; congr 1
    rw [D_apply]
    have : Matrix.of e₀ = (1 : Matrix (Fin k) (Fin k) R) := by
      ext i j; simp [e₀, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [this, Matrix.det_one, one_smul]
  have h2 : F (fun a => m a) = D (fun a => m a) := by rw [key]
  rw [D_apply, F_apply] at h2
  have h3 : Matrix.det (Matrix.of fun a => m a) = 1 := hm
  rw [h3, one_smul, F_apply] at h2
  have h4 : ∀ a, T (m a) = sumL (List.finRange k) fun b => c (m a b) * η b := by
    intro a; rw [T_apply, sumL_eq, Fin.sum_univ_def]
  have h5 : ∀ a, T (e₀ a) = η a := by
    intro a; rw [T_apply]
    rw [Finset.sum_eq_single a]
    · simp [e₀, h1']
    · intro b _ hb
      have c0 : c 0 = 0 := φ.map_zero
      simp [e₀, hb, c0]
    · intro h; exact absurd (Finset.mem_univ a) h
  simp only [h4, h5] at h2
  exact h2
end Twin
end

section
/- The group SO(k), its Haar measure, and the average that the gauge theory needs. -/
open MeasureTheory Matrix
namespace Twin

/-- SO(k): the real k × k matrices with m mᵀ = 1 and determinant one -/
abbrev SO (k : ℕ) := Matrix.specialOrthogonalGroup (Fin k) ℝ

theorem mem_SO {k : ℕ} (m : Matrix (Fin k) (Fin k) ℝ) :
    m ∈ Matrix.specialOrthogonalGroup (Fin k) ℝ ↔ m * mᵀ = 1 ∧ m.det = 1 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]

section Topology
variable {k : ℕ}
theorem coe_inv_SO (A : SO k) : ((A⁻¹ : SO k) : Matrix (Fin k) (Fin k) ℝ) = (A : Matrix (Fin k) (Fin k) ℝ)ᵀ := by
  ext i j; rfl
instance : ContinuousInv (SO k) := ⟨by
  refine Continuous.subtype_mk (f := fun A : SO k => ((A⁻¹ : SO k) : Matrix (Fin k) (Fin k) ℝ)) ?_ _
  simp only [coe_inv_SO]
  exact continuous_subtype_val.matrix_transpose⟩
instance : IsTopologicalGroup (SO k) where

theorem entry_bound (A : SO k) (i j : Fin k) : (A : Matrix (Fin k) (Fin k) ℝ) i j ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := ((mem_SO _).mp A.2).1
  have h1 : ∑ l, (A : Matrix (Fin k) (Fin k) ℝ) i l * (A : Matrix (Fin k) (Fin k) ℝ) i l = 1 := by
    have := congrFun (congrFun h i) i
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
  have h2 : (A : Matrix (Fin k) (Fin k) ℝ) i j * (A : Matrix (Fin k) (Fin k) ℝ) i j ≤ 1 := by
    rw [← h1]
    exact Finset.single_le_sum (f := fun l => (A : Matrix (Fin k) (Fin k) ℝ) i l * (A : Matrix (Fin k) (Fin k) ℝ) i l)
      (fun l _ => mul_self_nonneg _) (Finset.mem_univ j)
  exact abs_le.mp (abs_le_of_sq_le_sq (by nlinarith) (by norm_num))

instance : CompactSpace (SO k) := by
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin k => Set.pi Set.univ fun _ : Fin k => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hc : IsCompact ((Matrix.specialOrthogonalGroup (Fin k) ℝ : Submonoid (Matrix (Fin k) (Fin k) ℝ)) : Set (Matrix (Fin k) (Fin k) ℝ)) := by
    refine IsCompact.of_isClosed_subset hK ?_ ?_
    · have e : ((Matrix.specialOrthogonalGroup (Fin k) ℝ : Submonoid (Matrix (Fin k) (Fin k) ℝ)) : Set (Matrix (Fin k) (Fin k) ℝ))
          = {m | m * mᵀ = 1} ∩ {m | m.det = 1} := by
        ext m; exact mem_SO m
      rw [e]
      exact (isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose) continuous_const).inter
        (isClosed_eq continuous_id.matrix_det continuous_const)
    · intro m hm i _ j _
      exact entry_bound ⟨m, hm⟩ i j
  exact isCompact_iff_compactSpace.mp hc
instance : MeasurableSpace (SO k) := borel _
instance : BorelSpace (SO k) := ⟨rfl⟩
end Topology

/-- Haar's measure on SO(k), with total mass one -/
noncomputable def haar (k : ℕ) : Measure (SO k) := Measure.haarMeasure ⊤
instance (k : ℕ) : IsProbabilityMeasure (haar k) := ⟨Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (SO k)))⟩
instance (k : ℕ) : (haar k).IsMulLeftInvariant := Measure.isMulLeftInvariant_haarMeasure ⊤

/-- continuous functions on SO(k) can be integrated -/
theorem integrable_SO {k : ℕ} {f : SO k → ℂ} (hf : Continuous f) : Integrable f (haar k) := by
  obtain ⟨C, hC⟩ := (isCompact_range hf).isBounded.exists_norm_le
  exact Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => hC _ ⟨x, rfl⟩)

/-- the diagonal matrix that changes the signs of the rows a and b -/
def flipM {k : ℕ} (a b : Fin k) : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal fun i => if i = a ∨ i = b then -1 else 1
theorem flipM_mem {k : ℕ} (a b : Fin k) (h : a ≠ b) : flipM a b ∈ Matrix.specialOrthogonalGroup (Fin k) ℝ := by
  rw [mem_SO]; constructor
  · unfold flipM
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; split <;> norm_num
  · unfold flipM
    rw [Matrix.det_diagonal, Finset.prod_ite]
    have : (Finset.univ.filter fun i : Fin k => i = a ∨ i = b) = {a, b} := by ext i; simp
    rw [this]; simp [Finset.card_pair h]

/-- THE GAUGE GROUP SO(k) WITH HAAR'S AVERAGE. The good functions are the continuous ones. -/
noncomputable def haarGauge (k : ℕ) : Gauge ℂ (List.finRange k) where
  Ω := SO k
  mat o a b := (((o : Matrix (Fin k) (Fin k) ℝ) a b : ℝ) : ℂ)
  Good f := Continuous f
  good_const r := continuous_const
  good_add f g hf hg := hf.add hg
  good_mat a b f hf := (Complex.continuous_ofReal.comp ((continuous_subtype_val).matrix_elem a b)).mul hf
  E f := ∫ o, f o ∂haar k
  E_add f g hf hg := integral_add (integrable_SO hf) (integrable_SO hg)
  E_smul r f := integral_const_mul r f
  E_one := by simp
  flip a _ b _ hab := by
    refine ⟨fun o => ⟨flipM a b, flipM_mem a b hab⟩ * o, fun f => integral_mul_left_eq_self (μ := haar k) f _, ?_⟩
    intro o x y
    have e : ((((⟨flipM a b, flipM_mem a b hab⟩ : SO k) * o : SO k) : Matrix (Fin k) (Fin k) ℝ) x y)
        = (if x = a ∨ x = b then -1 else 1) * (o : Matrix (Fin k) (Fin k) ℝ) x y := by
      show ((flipM a b) * (o : Matrix (Fin k) (Fin k) ℝ)) x y = _
      unfold flipM; rw [Matrix.diagonal_mul]
    rw [e]; split <;> simp
  det o := by
    have h : ((o : Matrix (Fin k) (Fin k) ℝ).map (algebraMap ℝ ℂ)).det = 1 := by
      have := RingHom.map_det (algebraMap ℝ ℂ) (o : Matrix (Fin k) (Fin k) ℝ)
      rw [((mem_SO _).mp o.2).2, map_one] at this
      exact this.symm
    exact detOne_of_det _ h

/-- the average in `haarGauge` is the integral over SO(k) with Haar's measure -/
theorem haarGauge_average (k : ℕ) (f : SO k → ℂ) : (haarGauge k).E f = ∫ o, f o ∂haar k := rfl
/-- Haar's measure does not change if all matrices are multiplied from the left by a fixed rotation. Together with the total mass one this fixes it. -/
theorem haar_invariant (k : ℕ) (g : SO k) (f : SO k → ℂ) : ∫ o, f (g * o) ∂haar k = ∫ o, f o ∂haar k :=
  integral_mul_left_eq_self f g
end Twin
end

section
/- The final theorems: every Ising model on a finite network with real couplings is an SO(k) gauge theory at infinite coupling. -/
open MeasureTheory
namespace Twin

/-! ### From lists to sums and products over finite sets -/
theorem prodL_univ {α : Type} [Fintype α] (f : α → ℂ) : prodL (Finset.univ : Finset α).toList f = ∏ a, f a := by
  rw [← Finset.prod_map_toList]
  generalize (Finset.univ : Finset α).toList = l
  induction l with
  | nil => rfl
  | cons a l ih => rw [prodL_cons, ih, List.map_cons, List.prod_cons]
theorem prodL_nodup {α : Type} [Fintype α] [DecidableEq α] (l : List α) (hl : l.Nodup) (hf : ∀ a, a ∈ l) (f : α → ℂ) : prodL l f = ∏ a, f a := by
  rw [← prodL_univ]
  exact prodL_perm ((List.perm_ext_iff_of_nodup hl (Finset.nodup_toList _)).mpr fun a => by simp [hf a]) f

/-- the spins as complex numbers -/
def spin {V : Type} (σ : V → ℤˣ) : V → ℂ := fun v => ((σ v : ℤ) : ℂ)
theorem spin_cases {V : Type} (σ : V → ℤˣ) (v : V) : spin σ v = 1 ∨ spin σ v = -1 := by
  rcases Int.units_eq_one_or (σ v) with h | h <;> simp [spin, h]

/-- the sum over all signs, written as a sum over all functions into {1, -1} -/
theorem sumS_univ {V : Type} [Fintype V] [DecidableEq V] (l : List V) (hl : l.Nodup) (hf : ∀ v, v ∈ l) (F : (V → ℂ) → ℂ) :
    sumS l F = ∑ σ : V → ℤˣ, F (spin σ) := by
  -- first as a sum over the set of down spins
  let s : Finset V → V → ℂ := fun S v => if v ∈ S then -1 else 1
  have h1 : ∀ (l : List V), l.Nodup → ∀ F : (V → ℂ) → ℂ, sumS l F = ∑ S ∈ l.toFinset.powerset, F (s S) := by
    intro l; induction l with
    | nil => intro _ F; simp [sumS, s]
    | cons x l ih =>
      intro hl F
      have hx := List.nodup_cons.mp hl
      have hx' : x ∉ l.toFinset := by simpa using hx.1
      rw [List.toFinset_cons, Finset.sum_powerset_insert hx']
      simp only [sumS]
      rw [ih hx.2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hS' : x ∉ S := fun h => hx' (Finset.mem_powerset.mp hS h)
      congr 2
      · funext v; by_cases hv : v = x
        · subst hv; simp [upd, s, hS']
        · simp [upd, s, hv]
      · funext v; by_cases hv : v = x
        · subst hv; simp [upd, s]
        · simp [upd, s, hv]
  rw [h1 l hl]
  have e : l.toFinset = Finset.univ := by ext v; simp [hf v]
  rw [e, Finset.powerset_univ]
  refine Finset.sum_nbij' (fun S v => if v ∈ S then (-1 : ℤˣ) else 1) (fun σ => Finset.univ.filter fun v => σ v = -1) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro _ _; exact Finset.mem_univ _
  · intro S _; ext v; by_cases hv : v ∈ S <;> simp [hv]
  · intro σ _; funext v; rcases Int.units_eq_one_or (σ v) with h | h <;> simp [h]
  · intro S _; congr 1; funext v; by_cases hv : v ∈ S <;> simp [s, spin, hv]

/-! ### Real couplings -/
/-- e^{K x} = cosh K (1 + tanh K · x) for x = ±1 -/
theorem boltz (K : ℝ) (x : ℂ) (hx : x = 1 ∨ x = -1) : Complex.exp (K * x) = (Real.cosh K : ℂ) * (1 + (Real.tanh K : ℂ) * x) := by
  have hc : (Real.cosh K : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos K).ne'
  have ht : (Real.cosh K : ℂ) * (Real.tanh K : ℂ) = (Real.sinh K : ℂ) := by
    rw [← Complex.ofReal_mul, Real.tanh_eq_sinh_div_cosh, mul_div_cancel₀ _ (Real.cosh_pos K).ne']
  rcases hx with rfl | rfl
  · rw [mul_one, mul_one, mul_add, mul_one, ht, ← Complex.ofReal_add, Real.cosh_add_sinh, Complex.ofReal_exp]
  · rw [mul_neg, mul_one, mul_neg, mul_one, mul_add, mul_one, mul_neg, ht, ← sub_eq_add_neg, ← Complex.ofReal_sub, Real.cosh_sub_sinh, Complex.ofReal_exp,
      Complex.ofReal_neg]
theorem half_free (x : ℂ) (h : x + x = 0) : x = 0 := by
  have : (2 : ℂ) * x = 0 := by rw [two_mul]; exact h
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero

/-! ### The numbers that the three directions need, and the hopping strengths -/
theorem sq3 : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
theorem sq3_ne : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
  intro h; have := sq3; rw [h] at this; norm_num at this
/-- exp(2πi/3) = (-1 + i√3)/2, the turn by 120 degrees -/
noncomputable def om : ℂ := (-1 + ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I) / 2
theorem om_eq : om * om + om + 1 = 0 := by
  have h := sq3; have hI := Complex.I_mul_I
  unfold om
  linear_combination (1 / 4 : ℂ) * Complex.I * Complex.I * h + (3 / 4 : ℂ) * hI
/-- the hopping strength i T^(1/k)/√3 that gives the weight T on a bond, for k = 2n colours -/
noncomputable def amp (n : ℕ) (T : ℂ) : ℂ := Complex.I * T ^ (((2 * n : ℕ) : ℂ)⁻¹) / ((Real.sqrt 3 : ℝ) : ℂ)
theorem amp_eq (n : ℕ) (hn : 0 < n) (T : ℂ) : (-3 * amp n T ^ 2) ^ n = T := by
  have h1 : -3 * amp n T ^ 2 = (T ^ (((2 * n : ℕ) : ℂ)⁻¹)) ^ 2 := by
    have h := sq3; have hI := Complex.I_mul_I; have h0 := sq3_ne
    unfold amp
    rw [div_pow, mul_pow, pow_two Complex.I, hI, pow_two ((Real.sqrt 3 : ℝ) : ℂ), h]; ring
  rw [h1, ← pow_mul]; exact Complex.cpow_nat_inv_pow T (by omega)

/-! ### Any finite network, given by the two ends of every bond -/
section Net
variable {V D : Type} [Fintype V] [DecidableEq V] [DecidableEq D]
def netAtt (a b : D → V) : D × Bool → V := fun ℓ => if ℓ.2 then b ℓ.1 else a ℓ.1
/-- atoms V, the bonds of the list l, and bond e from a e to b e. Several bonds between two atoms are allowed, and also a bond from an atom to itself. -/
noncomputable def net (l : List D) (hl : l.Nodup) (a b : D → V) : Lattice D V where
  bonds := l
  sites := (Finset.univ : Finset V).toList
  att := netAtt a b
  inc := fun v => (l.flatMap fun e => [(e, false), (e, true)]).filter fun ℓ => decide (netAtt a b ℓ = v)
  inc_att := by intro v _ ℓ hℓ; simpa using (List.mem_filter.mp hℓ).2
  hand := by
    have hn : (l.flatMap fun e => [(e, false), (e, true)]).Nodup := nodup_blocks _ hl [false, true] (by decide)
    generalize (l.flatMap fun e => [(e, false), (e, true)]) = m at *
    rw [List.perm_ext_iff_of_nodup ?_ hn]
    · intro ℓ; simp
    · rw [List.nodup_flatMap]
      refine ⟨fun v _ => hn.filter _, ?_⟩
      refine List.Pairwise.imp ?_ (Finset.nodup_toList (Finset.univ : Finset V))
      intro v w hvw
      rw [Function.onFun, List.disjoint_left]
      intro ℓ h1 h2
      have e1 : netAtt a b ℓ = v := by simpa using (List.mem_filter.mp h1).2
      have e2 : netAtt a b ℓ = w := by simpa using (List.mem_filter.mp h2).2
      exact hvw (e1.symm.trans e2)
theorem net_inc (l : List D) (hl : l.Nodup) (a b : D → V) (h : ∀ v, ∃ e ∈ l, a e = v ∨ b e = v) :
    ∀ v ∈ (net l hl a b).sites, (net l hl a b).inc v ≠ [] := by
  intro v _
  obtain ⟨e, he, h | h⟩ := h v
  · refine List.ne_nil_of_mem (a := (e, false)) ?_
    simp [net, netAtt, h, he]
  · refine List.ne_nil_of_mem (a := (e, true)) ?_
    simp [net, netAtt, h, he]
end Net

section Main
variable {V E P : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P] [DecidableEq P]

noncomputable def pairList (P E : Type) [Fintype P] : List (P ⊕ E) := (Finset.univ : Finset P).toList.map Sum.inl
noncomputable def bondList (P E : Type) [Fintype E] : List (P ⊕ E) := (Finset.univ : Finset E).toList.map Sum.inr
omit [DecidableEq E] [DecidableEq P] in
theorem lists_nodup : (pairList P E ++ bondList P E).Nodup := by
  rw [List.nodup_append]
  refine ⟨(Finset.nodup_toList _).map Sum.inl_injective, (Finset.nodup_toList _).map Sum.inr_injective, ?_⟩
  intro p hp q hq h
  simp only [pairList, bondList, List.mem_map] at hp hq
  obtain ⟨p', _, rfl⟩ := hp; obtain ⟨q', _, rfl⟩ := hq
  cases h
/-- The network of a magnet. The atoms are V. The bond e ∈ E joins the atoms a e and b e. Besides, some pairs of atoms may be marked: the pair p ∈ P
    consists of x p and y p. Marked pairs carry no coupling, they only get their two places in the rings. -/
noncomputable def network (a b : E → V) (x y : P → V) : Lattice (P ⊕ E) V :=
  net (pairList P E ++ bondList P E) lists_nodup (Sum.elim x a) (Sum.elim y b)
theorem network_bonds (a b : E → V) (x y : P → V) : (network a b x y).bonds.Nodup := lists_nodup

/-- the hopping strengths: i (tanh K)^(1/k)/√3 on the bonds of the magnet, i/√3 on all others -/
noncomputable def strength (n : ℕ) (K : E → ℝ) : DB (P ⊕ E) → ℂ
  | .out (.inr e) => amp n ((Real.tanh (K e) : ℝ) : ℂ)
  | _ => amp n 1

/-- THE GAUGE THEORY. On the decorated network there is one matrix of SO(k), k = 2n, for each bond, averaged with Haar's measure, and one two-component
    Majorana field with k colours and mass one at each point. The hopping terms are str · ψᵀ ε (1 - t·σ) O ψ' with three directions t in a plane.
    There is no other term for the matrices: the gauge coupling is infinite. For every marked pair p in the set S the baryons of its two points
    are inserted, that is the product of all k colours at each of them. S = ∅ is the partition function. -/
noncomputable def Zso (a b : E → V) (x y : P → V) (n : ℕ) (K : E → ℝ) (S : Finset P) : ℂ :=
  avg (dec (network a b x y) (network_bonds a b x y)) (List.finRange (2 * n)) 1
    (model 1 _ (points_nodup _ (dec_sites _ (network_bonds a b x y)) _ (List.nodup_finRange _))) (legsP om colD (strength n K)) (haarGauge (2 * n))
    (prodL ((((Finset.univ : Finset P).toList.filter fun p => decide (p ∈ S)).map Sum.inl).map DB.out)
      (baryon (dec (network a b x y) (network_bonds a b x y)) (List.finRange (2 * n)) 1
        (model 1 _ (points_nodup _ (dec_sites _ (network_bonds a b x y)) _ (List.nodup_finRange _))) (legsP om colD (strength n K))))
    ((bondList P E).map DB.out ++ rings (network a b x y))

theorem filter_mem_subs {α : Type} (q : α → Bool) (l : List α) : l.filter q ∈ subs l := by
  induction l with
  | nil => simp [subs]
  | cons a l ih =>
    simp only [subs, List.mem_append, List.mem_map]
    by_cases h : q a = true
    · rw [List.filter_cons_of_pos h]; exact Or.inr ⟨_, ih, rfl⟩
    · rw [List.filter_cons_of_neg h]; exact Or.inl ih

/-- EVERY ISING MODEL IS A GAUGE THEORY. Any finite set V of atoms, any finite set E of bonds, any real coupling K on every bond, any set P of marked pairs,
    such that every atom has at least one bond or mark. Then for every even number k = 2n ≥ 2 of colours, and every set S of marked pairs,

      Σ_σ ∏_{p ∈ S} σ_x σ_y · exp(Σ_e K_e σ_a σ_b)  =  ∏_e cosh K_e · Zso S .

    The sum runs over all ways to put 1 or -1 on every atom. -/
theorem ising_is_gauge_theory (a b : E → V) (x y : P → V) (hV : ∀ v, (∃ e, a e = v ∨ b e = v) ∨ ∃ p, x p = v ∨ y p = v)
    (n : ℕ) (hn : 0 < n) (K : E → ℝ) (S : Finset P) :
    ∑ σ : V → ℤˣ, (∏ p ∈ S, spin σ (x p) * spin σ (y p)) * Complex.exp (∑ e, (K e : ℂ) * (spin σ (a e) * spin σ (b e)))
      = (∏ e, ((Real.cosh (K e) : ℝ) : ℂ)) * Zso a b x y n K S := by
  let T : P ⊕ E → ℂ := Sum.elim (fun _ => 1) fun e => ((Real.tanh (K e) : ℝ) : ℂ)
  have hiso : ∀ v ∈ (network a b x y).sites, (network a b x y).inc v ≠ [] := by
    refine net_inc _ _ _ _ fun v => ?_
    rcases hV v with ⟨e, h⟩ | ⟨p, h⟩
    · exact ⟨Sum.inr e, by simp [bondList], h⟩
    · exact ⟨Sum.inl p, by simp [pairList], h⟩
  have main := every_network (network a b x y) (network_bonds a b x y) (Finset.nodup_toList _) hiso (pairList P E) (bondList P E) rfl
    (P := ((Finset.univ : Finset P).toList.filter fun p => decide (p ∈ S)).map Sum.inl) (subs_map Sum.inl (filter_mem_subs _ _))
    (List.finRange (2 * n)) n List.length_finRange hn (List.nodup_finRange _)
    (model 1 _ (points_nodup _ (dec_sites _ (network_bonds a b x y)) _ (List.nodup_finRange _))) (haarGauge (2 * n)) half_free om om_eq (strength n K) T
    (fun ℓ => ⟨amp_eq n hn 1, amp_eq n hn 1⟩)
    (fun d => by
      rcases d with p | e
      · exact amp_eq n hn 1
      · exact amp_eq n hn _)
  have main' : Zso a b x y n K S = _ := main
  rw [main', sumS_univ (network a b x y).sites (Finset.nodup_toList _) (fun v => Finset.mem_toList.mpr (Finset.mem_univ v)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h1 : (prodL (((Finset.univ : Finset P).toList.filter fun p => decide (p ∈ S)).map Sum.inl) fun d : P ⊕ E =>
      T d * (spin σ ((network a b x y).att (d, false)) * spin σ ((network a b x y).att (d, true)))) = ∏ p ∈ S, spin σ (x p) * spin σ (y p) := by
    rw [prodL_map]
    have e1 : ((Finset.univ : Finset P).toList.filter fun p => decide (p ∈ S)).Perm S.toList :=
      (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _) (Finset.nodup_toList _)).mpr fun p => by simp
    rw [prodL_perm e1, ← Finset.prod_map_toList]
    generalize S.toList = l
    induction l with
    | nil => rfl
    | cons p l ih =>
      rw [prodL_cons, ih, List.map_cons, List.prod_cons]; congr 1
      show (1 : ℂ) * (spin σ (x p) * spin σ (y p)) = _
      rw [one_mul]
  have h2 : (prodL (bondList P E) fun d : P ⊕ E =>
      1 + T d * (spin σ ((network a b x y).att (d, false)) * spin σ ((network a b x y).att (d, true))))
      = ∏ e, (1 + ((Real.tanh (K e) : ℝ) : ℂ) * (spin σ (a e) * spin σ (b e))) := by
    unfold bondList; rw [prodL_map, prodL_univ]; rfl
  have h3 : Complex.exp (∑ e, (K e : ℂ) * (spin σ (a e) * spin σ (b e)))
      = (∏ e, ((Real.cosh (K e) : ℝ) : ℂ)) * ∏ e, (1 + ((Real.tanh (K e) : ℝ) : ℂ) * (spin σ (a e) * spin σ (b e))) := by
    rw [Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => boltz (K e) _ ?_
    rcases spin_cases σ (a e) with h | h <;> rcases spin_cases σ (b e) with h' | h' <;> rw [h, h'] <;> simp
  rw [h3]
  have h12 := congrArg₂ (fun p q : ℂ => p * q) h1 h2
  refine Eq.trans ?_ (congrArg (fun z => (∏ e, ((Real.cosh (K e) : ℝ) : ℂ)) * z) h12.symm)
  ring

/-- the partition function alone: no marked pairs -/
theorem ising_partition_function (a b : E → V) (hV : ∀ v, ∃ e, a e = v ∨ b e = v) (n : ℕ) (hn : 0 < n) (K : E → ℝ) :
    ∑ σ : V → ℤˣ, Complex.exp (∑ e, (K e : ℂ) * (spin σ (a e) * spin σ (b e)))
      = (∏ e, ((Real.cosh (K e) : ℝ) : ℂ)) * Zso a b (Empty.elim : Empty → V) Empty.elim n K ∅ := by
  rw [← ising_is_gauge_theory a b _ _ (fun v => Or.inl (hV v)) n hn K ∅]
  simp

/-- correlations: the mean of a product of pairs of spins is the mean of the product of their baryons -/
theorem ising_correlations (a b : E → V) (x y : P → V) (hV : ∀ v, (∃ e, a e = v ∨ b e = v) ∨ ∃ p, x p = v ∨ y p = v)
    (n : ℕ) (hn : 0 < n) (K : E → ℝ) (S : Finset P) :
    (∑ σ : V → ℤˣ, (∏ p ∈ S, spin σ (x p) * spin σ (y p)) * Complex.exp (∑ e, (K e : ℂ) * (spin σ (a e) * spin σ (b e))))
        / ∑ σ : V → ℤˣ, Complex.exp (∑ e, (K e : ℂ) * (spin σ (a e) * spin σ (b e)))
      = Zso a b x y n K S / Zso a b x y n K ∅ := by
  have h0 : ∑ σ : V → ℤˣ, Complex.exp (∑ e, (K e : ℂ) * (spin σ (a e) * spin σ (b e))) = (∏ e, ((Real.cosh (K e) : ℝ) : ℂ)) * Zso a b x y n K ∅ := by
    rw [← ising_is_gauge_theory a b x y hV n hn K ∅]; simp
  have hc : (∏ e, ((Real.cosh (K e) : ℝ) : ℂ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e _ => by exact_mod_cast (Real.cosh_pos (K e)).ne'
  rw [ising_is_gauge_theory a b x y hV n hn K S, h0, mul_div_mul_left _ _ hc]
end Main

/-! ### One point for each atom -/
section OnePoint
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
/-- the sum over all spins on any lattice, bond by bond: e^{K σσ'} = cosh K (1 + tanh K · σσ') -/
theorem magnet_sum (L : Lattice E V) (hS : L.sites.Nodup) (hSa : ∀ v, v ∈ L.sites) (hN : L.bonds.Nodup) (hNa : ∀ e, e ∈ L.bonds) (K : E → ℝ) :
    ∑ σ : V → ℤˣ, Complex.exp (∑ e, (K e : ℂ) * (spin σ (L.att (e, false)) * spin σ (L.att (e, true))))
      = (∏ e, ((Real.cosh (K e) : ℝ) : ℂ)) * Zmagnet L fun e => ((Real.tanh (K e) : ℝ) : ℂ) := by
  unfold Zmagnet
  rw [sumS_univ L.sites hS hSa, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [prodL_nodup L.bonds hN hNa, Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => boltz (K e) _ ?_
  rcases spin_cases σ (L.att (e, false)) with h | h <;> rcases spin_cases σ (L.att (e, true)) with h' | h' <;> rw [h, h'] <;> simp
/-- the network itself, without rings -/
noncomputable def plain (a b : E → V) : Lattice E V := net (Finset.univ : Finset E).toList (Finset.nodup_toList _) a b
/-- the gauge theory with SO(2n) and Haar's measure on the network itself, with the directions col out of three directions in a plane -/
noncomputable def Zplain (a b : E → V) (col : E → Fin 3) (n : ℕ) (K : E → ℝ) : ℂ :=
  Zgauge (plain a b) (List.finRange (2 * n)) 1 (model 1 _ (points_nodup (plain a b) (Finset.nodup_toList _) _ (List.nodup_finRange _)))
    (legsP om col fun e => amp n ((Real.tanh (K e) : ℝ) : ℂ)) (haarGauge (2 * n))

/-- ONE POINT FOR EACH ATOM. If every bond leads from a first kind of atoms to a second kind, and the bonds at each atom have different directions out of
    three (so there are at most three), then the network itself carries the gauge theory. The honeycomb lattice is an example. -/
theorem ising_one_point_each (a b : E → V) (col : E → Fin 3) (hab : ∀ e f, a e ≠ b f) (ha : ∀ e f, e ≠ f → a e = a f → col e ≠ col f)
    (hb : ∀ e f, e ≠ f → b e = b f → col e ≠ col f) (n : ℕ) (hn : 0 < n) (K : E → ℝ) :
    ∑ σ : V → ℤˣ, Complex.exp (∑ e, (K e : ℂ) * (spin σ (a e) * spin σ (b e)))
      = (∏ e, ((Real.cosh (K e) : ℝ) : ℂ)) * (2 ^ Fintype.card V * Zplain a b col n K) := by
  have hN : (plain a b).bonds.Nodup := Finset.nodup_toList _
  have hS : (plain a b).sites.Nodup := Finset.nodup_toList _
  let kind : V → Bool := fun v => decide (∃ e, b e = v)
  have hk : ∀ x ∈ (plain a b).sites, ∀ ℓ ∈ (plain a b).inc x, ℓ.2 = kind x := by
    rintro x hx ⟨e, i⟩ hℓ
    have h := (plain a b).inc_att x hx _ hℓ
    cases i with
    | false =>
      have h' : a e = x := h
      simp only [kind]; symm; rw [decide_eq_false_iff_not]; rintro ⟨f, hf⟩; exact hab e f (h'.trans hf.symm)
    | true =>
      have h' : b e = x := h
      simp only [kind]; symm; rw [decide_eq_true_iff]; exact ⟨e, h'⟩
  have hc : ∀ x ∈ (plain a b).sites, ∀ ℓ m, [ℓ, m].Sublist ((plain a b).inc x) → col ℓ.1 ≠ col m.1 := by
    rintro x hx ⟨e, i⟩ ⟨f, j⟩ hs
    have h1 := (plain a b).inc_att x hx _ (hs.subset (by simp : (e, i) ∈ [(e, i), (f, j)]))
    have h2 := (plain a b).inc_att x hx _ (hs.subset (by simp : (f, j) ∈ [(e, i), (f, j)]))
    have k1 : i = kind x := hk x hx _ (hs.subset (by simp : (e, i) ∈ [(e, i), (f, j)]))
    have k2 : j = kind x := hk x hx _ (hs.subset (by simp : (f, j) ∈ [(e, i), (f, j)]))
    have hne : (e, i) ≠ (f, j) := by
      have := (inc_nodup (plain a b) hN x hx).sublist hs
      simpa using this
    have hij : i = j := k1.trans k2.symm
    subst hij
    have hef : e ≠ f := fun h => hne (by rw [h])
    cases i with
    | false => exact ha e f hef ((show a e = x from h1).trans (show a f = x from h2).symm)
    | true => exact hb e f hef ((show b e = x from h1).trans (show b f = x from h2).symm)
  have main := one_point_each (plain a b) (List.finRange (2 * n)) (model 1 _ (points_nodup (plain a b) (Finset.nodup_toList _) _ (List.nodup_finRange _)))
    (haarGauge (2 * n)) half_free (List.nodup_finRange _) hN hS n List.length_finRange hn om om_eq col (fun e => amp n ((Real.tanh (K e) : ℝ) : ℂ))
    (fun e => ((Real.tanh (K e) : ℝ) : ℂ)) kind hk hc (fun e => amp_eq n hn _)
  have hl : (plain a b).sites.length = Fintype.card V := Finset.length_toList _
  rw [hl] at main
  have main' : 2 ^ Fintype.card V * Zplain a b col n K = _ := main
  rw [main']
  exact magnet_sum (plain a b) hS (fun v => Finset.mem_toList.mpr (Finset.mem_univ v)) hN (fun e => Finset.mem_toList.mpr (Finset.mem_univ e)) K
end OnePoint
end Twin
end

section
/- The cubic magnet with four points for each atom and SO(6n), and the general statement for any hopping on lattices with at most three bonds at a point. -/
open MeasureTheory
namespace Twin

/-! ### The cubic lattice, bonds towards the corners of a tetrahedron -/
section Cube
theorem sq2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
/-- the number str = T^(1/k)/(2√2) for k = 6n colours. The hopping term is str · ψᵀ ε √3 (1 - t·σ) O ψ', so its strength is κ = √(3/8) T^(1/k). -/
noncomputable def amp6 (n : ℕ) (T : ℂ) : ℂ := T ^ (((6 * n : ℕ) : ℂ)⁻¹) / (2 * ((Real.sqrt 2 : ℝ) : ℂ))
theorem amp6_eq (n : ℕ) (hn : 0 < n) (T : ℂ) : (512 * amp6 n T ^ 6) ^ n = T := by
  have h1 : 512 * amp6 n T ^ 6 = (T ^ (((6 * n : ℕ) : ℂ)⁻¹)) ^ 6 := by
    unfold amp6
    have e : (2 * ((Real.sqrt 2 : ℝ) : ℂ)) ^ 6 = 512 := by
      calc (2 * ((Real.sqrt 2 : ℝ) : ℂ)) ^ 6 = 64 * (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) ^ 3 := by ring
        _ = 512 := by rw [sq2]; norm_num
    rw [div_pow, e]; ring
  rw [h1, ← pow_mul]; exact Complex.cpow_nat_inv_pow T (by omega)

/-- the strengths on the lattice with four points for each atom: bonds 0, 1, 2 are the chain, 3, 4, 5 the bonds of the magnet -/
noncomputable def strength6 {V : Type} (n : ℕ) (K : V → Fin 3 → ℝ) : V × Fin 6 → ℂ
  | (v, 3) => amp6 n ((Real.tanh (K v 0) : ℝ) : ℂ)
  | (v, 4) => amp6 n ((Real.tanh (K v 1) : ℝ) : ℂ)
  | (v, 5) => amp6 n ((Real.tanh (K v 2) : ℝ) : ℂ)
  | _ => amp6 n 1

variable (Lx Ly Lz : ℕ) [NeZero Lx] [NeZero Ly] [NeZero Lz]
/-- the gauge theory with SO(6n) and Haar's measure on the cubic lattice with four points for each atom -/
noncomputable def Zcubic (n : ℕ) (kind : Fin Lx × Fin Ly × Fin Lz → Bool) (K : Fin Lx × Fin Ly × Fin Lz → Fin 3 → ℝ) : ℂ :=
  Zgauge (cubic (torus Lx Ly Lz)) (List.finRange (6 * n)) 1
    (model 1 _ (points_nodup _ (sites_nodup _) _ (List.nodup_finRange _))) (legs (kinds kind) Complex.I ((Real.sqrt 3 : ℝ) : ℂ) (1 / 2) (strength6 n K)) (haarGauge (6 * n))

theorem torus_mem (v : Fin Lx × Fin Ly × Fin Lz) : v ∈ (torus Lx Ly Lz).verts := by
  obtain ⟨x, y, z⟩ := v; simp [torus]
theorem torus_length : (torus Lx Ly Lz).verts.length = Lx * Ly * Lz := by
  simp [torus, List.length_flatMap, mul_assoc]

/-- the sum over all spins of a periodic cubic magnet, bond by bond -/
theorem cubic_sum (K : Fin Lx × Fin Ly × Fin Lz → Fin 3 → ℝ) :
    ∑ σ : Fin Lx × Fin Ly × Fin Lz → ℤˣ, Complex.exp (∑ v, ∑ μ, (K v μ : ℂ) * (spin σ v * spin σ ((torus Lx Ly Lz).fwd μ v)))
      = (∏ v, ∏ μ, ((Real.cosh (K v μ) : ℝ) : ℂ)) * Zcube (torus Lx Ly Lz) fun v μ => ((Real.tanh (K v μ) : ℝ) : ℂ) := by
  unfold Zcube
  rw [sumS_univ _ (torus Lx Ly Lz).nodup (torus_mem Lx Ly Lz), Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [prodL_nodup _ (torus Lx Ly Lz).nodup (torus_mem Lx Ly Lz), Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  have h : ∀ μ, Complex.exp ((K v μ : ℂ) * (spin σ v * spin σ ((torus Lx Ly Lz).fwd μ v)))
      = ((Real.cosh (K v μ) : ℝ) : ℂ) * (1 + ((Real.tanh (K v μ) : ℝ) : ℂ) * (spin σ v * spin σ ((torus Lx Ly Lz).fwd μ v))) := by
    intro μ; refine boltz _ _ ?_
    rcases spin_cases σ v with h | h <;> rcases spin_cases σ ((torus Lx Ly Lz).fwd μ v) with h' | h' <;> rw [h, h'] <;> simp
  rw [Complex.exp_sum, Finset.prod_congr rfl fun μ _ => h μ, Finset.prod_mul_distrib]
  congr 1
  rw [Fin.prod_univ_three]

/-- the strengths for three directions in a plane: i T^(1/k)/√3 with T = 1 on the chains and T = tanh K on the bonds of the magnet -/
noncomputable def strengthF {V : Type} (n : ℕ) (K : V → Fin 3 → ℝ) : V × Fin 6 → ℂ
  | (v, 3) => amp n ((Real.tanh (K v 0) : ℝ) : ℂ)
  | (v, 4) => amp n ((Real.tanh (K v 1) : ℝ) : ℂ)
  | (v, 5) => amp n ((Real.tanh (K v 2) : ℝ) : ℂ)
  | _ => amp n 1
/-- the gauge theory with SO(2n) and Haar's measure on the cubic lattice with four points for each atom and three directions in a plane -/
noncomputable def Zflat (n : ℕ) (K : Fin Lx × Fin Ly × Fin Lz → Fin 3 → ℝ) : ℂ :=
  Zgauge (cubic (torus Lx Ly Lz)) (List.finRange (2 * n)) 1
    (model 1 _ (points_nodup _ (sites_nodup _) _ (List.nodup_finRange _))) (legsP om flat (strengthF n K)) (haarGauge (2 * n))

/-- THE CUBIC MAGNET on a periodic box of any size, with any real coupling on every bond, is the SO(k) gauge theory at infinite coupling for every even k:
    four points for each atom, three directions in a plane. -/
theorem cubic_ising_every_even (n : ℕ) (hn : 0 < n) (K : Fin Lx × Fin Ly × Fin Lz → Fin 3 → ℝ) :
    ∑ σ : Fin Lx × Fin Ly × Fin Lz → ℤˣ, Complex.exp (∑ v, ∑ μ, (K v μ : ℂ) * (spin σ v * spin σ ((torus Lx Ly Lz).fwd μ v)))
      = (∏ v, ∏ μ, ((Real.cosh (K v μ) : ℝ) : ℂ)) * (2 ^ (Lx * Ly * Lz) * Zflat Lx Ly Lz n K) := by
  have main := cubic_plane_box Lx Ly Lz half_free om om_eq n hn (haarGauge (2 * n)) (strengthF n K)
    (fun v μ => ((Real.tanh (K v μ) : ℝ) : ℂ)) (fun v => ⟨amp_eq n hn 1, amp_eq n hn 1, amp_eq n hn 1⟩)
    (fun v => ⟨amp_eq n hn _, amp_eq n hn _, amp_eq n hn _⟩)
  rw [torus_length] at main
  have main' : 2 ^ (Lx * Ly * Lz) * Zflat Lx Ly Lz n K = _ := main
  rw [main', cubic_sum]

/-- THE CUBIC MAGNET with bonds towards the corners of a tetrahedron, for SO(6n). -/
theorem cubic_ising_is_gauge_theory (n : ℕ) (hn : 0 < n) (kind : Fin Lx × Fin Ly × Fin Lz → Bool) (K : Fin Lx × Fin Ly × Fin Lz → Fin 3 → ℝ) :
    ∑ σ : Fin Lx × Fin Ly × Fin Lz → ℤˣ, Complex.exp (∑ v, ∑ μ, (K v μ : ℂ) * (spin σ v * spin σ ((torus Lx Ly Lz).fwd μ v)))
      = (∏ v, ∏ μ, ((Real.cosh (K v μ) : ℝ) : ℂ)) * (2 ^ (Lx * Ly * Lz) * Zcubic Lx Ly Lz n kind K) := by
  have main := cubic_twin_box Lx Ly Lz Complex.I ((Real.sqrt 3 : ℝ) : ℂ) (1 / 2) half_free Complex.I_mul_I sq3 (by norm_num) n hn (haarGauge (6 * n)) (strength6 n K)
    (fun v μ => ((Real.tanh (K v μ) : ℝ) : ℂ)) kind (fun v => ⟨amp6_eq n hn 1, amp6_eq n hn 1, amp6_eq n hn 1⟩)
    (fun v => ⟨amp6_eq n hn _, amp6_eq n hn _, amp6_eq n hn _⟩)
  rw [torus_length] at main
  have main' : 2 ^ (Lx * Ly * Lz) * Zcubic Lx Ly Lz n kind K = _ := main
  rw [main', cubic_sum]
end Cube

/-! ### The number six is needed for the tetrahedron -/
section Six
/-- the strength T^(1/k)/(2√2) for k = 2n colours; the hopping term is str · ψᵀ ε √3 (1 - t·σ) O ψ' -/
noncomputable def amp8 (n : ℕ) (T : ℂ) : ℂ := T ^ (((2 * n : ℕ) : ℂ)⁻¹) / (2 * ((Real.sqrt 2 : ℝ) : ℂ))
theorem amp8_eq (n : ℕ) (hn : 0 < n) (T : ℂ) : (8 * amp8 n T ^ 2) ^ n = T := by
  have h1 : 8 * amp8 n T ^ 2 = (T ^ (((2 * n : ℕ) : ℂ)⁻¹)) ^ 2 := by
    unfold amp8
    have e : (2 * ((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 8 := by rw [mul_pow, pow_two ((Real.sqrt 2 : ℝ) : ℂ), sq2]; norm_num
    rw [div_pow, e]; ring
  rw [h1, ← pow_mul]; exact Complex.cpow_nat_inv_pow T (by omega)

theorem om_pow (n : ℕ) : om ^ n = 1 ↔ 3 ∣ n := by
  have h := om_eq
  have h3 : om ^ 3 = 1 := by linear_combination (om - 1) * h
  have h1 : om ≠ 1 := by intro e; rw [e] at h; norm_num at h
  have h2 : om ^ 2 ≠ 1 := by
    intro e
    have e' : om = -2 := by linear_combination h - e
    rw [e'] at h; norm_num at h
  constructor
  · intro e
    have e1 : om ^ (n % 3) = 1 := by
      have := e
      rw [← Nat.div_add_mod n 3, pow_add, pow_mul, h3, one_pow, one_mul] at this
      exact this
    have hlt : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with hm | hm | hm
    · exact Nat.dvd_of_mod_eq_zero hm
    · rw [hm, pow_one] at e1; exact absurd e1 h1
    · rw [hm] at e1; exact absurd e1 h2
  · rintro ⟨q, rfl⟩; rw [pow_mul, h3, one_pow]

/-- the SO(2n) gauge theory on a ring of four points whose bonds have the four directions of the tetrahedron -/
noncomputable def Zring (n : ℕ) (K : Fin 4 → ℝ) : ℂ :=
  Zgauge ring4 (List.finRange (2 * n)) 1 (model 1 _ (points_nodup ring4 (by decide) _ (List.nodup_finRange _)))
    (legs4 Complex.I ((Real.sqrt 3 : ℝ) : ℂ) (1 / 2) fun e => amp8 n ((Real.tanh (K e) : ℝ) : ℂ)) (haarGauge (2 * n))

/-- SIX IS NEEDED. On this ring the gauge theory is the magnet if and only if the number 2n of colours is a multiple of six. -/
theorem ring_needs_six (n : ℕ) (hn : 0 < n) (K : Fin 4 → ℝ) (hK : ∀ e, K e ≠ 0) :
    (∑ σ : Fin 4 → ℤˣ, Complex.exp (∑ e, (K e : ℂ) * (spin σ (ring4.att (e, false)) * spin σ (ring4.att (e, true))))
      = (∏ e, ((Real.cosh (K e) : ℝ) : ℂ)) * (16 * Zring n K)) ↔ 6 ∣ 2 * n := by
  let T : Fin 4 → ℂ := fun e => ((Real.tanh (K e) : ℝ) : ℂ)
  have hT : ∀ e, T e ≠ 0 := by
    intro e h
    have h' : Real.tanh (K e) = 0 := Complex.ofReal_eq_zero.mp h
    rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h'
    rcases h' with h' | h'
    · rw [Real.sinh_eq, div_eq_zero_iff, sub_eq_zero] at h'
      rcases h' with h' | h'
      · have := Real.exp_injective h'
        exact hK e (by linarith)
      · norm_num at h'
    · exact (Real.cosh_pos (K e)).ne' h'
  have value : Zring n K = 1 + om ^ n * (T 0 * T 1 * T 2 * T 3) := by
    have e : om = (-1 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) * (1 / 2) := by unfold om; ring
    rw [e]
    exact six_is_needed Complex.I ((Real.sqrt 3 : ℝ) : ℂ) (1 / 2) (List.finRange (2 * n)) _ (haarGauge (2 * n)) half_free (List.nodup_finRange _) n
      List.length_finRange hn Complex.I_mul_I sq3 (by norm_num) _ T (fun e => amp8_eq n hn _)
  have hc : (∏ e, ((Real.cosh (K e) : ℝ) : ℂ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e _ => by exact_mod_cast (Real.cosh_pos (K e)).ne'
  have hP : T 0 * T 1 * T 2 * T 3 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (hT 0) (hT 1)) (hT 2)) (hT 3)
  rw [magnet_sum ring4 (by decide) (by decide) (by decide) (by decide) K, ring4_magnet, value, mul_right_inj' hc]
  constructor
  · intro h
    have h1 : om ^ n * (T 0 * T 1 * T 2 * T 3) = 1 * (T 0 * T 1 * T 2 * T 3) := by
      have h16 : (16 : ℂ) ≠ 0 := by norm_num
      have h2 := mul_left_cancel₀ h16 h
      have h3 := add_left_cancel h2
      rw [one_mul]; exact h3.symm
    have := (om_pow n).mp (mul_right_cancel₀ hP h1)
    omega
  · intro h
    have : 3 ∣ n := by omega
    rw [(om_pow n).mpr this, one_mul]
end Six

/-! ### Any hopping of rank one on any lattice with at most three bonds at a point -/
section AnyHopping
variable {B X : Type} [DecidableEq B] [DecidableEq X] (L : Lattice B X)

/-- the gauge theory with SO(k) and Haar's measure on a given lattice, with mass one and any spinors u at the bond ends -/
noncomputable def Zlattice (hs : L.sites.Nodup) (k : ℕ) (u : B × Bool → ℂ × ℂ) : ℂ :=
  Zgauge L (List.finRange k) 1 (model 1 _ (points_nodup L hs _ (List.nodup_finRange k))) u (haarGauge k)
/-- one free fermion with mass one on the same lattice -/
noncomputable def Zone (hs : L.sites.Nodup) (u : B × Bool → ℂ × ℂ) : ℂ := Zfree L 1 (model 1 _ (points_nodup L hs _ (by simp))) u

/-- three spinors with given determinants -/
theorem spinors_exist {H : Type} [DecidableEq H] (l : List H) (hl : l.Nodup) (h3 : l.length ≤ 3) (w : H → H → ℂ) :
    ∃ f : H → ℂ × ℂ, ∀ ℓ m, [ℓ, m].Sublist l → dt (f ℓ) (f m) = w ℓ m := by
  match l with
  | [] => exact ⟨fun _ => (0, 0), fun ℓ m h => by simp at h⟩
  | [a] => exact ⟨fun _ => (0, 0), fun ℓ m h => by have := h.length_le; simp at this⟩
  | [a, b] =>
    have hab : b ≠ a := by intro e; simp [e] at hl
    refine ⟨fun h => if h = a then (1, 0) else (0, w a b), fun ℓ m h => ?_⟩
    have : ℓ = a ∧ m = b := by simpa using h.eq_of_length (by simp)
    rw [this.1, this.2]; simp [dt, hab]
  | [a, b, c] =>
    have hab : b ≠ a := by intro e; simp [e] at hl
    have hac : c ≠ a := by intro e; simp [e] at hl
    have hbc : c ≠ b := by intro e; simp [e] at hl
    have key : ∃ p q r : ℂ × ℂ, dt p q = w a b ∧ dt p r = w a c ∧ dt q r = w b c := by
      by_cases h1 : w a b = 0
      · by_cases h2 : w a c = 0
        · exact ⟨(0, 0), (1, 0), (0, w b c), by simp [dt, h1], by simp [dt, h2], by simp [dt]⟩
        · exact ⟨(1, 0), (w b c / w a c, 0), (0, w a c), by simp [dt, h1], by simp [dt], by simp [dt, div_mul_cancel₀ _ h2]⟩
      · exact ⟨(1, 0), (0, w a b), (-(w b c / w a b), w a c), by simp [dt], by simp [dt], by simp [dt, mul_div_cancel₀ _ h1]⟩
    obtain ⟨p, q, r, e1, e2, e3⟩ := key
    refine ⟨fun h => if h = a then p else if h = b then q else r, fun ℓ m h => ?_⟩
    rcases pairs h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [hab] using e1
    · simpa [hac, hbc] using e2
    · simpa [hab, hac, hbc] using e3
  | _ :: _ :: _ :: _ :: _ => exfalso; simp only [List.length_cons] at h3; omega

/-- AN ODD NUMBER OF COLOURS: on every lattice with at most three bonds at a point, and for any hopping terms of rank one, the SO(k) gauge theory
    at infinite coupling is one free fermion, whose determinants are the k-th powers of the old ones. -/
theorem odd_colours_are_free (hb : L.bonds.Nodup) (hs : L.sites.Nodup) (h3 : ∀ x ∈ L.sites, (L.inc x).length ≤ 3) (k : ℕ) (hk : k % 2 = 1)
    (u : B × Bool → ℂ × ℂ) :
    ∃ u₁ : B × Bool → ℂ × ℂ, (∀ x ∈ L.sites, ∀ ℓ m, [ℓ, m].Sublist (L.inc x) → det2 u₁ ℓ m = det2 u ℓ m ^ k) ∧ Zlattice L hs k u = Zone L hs u₁ := by
  have loc : ∀ x : X, ∃ f : B × Bool → ℂ × ℂ, x ∈ L.sites → ∀ ℓ m, [ℓ, m].Sublist (L.inc x) → dt (f ℓ) (f m) = det2 u ℓ m ^ k := by
    intro x
    by_cases hx : x ∈ L.sites
    · obtain ⟨f, hf⟩ := spinors_exist (L.inc x) (inc_nodup L hb x hx) (h3 x hx) fun ℓ m => det2 u ℓ m ^ k
      exact ⟨f, fun _ => hf⟩
    · exact ⟨fun _ => (0, 0), fun h => absurd h hx⟩
  choose f hf using loc
  have hu : ∀ x ∈ L.sites, ∀ ℓ m, [ℓ, m].Sublist (L.inc x) → det2 (fun ℓ => f (L.att ℓ) ℓ) ℓ m = det2 u ℓ m ^ k := by
    intro x hx ℓ m h
    have e1 := L.inc_att x hx ℓ (h.subset (by simp))
    have e2 := L.inc_att x hx m (h.subset (by simp))
    show dt (f (L.att ℓ) ℓ) (f (L.att m) m) = _
    rw [e1, e2]; exact hf x hx ℓ m h
  refine ⟨fun ℓ => f (L.att ℓ) ℓ, hu, ?_⟩
  have o : (1 : ℂ) ^ (List.finRange k).length = 1 := one_pow _
  have main := odd_is_free L (List.finRange k) 1 (model 1 _ (points_nodup L hs _ (List.nodup_finRange k))) u (haarGauge k)
    (model (1 ^ (List.finRange k).length) _ (points_nodup L hs _ (by simp))) (fun ℓ => f (L.att ℓ) ℓ) half_free (List.nodup_finRange k) hb
    (by rw [List.length_finRange]; exact hk) (by rw [List.length_finRange]; exact hu)
  have same : ∀ M : ℂ, M = 1 → ∀ h : (points L [()]).Nodup, Zfree L M (model M _ h) (fun ℓ => f (L.att ℓ) ℓ) = Zfree L 1 (model 1 _ h) fun ℓ => f (L.att ℓ) ℓ := by
    intro M hM h; subst hM; rfl
  unfold Zlattice Zone
  rw [main]
  exact same _ o _

/-- numbers at the bond ends whose products are given -/
theorem factors_exist {H : Type} [DecidableEq H] (l : List H) (hl : l.Nodup) (h3 : l.length ≤ 3) (w : H → H → ℂ) (hw : ∀ ℓ m, [ℓ, m].Sublist l → w ℓ m ≠ 0) :
    ∃ g : H → ℂ, ∀ ℓ m, [ℓ, m].Sublist l → w ℓ m = g ℓ * g m := by
  match l with
  | [] => exact ⟨fun _ => 0, fun ℓ m h => by simp at h⟩
  | [a] => exact ⟨fun _ => 0, fun ℓ m h => by have := h.length_le; simp at this⟩
  | [a, b] =>
    have hab : b ≠ a := by intro e; simp [e] at hl
    refine ⟨fun h => if h = a then w a b else 1, fun ℓ m h => ?_⟩
    have : ℓ = a ∧ m = b := by simpa using h.eq_of_length (by simp)
    rw [this.1, this.2]; simp [hab]
  | [a, b, c] =>
    have hab : b ≠ a := by intro e; simp [e] at hl
    have hac : c ≠ a := by intro e; simp [e] at hl
    have hbc : c ≠ b := by intro e; simp [e] at hl
    have h1 : w a b ≠ 0 := hw a b (by simp)
    have h2 : w a c ≠ 0 := hw a c (by simp)
    have h4 : w b c ≠ 0 := hw b c (by simp)
    -- g_a² = w_ab w_ac / w_bc
    let r : ℂ := (w a b * w a c / w b c) ^ (((2 : ℕ) : ℂ)⁻¹)
    have hr : r ^ 2 = w a b * w a c / w b c := Complex.cpow_nat_inv_pow _ two_ne_zero
    have hr0 : r ≠ 0 := by
      intro e; rw [e] at hr
      have : w a b * w a c / w b c ≠ 0 := div_ne_zero (mul_ne_zero h1 h2) h4
      exact this (by rw [← hr]; norm_num)
    refine ⟨fun h => if h = a then r else if h = b then w a b / r else w a c / r, fun ℓ m h => ?_⟩
    rcases pairs h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [hab, mul_div_cancel₀ _ hr0]
    · simp [hac, hbc, mul_div_cancel₀ _ hr0]
    · simp only [hab, hac, hbc, if_false, if_true]
      rw [div_mul_div_comm, ← pow_two, hr]; field_simp
  | _ :: _ :: _ :: _ :: _ => exfalso; simp only [List.length_cons] at h3; omega

/-- AN EVEN NUMBER OF COLOURS: on every lattice with at most three bonds at a point, and for any hopping terms of rank one whose spinors at a point are
    pairwise independent, the SO(k) gauge theory at infinite coupling is an Ising model with some complex weights 1 + t σσ' on the same lattice. -/
theorem even_colours_are_ising (hb : L.bonds.Nodup) (hs : L.sites.Nodup) (h3 : ∀ x ∈ L.sites, (L.inc x).length ≤ 3) (k : ℕ) (hk : k % 2 = 0) (hk0 : 0 < k)
    (u : B × Bool → ℂ × ℂ) (hu : ∀ x ∈ L.sites, ∀ ℓ m, [ℓ, m].Sublist (L.inc x) → det2 u ℓ m ≠ 0) :
    ∃ t : B → ℂ, 2 ^ L.sites.length * Zlattice L hs k u = Zmagnet L t := by
  have loc : ∀ x : X, ∃ g : B × Bool → ℂ, x ∈ L.sites → ∀ ℓ m, [ℓ, m].Sublist (L.inc x) → det2 u ℓ m ^ k = g ℓ * g m := by
    intro x
    by_cases hx : x ∈ L.sites
    · obtain ⟨g, hg⟩ := factors_exist (L.inc x) (inc_nodup L hb x hx) (h3 x hx) (fun ℓ m => det2 u ℓ m ^ k) fun ℓ m h => pow_ne_zero _ (hu x hx ℓ m h)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨fun _ => 0, fun h => absurd h hx⟩
  choose g hg using loc
  have hne : List.finRange k ≠ [] := by intro e; have := congrArg List.length e; simp at this; omega
  have main := twin_general L (List.finRange k) 1 (model 1 _ (points_nodup L hs _ (List.nodup_finRange k))) u (haarGauge k) (fun ℓ => g (L.att ℓ) ℓ)
    half_free (List.nodup_finRange k) hne hb hs (by rw [List.length_finRange]; exact hk) h3
    (by
      intro x hx ℓ m h
      have e1 := L.inc_att x hx ℓ (h.subset (by simp))
      have e2 := L.inc_att x hx m (h.subset (by simp))
      rw [List.length_finRange, e1, e2, hg x hx ℓ m h, one_pow, one_mul])
  refine ⟨fun e => g (L.att (e, false)) (e, false) * g (L.att (e, true)) (e, true), ?_⟩
  unfold Zlattice; rw [main, one_pow, one_pow, one_mul]
end AnyHopping
end Twin
end

#print axioms Twin.detOne_of_det
#print axioms Twin.haarGauge
#print axioms Twin.haar_invariant
#print axioms Twin.ising_is_gauge_theory
#print axioms Twin.ising_partition_function
#print axioms Twin.ising_correlations
#print axioms Twin.ising_one_point_each
#print axioms Twin.cubic_ising_every_even
#print axioms Twin.cubic_ising_is_gauge_theory
#print axioms Twin.ring_needs_six
#print axioms Twin.odd_colours_are_free
#print axioms Twin.even_colours_are_ising
