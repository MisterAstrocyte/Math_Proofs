import Covering
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientGroup

/-
  The crystal on a thread, for Lean 4 with Mathlib (checked with version 4.33.0 of both). 28 December 2026.
  It needs the file Covering.lean, which defines networks, spins, the partition function `Z` and double covers.

  THE THEOREMS   (networks with a spin 1 or -1 on every atom, strengths K ≥ 0 of the bonds, fields h ≥ 0 on the atoms)
    `Magnet.liftF_le`          The partition function of a double cover is at most the square of the partition function, also with fields.
    `Magnet.crystal_double`    If the group of cells G' is mapped onto G two to one, the crystal over G' is a double cover of the crystal over G.
    `Magnet.crystal_tower`     If G' is mapped onto G and has 2^k times as many elements:  Z(G') ≤ Z(G)^(2^k).
    `Magnet.crystal_perCell`   So ln Z / (number of cells) does not grow when one goes to such a cover.
    `Magnet.thread_le`         p are d whole numbers, one of them odd. The box with 2^(j+k) atoms along each of its d sides has at most the free energy
                               per atom of the closed thread with 2^j atoms, in which n is joined to n + p 0, …, n + p (d-1).

  WHAT A READER HAS TO CHECK: the definitions `Net`, `sp`, `Z`, `lift` in Covering.lean, `ZF`, `Plan`, `crystal`, `Zcr`, `simple`, `cubeZ`, `threadZ` here,
  and the statements of these theorems. In small boxes and threads two atoms can be joined by several bonds, or an atom to itself.
  Not in this file: the limits of endless magnets, the error 6K/n, and all numbers.
  There is no `sorry`. The last lines print the axioms: only propext, Classical.choice and Quot.sound. Made with Claude, an AI model by Anthropic.
-/

namespace Magnet
open Finset

section Field
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (a b : E → V)

/-- Signs on the bonds lower the sum over all states, also with fields `H v ≥ 0` on the atoms. -/
theorem signs_lower_field (H : V → ℝ) (hH : ∀ v, 0 ≤ H v) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (η : E → ℤˣ) :
    ∑ σ : V → ℤˣ, (∏ v, Real.exp (H v * sp (σ v))) * ∏ e, Real.exp (J e * (sp (η e) * (sp (σ (a e)) * sp (σ (b e))))) ≤
    ∑ σ : V → ℤˣ, (∏ v, Real.exp (H v * sp (σ v))) * ∏ e, Real.exp (J e * (sp (σ (a e)) * sp (σ (b e)))) := by
  have key : ∀ F : (V → ℤˣ) → ℝ, ∑ σ : V → ℤˣ, (∏ v, Real.exp (H v * sp (σ v))) * F σ =
      ∑ t ∈ (Finset.univ : Finset V).powerset, (∏ v ∈ t, Real.cosh (H v)) * (∏ v ∈ univ \ t, Real.sinh (H v)) *
        ∑ σ : V → ℤˣ, (∏ v ∈ univ \ t, sp (σ v)) * F σ := by
    intro F
    have h1 : ∀ σ : V → ℤˣ, (∏ v, Real.exp (H v * sp (σ v))) * F σ =
        ∑ t ∈ (Finset.univ : Finset V).powerset, (∏ v ∈ t, Real.cosh (H v)) * (∏ v ∈ univ \ t, Real.sinh (H v)) *
          ((∏ v ∈ univ \ t, sp (σ v)) * F σ) := by
      intro σ
      rw [Finset.prod_congr rfl fun v _ => exp_sign (H v) (sp (σ v)) (sp_cases _), Finset.prod_add, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.prod_mul_distrib]
      ring
    rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
  rw [key, key]
  refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Finset.prod_nonneg fun v _ => (Real.cosh_pos _).le)
    (Finset.prod_nonneg fun v _ => sinh_nonneg (hH v)))
  exact signs_lower_char a b (fun σ => ∏ v ∈ univ \ t, sp (σ v))
    (fun σ ρ => by rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun v _ => by simp) J hJ η
end Field

/-- the partition function with strengths `K e` of the bonds and fields `h v` on the atoms -/
noncomputable def ZF (N : Net) (K : N.E → ℝ) (h : N.V → ℝ) : ℝ :=
  ∑ σ : N.V → ℤˣ, (∏ v, Real.exp (h v * sp (σ v))) * ∏ e, Real.exp (K e * (sp (σ (N.a e)) * sp (σ (N.b e))))

theorem ZF_pos (N : Net) (K : N.E → ℝ) (h : N.V → ℝ) : 0 < ZF N K h :=
  Finset.sum_pos (fun _ _ => mul_pos (Finset.prod_pos fun _ _ => Real.exp_pos _) (Finset.prod_pos fun _ _ => Real.exp_pos _)) Finset.univ_nonempty

theorem ZF_zero (N : Net) (K : N.E → ℝ) : ZF N K 0 = Z N K := by simp [ZF, Z]

theorem ZF_lift (N : Net) (ε : N.E → ℤˣ) (K : N.E → ℝ) (h : N.V → ℝ) : ZF (lift N ε) (fun e => K e.1) (fun v => h v.1) =
    ∑ α : N.V → ℤˣ, ∑ σ : N.V → ℤˣ, (∏ v, Real.exp (h v * (1 + sp (α v)) * sp (σ v))) *
      ∏ e, Real.exp (K e * (1 + sp (α (N.a e)) * sp (α (N.b e))) *
      (sp (if ε e = 1 then 1 else α (N.a e)) * (sp (σ (N.a e)) * sp (σ (N.b e))))) := by
  rw [← Fintype.sum_prod_type']
  refine (Equiv.sum_comp (sheets N.V) (fun g : N.V × ℤˣ → ℤˣ => (∏ v : N.V × ℤˣ, Real.exp (h v.1 * sp (g v))) *
    ∏ e : N.E × ℤˣ, Real.exp (K e.1 * (sp (g (N.a e.1, e.2)) * sp (g (N.b e.1, ε e.1 * e.2)))))).symm.trans ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  · rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [prod_units, ← Real.exp_add]
    congr 1
    simp [sheets]
    ring
  · rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [prod_units, ← Real.exp_add]
    congr 1
    exact bond (K e) (ε e) (p.1 (N.a e)) (p.1 (N.b e)) (p.2 (N.a e)) (p.2 (N.b e))

theorem ZF_sq (N : Net) (K : N.E → ℝ) (h : N.V → ℝ) : ZF N K h ^ 2 =
    ∑ α : N.V → ℤˣ, ∑ σ : N.V → ℤˣ, (∏ v, Real.exp (h v * (1 + sp (α v)) * sp (σ v))) *
      ∏ e, Real.exp (K e * (1 + sp (α (N.a e)) * sp (α (N.b e))) * (sp (σ (N.a e)) * sp (σ (N.b e)))) := by
  unfold ZF
  rw [sq, Finset.sum_mul_sum, Finset.sum_comm (s := (Finset.univ : Finset (N.V → ℤˣ))) (t := (Finset.univ : Finset (N.V → ℤˣ)))
    (f := fun α σ => (∏ v, Real.exp (h v * (1 + sp (α v)) * sp (σ v))) *
      ∏ e, Real.exp (K e * (1 + sp (α (N.a e)) * sp (α (N.b e))) * (sp (σ (N.a e)) * sp (σ (N.b e)))))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulRight σ)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [← Real.exp_add]
    congr 1
    simp only [Equiv.coe_mulRight, Pi.mul_apply, sp_mul]
    ring
  · refine Finset.prod_congr rfl fun e _ => ?_
    rw [← Real.exp_add]
    congr 1
    simp only [Equiv.coe_mulRight, Pi.mul_apply, sp_mul]
    ring

/-- **A double cover, with fields:** its partition function is at most the square of the partition function. -/
theorem liftF_le (N : Net) (ε : N.E → ℤˣ) (K : N.E → ℝ) (hK : ∀ e, 0 ≤ K e) (h : N.V → ℝ) (hh : ∀ v, 0 ≤ h v) :
    ZF (lift N ε) (fun e => K e.1) (fun v => h v.1) ≤ ZF N K h ^ 2 := by
  rw [ZF_lift, ZF_sq]
  refine Finset.sum_le_sum fun α _ => signs_lower_field N.a N.b _ (fun v => mul_nonneg (hh v) ?_) _ (fun e => mul_nonneg (hK e) ?_) _
  · rcases sp_cases (α v) with h | h <;> rw [h] <;> norm_num
  · rw [← sp_mul]
    rcases sp_cases (α (N.a e) * α (N.b e)) with h | h <;> rw [h] <;> norm_num

theorem ZF_iso {N M : Net} (i : Iso N M) (K : M.E → ℝ) (h : M.V → ℝ) : ZF N (fun e => K (i.eE e)) (fun v => h (i.eV v)) = ZF M K h := by
  unfold ZF
  rw [← Equiv.sum_comp (Equiv.arrowCongr i.eV (Equiv.refl ℤˣ))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  · rw [← Equiv.prod_comp i.eV]
    exact Finset.prod_congr rfl fun v _ => by simp
  · rw [← Equiv.prod_comp i.eE]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp [← i.ha, ← i.hb]

/-! ### Crystals -/
/-- The plan of a crystal: `A` kinds of atoms, `B` kinds of bonds. A bond of the kind `e` goes from an atom of the kind `s e` in a cell to an atom of the kind `t e`. -/
structure Plan where
  A : Type
  B : Type
  [fA : Fintype A]
  [dA : DecidableEq A]
  [fB : Fintype B]
  [dB : DecidableEq B]
  s : B → A
  t : B → A
attribute [instance] Plan.fA Plan.dA Plan.fB Plan.dB

/-- The crystal with the plan `P` whose cells are the elements of a finite commutative group `G`: a bond of the kind `e` leads from the cell `x` to the cell `x + g e`. -/
def crystal (P : Plan) (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (g : P.B → G) : Net where
  V := G × P.A
  E := G × P.B
  a := fun e => (e.1, P.s e.2)
  b := fun e => (e.1 + g e.2, P.t e.2)

/-- its partition function: strength `K e` for the bonds of the kind `e`, field `h a` on the atoms of the kind `a` -/
noncomputable def Zcr (P : Plan) (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (g : P.B → G) (K : P.B → ℝ) (h : P.A → ℝ) : ℝ :=
  ZF (crystal P G g) (fun e => K e.2) (fun v => h v.2)

section Cover
variable (P : Plan) {G' G : Type} [AddCommGroup G'] [Fintype G'] [DecidableEq G'] [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- If `G'` is mapped onto `G` two to one, the crystal over `G'` is a double cover of the crystal over `G`. -/
theorem crystal_double (π : G' →+ G) (hπ : Function.Surjective π) (τ : G') (hτ0 : τ ≠ 0) (hker : ∀ x, π x = 0 ↔ x = 0 ∨ x = τ)
    (g : P.B → G') (K : P.B → ℝ) (hK : ∀ e, 0 ≤ K e) (h : P.A → ℝ) (hh : ∀ a, 0 ≤ h a) :
    Zcr P G' g K h ≤ Zcr P G (fun e => π (g e)) K h ^ 2 := by
  classical
  have hπτ : π τ = 0 := (hker τ).2 (Or.inr rfl)
  have hττ : τ + τ = 0 := by
    rcases (hker (τ + τ)).1 (by rw [map_add, hπτ, add_zero]) with h | h
    · exact h
    · exact absurd (by simpa using h) hτ0
  let s : G → G' := Function.surjInv hπ
  have hs : ∀ x, π (s x) = x := Function.surjInv_eq hπ
  let sg : G' → ℤˣ := fun y => if y = s (π y) then 1 else -1
  have two : ∀ y, y = s (π y) ∨ y = s (π y) + τ := by
    intro y
    rcases (hker (y - s (π y))).1 (by rw [map_sub, hs, sub_self]) with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (by rw [← h]; abel)
  have sgτ : ∀ z, sg (z + τ) = - sg z := by
    intro z
    have e : π (z + τ) = π z := by rw [map_add, hπτ, add_zero]
    simp only [sg, e]
    rcases two z with h | h
    · rw [if_pos h, if_neg]
      intro h2
      rw [← h] at h2
      exact hτ0 (by simpa using h2)
    · have h1 : ¬ z = s (π z) := fun h2 => hτ0 (by rw [← h2] at h; simpa using h.symm)
      rw [if_neg h1, neg_neg, if_pos]
      nth_rewrite 1 [h]
      rw [add_assoc, hττ, add_zero]
  have sgs : ∀ x, sg (s x) = 1 := fun x => by simp [sg, hs]
  let eG : G' ≃ G × ℤˣ :=
    { toFun := fun y => (π y, sg y)
      invFun := fun p => if p.2 = 1 then s p.1 else s p.1 + τ
      left_inv := by
        intro y
        rcases two y with h | h
        · have : sg y = 1 := if_pos h
          simp only [this, if_true]; exact h.symm
        · have : sg y = -1 := by nth_rewrite 1 [h]; rw [sgτ, sgs]
          simp only [this]; rw [if_neg (by decide)]; exact h.symm
      right_inv := by
        rintro ⟨x, u⟩
        rcases Int.units_eq_one_or u with h | h <;> subst h
        · simp [hs, sgs]
        · simp only [if_neg (show ¬ (-1 : ℤˣ) = 1 by decide)]
          rw [sgτ, sgs, map_add, hπτ, add_zero, hs] }
  let ε : G × P.B → ℤˣ := fun e => sg (s e.1 + g e.2)
  have hstep : ∀ y e, sg (y + g e) = ε (π y, e) * sg y := by
    intro y e
    rcases two y with h | h
    · have h1 : sg y = 1 := if_pos h
      simp only [ε, h1, mul_one, ← h]
    · have h1 : sg y = -1 := by nth_rewrite 1 [h]; rw [sgτ, sgs]
      rw [h1, mul_neg_one]
      show sg (y + g e) = - sg (s (π y) + g e)
      rw [← sgτ]
      congr 1
      nth_rewrite 1 [h]
      abel
  let i : Iso (crystal P G' g) (lift (crystal P G fun e => π (g e)) ε) :=
    { eV := (eG.prodCongr (Equiv.refl P.A)).trans ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl G).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm))
      eE := (eG.prodCongr (Equiv.refl P.B)).trans ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl G).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm))
      ha := fun e => rfl
      hb := by
        rintro ⟨y, e⟩
        show ((π (y + g e), P.t e), sg (y + g e)) = ((π y + π (g e), P.t e), ε (π y, e) * sg y)
        rw [map_add, hstep] }
  have := ZF_iso i (fun e => K e.1.2) (fun v => h v.1.2)
  unfold Zcr
  exact this.trans_le (liftF_le (crystal P G fun e => π (g e)) ε (fun e => K e.2) (fun e => hK _) (fun v => h v.2) fun v => hh _)
end Cover

/-! ### Many double covers, one after the other -/
theorem Zcr_pos (P : Plan) (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (g : P.B → G) (K : P.B → ℝ) (h : P.A → ℝ) : 0 < Zcr P G g K h := ZF_pos _ _ _

theorem crystal_iso (P : Plan) {G' G : Type} [AddCommGroup G'] [Fintype G'] [DecidableEq G'] [AddCommGroup G] [Fintype G] [DecidableEq G]
    (π : G' ≃+ G) (g : P.B → G') (K : P.B → ℝ) (h : P.A → ℝ) : Zcr P G' g K h = Zcr P G (fun e => π (g e)) K h := by
  let i : Iso (crystal P G' g) (crystal P G fun e => π (g e)) :=
    { eV := π.toEquiv.prodCongr (Equiv.refl P.A)
      eE := π.toEquiv.prodCongr (Equiv.refl P.B)
      ha := fun e => rfl
      hb := by
        rintro ⟨y, e⟩
        show (π (y + g e), P.t e) = (π y + π (g e), P.t e)
        rw [map_add] }
  exact ZF_iso i (fun e => K e.2) (fun v => h v.2)

/-- **The cover theorem for crystals.** If `G'` is mapped onto `G` and has `2^k` times as many elements, then
the partition function over `G'` is at most the `2^k`-th power of the one over `G`. -/
theorem crystal_tower (P : Plan) (K : P.B → ℝ) (hK : ∀ e, 0 ≤ K e) (h : P.A → ℝ) (hh : ∀ a, 0 ≤ h a) (k : ℕ) :
    ∀ (G' G : Type) [AddCommGroup G'] [Fintype G'] [DecidableEq G'] [AddCommGroup G] [Fintype G] [DecidableEq G]
      (π : G' →+ G) (_ : Function.Surjective π) (_ : Fintype.card G' = 2 ^ k * Fintype.card G) (g : P.B → G'),
      Zcr P G' g K h ≤ Zcr P G (fun e => π (g e)) K h ^ 2 ^ k := by
  induction k with
  | zero =>
    intro G' G _ _ _ _ _ _ π hπ hc g
    have hb : Function.Bijective π := (Fintype.bijective_iff_surjective_and_card π).2 ⟨hπ, by simpa using hc⟩
    rw [pow_zero, pow_one]
    exact (crystal_iso P (AddEquiv.ofBijective π hb) g K h).le
  | succ k ih =>
    intro G' G _ _ _ _ _ _ π hπ hc g
    classical
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    -- an element of order two in the kernel
    have hcard : Nat.card G' = Nat.card G * Nat.card π.ker := by
      rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup π.ker]
      congr 1
      exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hπ).toEquiv
    have hker : Nat.card π.ker = 2 ^ (k + 1) := by
      have hG : 0 < Nat.card G := Nat.card_pos
      rw [Nat.card_eq_fintype_card, hc, ← Nat.card_eq_fintype_card, mul_comm] at hcard
      exact (Nat.eq_of_mul_eq_mul_left hG hcard).symm
    obtain ⟨⟨τ, hτ⟩, hord⟩ := exists_prime_addOrderOf_dvd_card' (G := π.ker) 2 (by rw [hker]; exact dvd_pow_self 2 (Nat.succ_ne_zero k))
    have hτ2 : addOrderOf τ = 2 := by rw [← hord]; exact (AddSubgroup.addOrderOf_mk τ hτ).symm
    have hτ0 : τ ≠ 0 := by
      intro h0
      rw [h0, addOrderOf_zero] at hτ2
      exact absurd hτ2 (by norm_num)
    have hττ : 2 • τ = 0 := by rw [← hτ2]; exact addOrderOf_nsmul_eq_zero τ
    let H : AddSubgroup G' := AddSubgroup.zmultiples τ
    have hH : ∀ x, x ∈ H ↔ x = 0 ∨ x = τ := by
      intro x
      constructor
      · intro hx
        obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
        rcases Int.even_or_odd' n with ⟨m, h | h⟩
        · left; rw [h, mul_comm, mul_zsmul, show (2 : ℤ) • τ = 0 by exact_mod_cast hττ, zsmul_zero]
        · right; rw [h, add_zsmul, one_zsmul, mul_comm, mul_zsmul, show (2 : ℤ) • τ = 0 by exact_mod_cast hττ, zsmul_zero, zero_add]
      · rintro (h | h)
        · rw [h]; exact H.zero_mem
        · rw [h]; exact AddSubgroup.mem_zmultiples τ
    let Q := G' ⧸ H
    have : Fintype Q := Fintype.ofFinite Q
    let q : G' →+ Q := QuotientAddGroup.mk' H
    have hq : Function.Surjective q := QuotientAddGroup.mk'_surjective H
    have hqk : ∀ x, q x = 0 ↔ x = 0 ∨ x = τ := fun x => by rw [← hH]; exact QuotientAddGroup.eq_zero_iff x
    have hle : ∀ x ∈ H, π x = 0 := by
      intro x hx
      rcases (hH x).1 hx with h | h
      · rw [h, map_zero]
      · rw [h]; exact hτ
    let ρ : Q →+ G := QuotientAddGroup.lift H π hle
    have hρ : ∀ x, ρ (q x) = π x := fun x => rfl
    have hρs : Function.Surjective ρ := fun y => by obtain ⟨x, hx⟩ := hπ y; exact ⟨q x, by rw [hρ, hx]⟩
    have hQ : Fintype.card Q = 2 ^ k * Fintype.card G := by
      have h1 : Nat.card G' = Nat.card Q * Nat.card H := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
      have h2 : Nat.card H = 2 := by rw [show Nat.card H = addOrderOf τ from Nat.card_zmultiples τ, hτ2]
      rw [h2, Nat.card_eq_fintype_card, hc, Nat.card_eq_fintype_card] at h1
      have : Fintype.card Q * 2 = (2 ^ k * Fintype.card G) * 2 := by rw [← h1]; ring
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) this
    have s1 := crystal_double P q hq τ hτ0 hqk g K hK h hh
    have s2 := ih Q G ρ hρs hQ (fun e => q (g e))
    calc Zcr P G' g K h ≤ Zcr P Q (fun e => q (g e)) K h ^ 2 := s1
      _ ≤ (Zcr P G (fun e => ρ (q (g e))) K h ^ 2 ^ k) ^ 2 := pow_le_pow_left₀ (Zcr_pos _ _ _ _ _).le s2 2
      _ = Zcr P G (fun e => π (g e)) K h ^ 2 ^ (k + 1) := by rw [← pow_mul, ← pow_succ]; rfl

/-- The same for the free energy per cell, `ln Z / (number of cells)`: it does not grow when one goes to a cover. -/
theorem crystal_perCell (P : Plan) (K : P.B → ℝ) (hK : ∀ e, 0 ≤ K e) (h : P.A → ℝ) (hh : ∀ a, 0 ≤ h a) (k : ℕ)
    (G' G : Type) [AddCommGroup G'] [Fintype G'] [DecidableEq G'] [AddCommGroup G] [Fintype G] [DecidableEq G]
    (π : G' →+ G) (hπ : Function.Surjective π) (hc : Fintype.card G' = 2 ^ k * Fintype.card G) (g : P.B → G') :
    Real.log (Zcr P G' g K h) / Fintype.card G' ≤ Real.log (Zcr P G (fun e => π (g e)) K h) / Fintype.card G := by
  have h1 := Real.log_le_log (Zcr_pos P G' g K h) (crystal_tower P K hK h hh k G' G π hπ hc g)
  rw [Real.log_pow] at h1
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  rw [hc]
  push_cast at h1 ⊢
  rw [div_le_div_iff₀ (mul_pos h2 hG) hG]
  calc Real.log (Zcr P G' g K h) * Fintype.card G ≤ (2 ^ k * Real.log (Zcr P G (fun e => π (g e)) K h)) * Fintype.card G :=
        mul_le_mul_of_nonneg_right h1 hG.le
    _ = Real.log (Zcr P G (fun e => π (g e)) K h) * (2 ^ k * Fintype.card G) := by ring

/-! ### The thread -/
/-- one kind of atoms, `d` kinds of bonds -/
def simple (d : ℕ) : Plan where
  A := Unit
  B := Fin d
  s := fun _ => ()
  t := fun _ => ()

/-- the periodic box with `M` atoms along each of the `d` directions: `x` is joined to `x + (0,…,1,…,0)` -/
noncomputable def cubeZ (d M : ℕ) [NeZero M] (K : ℝ) : ℝ := Zcr (simple d) (Fin d → ZMod M) (fun i => Pi.single i (1 : ZMod M)) (fun _ => K) 0

/-- the closed thread with `N` atoms: `n` is joined to `n + p 0`, …, `n + p (d-1)`, counted modulo `N` -/
noncomputable def threadZ (N : ℕ) [NeZero N] {d : ℕ} (p : Fin d → ℕ) (K : ℝ) : ℝ := Zcr (simple d) (ZMod N) (fun i => (p i : ZMod N)) (fun _ => K) 0

/-- the projection of the box onto the thread, `x ↦ p 0 * x 0 + … + p (d-1) * x (d-1)` -/
def wind {d N M : ℕ} (h : N ∣ M) (p : Fin d → ℕ) : (Fin d → ZMod M) →+ ZMod N where
  toFun x := ∑ i, (p i : ZMod N) * ZMod.castHom h (ZMod N) (x i)
  map_zero' := by simp
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, map_add, mul_add]

/-- **The thread.** `p` are `d` whole numbers, one of them odd. The free energy per atom of the box with `2^(j+k)` atoms along each side
is at most the free energy per atom of the closed thread with `2^j` atoms. -/
theorem thread_le {d : ℕ} (p : Fin d → ℕ) (i₀ : Fin d) (hp : Odd (p i₀)) (j k : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    Real.log (cubeZ d (2 ^ (j + k)) K) / ((2 : ℝ) ^ (j + k)) ^ d ≤ Real.log (threadZ (2 ^ j) p K) / 2 ^ j := by
  have hdvd : 2 ^ j ∣ 2 ^ (j + k) := pow_dvd_pow 2 (Nat.le_add_right j k)
  have hsurj : Function.Surjective (wind hdvd p) := by
    intro y
    have hu : IsUnit ((p i₀ : ℕ) : ZMod (2 ^ j)) := by
      rw [ZMod.isUnit_iff_coprime]
      exact (Nat.Coprime.pow_right j (Nat.coprime_two_right.2 hp))
    obtain ⟨u, hu⟩ := hu
    obtain ⟨z, hz⟩ := ZMod.castHom_surjective hdvd ((↑u⁻¹ : ZMod (2 ^ j)) * y)
    refine ⟨Pi.single i₀ z, ?_⟩
    show ∑ i, (p i : ZMod (2 ^ j)) * ZMod.castHom hdvd (ZMod (2 ^ j)) ((Pi.single i₀ z : Fin d → ZMod (2 ^ (j + k))) i) = y
    rw [Finset.sum_eq_single i₀]
    · rw [Pi.single_eq_same, hz, ← hu, ← mul_assoc, Units.mul_inv, one_mul]
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi, map_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hd : 1 ≤ d := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) i₀.2)
  have hexp : j ≤ (j + k) * d := le_trans (Nat.le_add_right j k) (Nat.le_mul_of_pos_right _ hd)
  have hcard : Fintype.card (Fin d → ZMod (2 ^ (j + k))) = 2 ^ ((j + k) * d - j) * Fintype.card (ZMod (2 ^ j)) := by
    rw [Fintype.card_fun, ZMod.card, ZMod.card, Fintype.card_fin, ← pow_mul, ← pow_add, Nat.sub_add_cancel hexp]
  have := crystal_perCell (simple d) (fun _ => K) (fun _ => hK) 0 (fun _ => le_refl _) ((j + k) * d - j)
    (Fin d → ZMod (2 ^ (j + k))) (ZMod (2 ^ j)) (wind hdvd p) hsurj hcard (fun i => Pi.single i 1)
  have hw : ∀ i : Fin d, wind hdvd p (Pi.single i 1) = (p i : ZMod (2 ^ j)) := by
    intro i
    show ∑ i', (p i' : ZMod (2 ^ j)) * ZMod.castHom hdvd (ZMod (2 ^ j)) ((Pi.single i 1 : Fin d → ZMod (2 ^ (j + k))) i') = _
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, map_one, mul_one]
    · intro i' _ hi
      rw [Pi.single_eq_of_ne hi, map_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have e1 : (Fintype.card (Fin d → ZMod (2 ^ (j + k))) : ℝ) = ((2 : ℝ) ^ (j + k)) ^ d := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; rfl
  have e2 : (Fintype.card (ZMod (2 ^ j)) : ℝ) = 2 ^ j := by rw [ZMod.card]; push_cast; rfl
  rw [e1, e2] at this
  unfold cubeZ threadZ
  have h3 : (fun i : Fin d => wind hdvd p ((fun i => Pi.single i 1 : Fin d → (Fin d → ZMod (2 ^ (j + k)))) i)) = fun i => (p i : ZMod (2 ^ j)) := funext hw
  have h4 : (fun e : (simple d).B => wind hdvd p ((fun i : Fin d => Pi.single i 1 : Fin d → (Fin d → ZMod (2 ^ (j + k)))) e)) = fun i : Fin d => (p i : ZMod (2 ^ j)) := h3
  rw [h4] at this
  exact this

end Magnet
#print axioms Magnet.liftF_le
#print axioms Magnet.crystal_double
#print axioms Magnet.crystal_tower
#print axioms Magnet.crystal_perCell
#print axioms Magnet.thread_le
