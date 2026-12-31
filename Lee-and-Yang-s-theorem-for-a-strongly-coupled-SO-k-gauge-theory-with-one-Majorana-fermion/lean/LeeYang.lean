import TwinHaar

/-
  Lee and Yang's theorem for the magnet and for its twin, the SO(k) gauge theory at infinite coupling. For Lean 4 with Mathlib (checked with version 4.33.0
  of both). 27 December 2026. Twin.lean and TwinHaar.lean have to be compiled before.

  THE THEOREMS
    `Twin.lee_yang`         The magnet on any finite network with couplings T = tanh K between 0 and 1, in a complex field H with t = tanh H:
                            where the sum over all spins vanishes, the real part of t is zero. So all zeros lie at a purely imaginary field.
                            This is the theorem of Lee and Yang (1952). The proof uses Asano's contraction (1970).
    `Twin.twin_in_field`    A field is one more atom, joined to every other atom. The gauge theory on that network, with any complex hopping κ to the
                            extra atom, is the magnet in the field with tanh H = (-3κ²)^(k/2).
    `Twin.gauge_lee_yang`   So the zeros of the gauge theory as a function of κ all have κ^(2k) real and negative. They lie on 2k rays from the
                            origin, at the angles (2j+1)π/(2k). This holds for every finite network with couplings K ≥ 0 and every even k ≥ 2.
    `Twin.gauge_real`       In particular the partition function is not zero at any real κ.

  There is no `sorry`. The last lines print the axioms: only propext, Classical.choice and Quot.sound.
  What a reader has to check: the definitions `inField` and `Zfield` below, and the definitions of the gauge theory that are listed at the top of
  TwinHaar.lean. Made with Claude, an AI model by Anthropic.
-/
namespace Twin

/-- Asano's contraction: keep only the terms in which both variables are absent or both are present -/
theorem asano (a b c d : ℂ) (h : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → a + b * z + c * w + d * (z * w) ≠ 0) (z : ℂ) (hz : ‖z‖ < 1) : a + d * z ≠ 0 := by
  intro h0
  have ha : a ≠ 0 := by
    intro e; exact h 0 0 (by simp) (by simp) (by rw [e]; ring)
  have hd : d ≠ 0 := by
    intro e; rw [e, zero_mul, add_zero] at h0; exact ha h0
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r ^ 2 = (b + c) ^ 2 - 4 * d * a := ⟨_, Complex.cpow_nat_inv_pow _ (by norm_num)⟩
  have root : ∀ u : ℂ, d * u ^ 2 + (b + c) * u + a = 0 → 1 ≤ ‖u‖ := by
    intro u hu
    by_contra hlt
    exact h u u (not_le.mp hlt) (not_le.mp hlt) (by linear_combination hu)
  have h2d : (2 * d : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hd
  have hu := root ((-(b + c) + r) / (2 * d)) (by field_simp; linear_combination hr)
  have hv := root ((-(b + c) - r) / (2 * d)) (by field_simp; linear_combination hr)
  have huv : ((-(b + c) + r) / (2 * d)) * ((-(b + c) - r) / (2 * d)) = a / d := by field_simp; linear_combination -hr
  have h1 : 1 ≤ ‖a / d‖ := by rw [← huv, norm_mul]; exact one_le_mul_of_one_le_of_one_le hu hv
  have h2 : z = -(a / d) := by field_simp; linear_combination h0
  rw [h2, norm_neg] at hz
  exact absurd hz (not_lt.mpr h1)

/-- the polynomial of one bond has no zero with both variables inside the unit circle -/
theorem edge (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (w w' : ℂ) (hw : ‖w‖ < 1) (hw' : ‖w'‖ < 1) : 1 + τ * w' + (τ + w') * w ≠ 0 := by
  intro h
  have e : (1 + τ * w' : ℂ) = -((τ + w') * w) := by linear_combination h
  have n0 : ‖(τ * w' : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    calc τ * ‖w'‖ ≤ 1 * ‖w'‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hw'
  have n2 : 0 < ‖(1 + τ * w' : ℂ)‖ := by
    rw [norm_pos_iff]; intro e0
    have : (τ * w' : ℂ) = -1 := by linear_combination e0
    rw [this, norm_neg, norm_one] at n0; exact lt_irrefl _ n0
  have hs : ‖w'‖ ^ 2 = w'.re ^ 2 + w'.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hs1 : w'.re ^ 2 + w'.im ^ 2 < 1 := by rw [← hs]; nlinarith [norm_nonneg w']
  have n1 : ‖(τ + w' : ℂ)‖ ≤ ‖(1 + τ * w' : ℂ)‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
    have : 0 ≤ (1 - τ ^ 2) * (1 - (w'.re ^ 2 + w'.im ^ 2)) := mul_nonneg (by nlinarith) (by linarith)
    nlinarith
  have := congrArg norm e
  rw [norm_neg, norm_mul] at this
  have h3 : ‖(τ + w' : ℂ)‖ * ‖w‖ ≤ ‖(1 + τ * w' : ℂ)‖ * ‖w‖ := mul_le_mul_of_nonneg_right n1 (norm_nonneg _)
  nlinarith

/-- a bond between two atoms: weight 1 for equal, τ for unequal spins -/
theorem four (A B C D : ℂ) (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (h : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → A + B * x + C * y + D * (x * y) ≠ 0)
    (x y : ℂ) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : A + τ * B * x + τ * C * y + D * (x * y) ≠ 0 := by
  have s1 : ∀ y w' : ℂ, ‖y‖ < 1 → ‖w'‖ < 1 → (A + C * y) * (1 + τ * w') + (B + D * y) * (τ + w') * x ≠ 0 := by
    intro y w' hy hw'
    refine asano ((A + C * y) * (1 + τ * w')) ((B + D * y) * (1 + τ * w')) ((A + C * y) * (τ + w')) ((B + D * y) * (τ + w')) ?_ x hx
    intro x w hx hw e
    exact mul_ne_zero (h x y hx hy) (edge τ h0 h1 w w' hw hw') (by linear_combination e)
  have s2 := asano (A + τ * B * x) (C + τ * D * x) (τ * A + B * x) (τ * C + D * x)
    (fun y w' hy hw' e => s1 y w' hy hw' (by linear_combination e)) y hy
  intro e; exact s2 (by linear_combination e)

section Graph
variable {V : Type} [Fintype V] [DecidableEq V]

/-- the variable of an atom counts only if its spin is -1 -/
noncomputable def fac (x : ℂ) (s : ℤˣ) : ℂ := if s = 1 then 1 else x
noncomputable def Pol (c : (V → ℤˣ) → ℂ) (z : V → ℂ) : ℂ := ∑ σ : V → ℤˣ, c σ * ∏ v, fac (z v) (σ v)
/-- no zero when all variables lie inside the unit circle -/
def Good (c : (V → ℤˣ) → ℂ) : Prop := ∀ z : V → ℂ, (∀ v, ‖z v‖ < 1) → Pol c z ≠ 0

theorem good_one : Good (fun _ : V → ℤˣ => (1 : ℂ)) := by
  intro z hz
  have e : Pol (fun _ : V → ℤˣ => (1 : ℂ)) z = ∏ v, (1 + z v) := by
    unfold Pol
    have := Finset.prod_univ_sum (fun _ : V => (Finset.univ : Finset ℤˣ)) (fun v s => fac (z v) s)
    rw [Fintype.piFinset_univ] at this
    simp only [one_mul]
    rw [← this]
    refine Finset.prod_congr rfl fun v _ => ?_
    have hu : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
    rw [hu, Finset.sum_pair (by decide)]
    simp [fac]
  rw [e, Finset.prod_ne_zero_iff]
  intro v _ h0
  have h1 : z v = -1 := by linear_combination h0
  have h2 := hz v
  rw [h1, norm_neg, norm_one] at h2; exact lt_irrefl _ h2

/-- what is left of the product when the atoms a and b are taken out -/
noncomputable def rest (a b : V) (z : V → ℂ) (σ : V → ℤˣ) : ℂ := ∏ v ∈ (Finset.univ.erase a).erase b, fac (z v) (σ v)
noncomputable def part (c : (V → ℤˣ) → ℂ) (a b : V) (z : V → ℂ) (p q : ℤˣ) : ℂ := ∑ σ : V → ℤˣ, if σ a = p ∧ σ b = q then c σ * rest a b z σ else 0

theorem split (c : (V → ℤˣ) → ℂ) (a b : V) (hab : a ≠ b) (z z' : V → ℂ) (hz : ∀ v, v ≠ a → v ≠ b → z' v = z v) (m : ℤˣ → ℤˣ → ℂ) :
    Pol (fun σ => c σ * m (σ a) (σ b)) z' = m 1 1 * part c a b z 1 1 + m (-1) 1 * part c a b z (-1) 1 * z' a
      + m 1 (-1) * part c a b z 1 (-1) * z' b + m (-1) (-1) * part c a b z (-1) (-1) * (z' a * z' b) := by
  unfold Pol part
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h1 : ∏ v, fac (z' v) (σ v) = fac (z' a) (σ a) * (fac (z' b) (σ b) * rest a b z σ) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun v => fac (z' v) (σ v)) (Finset.mem_univ a),
      ← Finset.mul_prod_erase (Finset.univ.erase a) (fun v => fac (z' v) (σ v)) (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
    congr 2
    refine Finset.prod_congr rfl fun v hv => ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hv
    rw [hz v hv.2.1 hv.1]
  rw [h1]
  rcases Int.units_eq_one_or (σ a) with ha | ha <;> rcases Int.units_eq_one_or (σ b) with hb | hb <;> simp [ha, hb, fac] <;> ring

/-- one more bond keeps the zeros out -/
theorem good_bond (c : (V → ℤˣ) → ℂ) (hc : Good c) (a b : V) (T : ℝ) (h0 : 0 ≤ T) (h1 : T ≤ 1) :
    Good (fun σ => c σ * (1 + (T : ℂ) * (spin σ a * spin σ b))) := by
  have hT : (1 + T : ℝ) ≠ 0 := by positivity
  have hTc : (1 + T : ℂ) ≠ 0 := by exact_mod_cast hT
  by_cases hab : a = b
  · -- a bond from an atom to itself: a constant factor
    subst hab
    intro z hz h
    refine hc z hz ?_
    have : Pol (fun σ => c σ * (1 + (T : ℂ) * (spin σ a * spin σ a))) z = (1 + T : ℂ) * Pol c z := by
      unfold Pol; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      show c σ * (1 + (T : ℂ) * (spin σ a * spin σ a)) * _ = _
      rcases spin_cases σ a with h | h <;> rw [h] <;> ring
    rw [this] at h
    exact (mul_eq_zero.mp h).resolve_left hTc
  intro z hz
  set τ : ℝ := (1 - T) / (1 + T) with hτ
  have t0 : 0 ≤ τ := div_nonneg (by linarith) (by linarith)
  have t1 : τ ≤ 1 := by rw [hτ, div_le_one (by linarith)]; linarith
  have key := four (part c a b z 1 1) (part c a b z (-1) 1) (part c a b z 1 (-1)) (part c a b z (-1) (-1)) τ t0 t1
    (by
      intro x y hx hy h
      let z' : V → ℂ := Function.update (Function.update z a x) b y
      have e := split c a b hab z z' (fun v hva hvb => by simp [z', Function.update_of_ne hvb, Function.update_of_ne hva]) (fun _ _ => 1)
      have za : z' a = x := by simp [z', Function.update_of_ne hab]
      have zb : z' b = y := by simp [z']
      rw [za, zb] at e
      refine hc z' ?_ ?_
      · intro v
        by_cases hvb : v = b
        · subst hvb; rw [zb]; exact hy
        by_cases hva : v = a
        · subst hva; rw [za]; exact hx
        · simp only [z', Function.update_of_ne hvb, Function.update_of_ne hva]; exact hz v
      · have : Pol c z' = Pol (fun σ => c σ * 1) z' := by simp
        rw [this, e]; linear_combination h) (z a) (z b) (hz a) (hz b)
  have e := split c a b hab z z (fun _ _ _ => rfl) (fun p q => 1 + (T : ℂ) * (((p : ℤ) : ℂ) * ((q : ℤ) : ℂ)))
  intro h
  have e' : Pol (fun σ => c σ * (1 + (T : ℂ) * (spin σ a * spin σ b))) z = Pol (fun σ => c σ * (fun p q : ℤˣ => 1 + (T : ℂ) * (((p : ℤ) : ℂ) * ((q : ℤ) : ℂ))) (σ a) (σ b)) z := rfl
  rw [e', e] at h
  apply key
  have hτc : (τ : ℂ) * (1 + T) = 1 - T := by
    have : τ * (1 + T) = 1 - T := by rw [hτ]; field_simp
    exact_mod_cast this
  refine (mul_eq_zero.mp (?_ : (1 + T : ℂ) * _ = 0)).resolve_left hTc
  simp at h
  linear_combination h + (part c a b z (-1) 1 * z a + part c a b z 1 (-1) * z b) * hτc
end Graph

section Graph
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- all bonds of a finite network -/
theorem good_network (a b : E → V) (T : E → ℝ) (h0 : ∀ e, 0 ≤ T e) (h1 : ∀ e, T e ≤ 1) :
    Good (fun σ : V → ℤˣ => ∏ e, (1 + (T e : ℂ) * (spin σ (a e) * spin σ (b e)))) := by
  have : ∀ s : Finset E, Good (fun σ : V → ℤˣ => ∏ e ∈ s, (1 + (T e : ℂ) * (spin σ (a e) * spin σ (b e)))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using good_one
    | insert e s he ih =>
      have := good_bond _ ih (a e) (b e) (T e) (h0 e) (h1 e)
      have q : (fun σ : V → ℤˣ => ∏ e' ∈ insert e s, (1 + (T e' : ℂ) * (spin σ (a e') * spin σ (b e'))))
          = fun σ => (∏ e' ∈ s, (1 + (T e' : ℂ) * (spin σ (a e') * spin σ (b e')))) * (1 + (T e : ℂ) * (spin σ (a e) * spin σ (b e))) := by
        funext σ; rw [Finset.prod_insert he, mul_comm]
      rw [q]; exact this
  exact this Finset.univ

/-- the magnet in a field: every atom gets the factor 1 + t σ, with t = tanh of the field -/
noncomputable def inField (a b : E → V) (T : E → ℝ) (t : ℂ) : ℂ :=
  ∑ σ : V → ℤˣ, (∏ e, (1 + (T e : ℂ) * (spin σ (a e) * spin σ (b e)))) * ∏ v, (1 + t * spin σ v)

omit [DecidableEq E] in
theorem inField_neg (a b : E → V) (T : E → ℝ) (t : ℂ) : inField a b T (-t) = inField a b T t := by
  unfold inField
  refine Fintype.sum_equiv (Equiv.neg (V → ℤˣ)) _ _ fun σ => ?_
  have hs : ∀ v, spin ((Equiv.neg (V → ℤˣ)) σ) v = -spin σ v := by intro v; simp [spin]
  simp only [hs]
  congr 1
  · refine Finset.prod_congr rfl fun e _ => ?_; ring
  · refine Finset.prod_congr rfl fun v _ => ?_; ring

theorem inField_right (a b : E → V) (T : E → ℝ) (h0 : ∀ e, 0 ≤ T e) (h1 : ∀ e, T e ≤ 1) (t : ℂ) (ht : 0 < t.re) : inField a b T t ≠ 0 := by
  have hp : (1 + t : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hw : ‖(1 - t) / (1 + t)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hp)]
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    nlinarith
  have hg := good_network a b T h0 h1 (fun _ => (1 - t) / (1 + t)) (fun _ => hw)
  have e : inField a b T t = (1 + t) ^ Fintype.card V * Pol (fun σ : V → ℤˣ => ∏ e, (1 + (T e : ℂ) * (spin σ (a e) * spin σ (b e)))) (fun _ => (1 - t) / (1 + t)) := by
    unfold inField Pol
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have : ∏ v, (1 + t * spin σ v) = (1 + t) ^ Fintype.card V * ∏ v, fac ((1 - t) / (1 + t)) (σ v) := by
      rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      rcases Int.units_eq_one_or (σ v) with h | h
      · simp [fac, spin, h]
      · simp [fac, spin, h]; field_simp; ring
    rw [this]; ring
  rw [e]
  exact mul_ne_zero (pow_ne_zero _ hp) hg

/-- LEE AND YANG'S THEOREM (1952): with couplings that are not negative, all zeros lie at a purely imaginary field -/
theorem lee_yang (a b : E → V) (T : E → ℝ) (h0 : ∀ e, 0 ≤ T e) (h1 : ∀ e, T e ≤ 1) (t : ℂ) (h : inField a b T t = 0) : t.re = 0 := by
  rcases lt_trichotomy t.re 0 with ht | ht | ht
  · exact absurd (by rw [inField_neg]; exact h) (inField_right a b T h0 h1 (-t) (by simpa using ht))
  · exact ht
  · exact absurd h (inField_right a b T h0 h1 t ht)

/-! ### The field as one more atom -/
/-- the network with one more atom `none`, joined to every atom -/
def ga (a : E → V) : E ⊕ V → Option V := Sum.elim (fun e => some (a e)) (fun _ => none)
def gb (b : E → V) : E ⊕ V → Option V := Sum.elim (fun e => some (b e)) some

omit [DecidableEq E] in
theorem ghost_sum (a b : E → V) (T : E → ℝ) (t : ℂ) :
    ∑ σ : Option V → ℤˣ, ∏ d : E ⊕ V, (1 + (Sum.elim (fun e => (T e : ℂ)) (fun _ => t) : E ⊕ V → ℂ) d * (spin σ (ga a d) * spin σ (gb b d)))
      = 2 * inField a b T t := by
  have h : ∀ σ : Option V → ℤˣ, ∏ d : E ⊕ V, (1 + (Sum.elim (fun e => (T e : ℂ)) (fun _ => t) : E ⊕ V → ℂ) d * (spin σ (ga a d) * spin σ (gb b d)))
      = (∏ e, (1 + (T e : ℂ) * (spin σ (some (a e)) * spin σ (some (b e))))) * ∏ v, (1 + t * (spin σ none * spin σ (some v))) := by
    intro σ; rw [Fintype.prod_sum_type]; rfl
  simp only [h]
  rw [← Fintype.sum_equiv (Equiv.piOptionEquivProd (β := fun _ : Option V => ℤˣ)).symm
    (fun p => (∏ e, (1 + (T e : ℂ) * (spin p.2 (a e) * spin p.2 (b e)))) * ∏ v, (1 + t * (((p.1 : ℤ) : ℂ) * spin p.2 v))) _ (fun p => rfl), Fintype.sum_prod_type]
  have hu : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  rw [hu, Finset.sum_pair (by decide), two_mul]
  congr 1
  · unfold inField; refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1; refine Finset.prod_congr rfl fun v _ => ?_; simp
  · rw [← inField_neg]; unfold inField; refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1; refine Finset.prod_congr rfl fun v _ => ?_; simp

/-! ### The gauge theory -/
/-- the hopping strengths: i (tanh K)^(1/k)/√3 on the bonds of the magnet, κ on the bonds to the extra atom, i/√3 inside the rings -/
noncomputable def strengthGhost (n : ℕ) (K : E → ℝ) (κ : ℂ) : DB (Empty ⊕ (E ⊕ V)) → ℂ
  | .out (.inr (.inl e)) => amp n ((Real.tanh (K e) : ℝ) : ℂ)
  | .out (.inr (.inr _)) => κ
  | _ => amp n 1

/-- the SO(k) gauge theory at infinite coupling, k = 2n, on the ring network of the magnet with the extra atom. κ is the hopping to the extra atom. -/
noncomputable def Zfield (a b : E → V) (n : ℕ) (K : E → ℝ) (κ : ℂ) : ℂ :=
  avg (dec (network (ga a) (gb b) (Empty.elim : Empty → Option V) Empty.elim) (network_bonds _ _ _ _)) (List.finRange (2 * n)) 1
    (model 1 _ (points_nodup _ (dec_sites _ (network_bonds _ _ _ _)) _ (List.nodup_finRange _))) (legsP om colD (strengthGhost n K κ)) (haarGauge (2 * n))
    (prodL (([] : List (Empty ⊕ (E ⊕ V))).map DB.out)
      (baryon (dec (network (ga a) (gb b) (Empty.elim : Empty → Option V) Empty.elim) (network_bonds _ _ _ _)) (List.finRange (2 * n)) 1
        (model 1 _ (points_nodup _ (dec_sites _ (network_bonds _ _ _ _)) _ (List.nodup_finRange _))) (legsP om colD (strengthGhost n K κ))))
    ((bondList Empty (E ⊕ V)).map DB.out ++ rings (network (ga a) (gb b) (Empty.elim : Empty → Option V) Empty.elim))

theorem twin_in_field [Nonempty V] (a b : E → V) (n : ℕ) (hn : 0 < n) (K : E → ℝ) (κ : ℂ) :
    Zfield a b n K κ = 2 * inField a b (fun e => Real.tanh (K e)) ((-3 * κ ^ 2) ^ n) := by
  let N := network (ga a) (gb b) (Empty.elim : Empty → Option V) Empty.elim
  let T : Empty ⊕ (E ⊕ V) → ℂ := Sum.elim Empty.elim (Sum.elim (fun e => ((Real.tanh (K e) : ℝ) : ℂ)) (fun _ => (-3 * κ ^ 2) ^ n))
  have hiso : ∀ v ∈ N.sites, N.inc v ≠ [] := by
    refine net_inc _ _ _ _ fun v => ?_
    cases v with
    | none => exact ⟨Sum.inr (Sum.inr (Classical.arbitrary V)), by simp [bondList], Or.inl rfl⟩
    | some v => exact ⟨Sum.inr (Sum.inr v), by simp [bondList], Or.inr rfl⟩
  have main := every_network N (network_bonds _ _ _ _) (Finset.nodup_toList _) hiso (pairList Empty (E ⊕ V)) (bondList Empty (E ⊕ V)) rfl
    (P := []) (by simp [pairList, subs])
    (List.finRange (2 * n)) n List.length_finRange hn (List.nodup_finRange _)
    (model 1 _ (points_nodup _ (dec_sites _ (network_bonds _ _ _ _)) _ (List.nodup_finRange _))) (haarGauge (2 * n)) half_free om om_eq (strengthGhost n K κ) T
    (fun ℓ => ⟨amp_eq n hn 1, amp_eq n hn 1⟩)
    (fun d => by
      rcases d with p | e | v
      · exact p.elim
      · exact amp_eq n hn _
      · rfl)
  have main' : Zfield a b n K κ = _ := main
  rw [main', sumS_univ N.sites (Finset.nodup_toList _) (fun v => Finset.mem_toList.mpr (Finset.mem_univ v)), ← ghost_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h2 : (prodL (bondList Empty (E ⊕ V)) fun d : Empty ⊕ (E ⊕ V) => 1 + T d * (spin σ (N.att (d, false)) * spin σ (N.att (d, true))))
      = ∏ d : E ⊕ V, (1 + (Sum.elim (fun e => ((Real.tanh (K e) : ℝ) : ℂ)) (fun _ => (-3 * κ ^ 2) ^ n) : E ⊕ V → ℂ) d * (spin σ (ga a d) * spin σ (gb b d))) := by
    unfold bondList; rw [prodL_map, prodL_univ]; rfl
  refine Eq.trans ?_ h2
  exact one_mul _

omit [DecidableEq E] in
/-- without a field the sum is positive -/
theorem inField_zero [Nonempty V] (a b : E → V) (K : E → ℝ) : inField a b (fun e => Real.tanh (K e)) 0 ≠ 0 := by
  have h : inField a b (fun e => Real.tanh (K e)) 0
      = ((∑ σ : V → ℤˣ, ∏ e, (1 + Real.tanh (K e) * (((σ (a e) : ℤ) : ℝ) * ((σ (b e) : ℤ) : ℝ))) : ℝ) : ℂ) := by
    unfold inField; push_cast; simp [spin]
  rw [h]
  have : 0 < ∑ σ : V → ℤˣ, ∏ e, (1 + Real.tanh (K e) * (((σ (a e) : ℤ) : ℝ) * ((σ (b e) : ℤ) : ℝ))) := by
    refine Finset.sum_pos (fun σ _ => Finset.prod_pos fun e _ => ?_) Finset.univ_nonempty
    have h1 := Real.tanh_lt_one (K e); have h2 := Real.neg_one_lt_tanh (K e)
    rcases Int.units_eq_one_or (σ (a e)) with p | p <;> rcases Int.units_eq_one_or (σ (b e)) with q | q <;> simp [p, q] <;> linarith
  exact_mod_cast this.ne'

/-- LEE AND YANG'S THEOREM FOR THE GAUGE THEORY. Any finite network with couplings K ≥ 0, one more atom joined to every atom, k = 2n ≥ 2 colours.
    Where the partition function of the gauge theory vanishes as a function of the complex hopping κ to the extra atom, κ^(2k) is a negative real number.
    So all zeros lie on 2k rays from the origin, at the angles (2j+1)π/(2k). -/
theorem gauge_lee_yang [Nonempty V] (a b : E → V) (n : ℕ) (hn : 0 < n) (K : E → ℝ) (hK : ∀ e, 0 ≤ K e) (κ : ℂ) (h : Zfield a b n K κ = 0) :
    ∃ r : ℝ, 0 < r ∧ κ ^ (2 * (2 * n)) = -(r : ℂ) := by
  rw [twin_in_field a b n hn K κ] at h
  have h' := (mul_eq_zero.mp h).resolve_left two_ne_zero
  have hr := lee_yang a b _ (fun e => by
    have hx : Real.exp (-K e) ≤ Real.exp (K e) := Real.exp_le_exp.mpr (by linarith [hK e])
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (by rw [Real.sinh_eq]; linarith) (Real.cosh_pos _).le) (fun e => (Real.tanh_lt_one _).le) _ h'
  set t : ℂ := (-3 * κ ^ 2) ^ n with ht
  have h0 : t.im ≠ 0 := by
    intro hi
    have : t = 0 := Complex.ext hr hi
    rw [this] at h'; exact inField_zero a b K h'
  refine ⟨t.im ^ 2 / 9 ^ n, by positivity, ?_⟩
  have h1 : t ^ 2 = -((t.im ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [pow_two, hr]
  have h2 : t ^ 2 = 9 ^ n * κ ^ (2 * (2 * n)) := by
    rw [ht, ← pow_mul, mul_comm n 2, pow_mul, mul_pow, mul_pow]
    have : (-3 : ℂ) ^ 2 = 9 := by norm_num
    rw [this, ← pow_mul, ← pow_mul]
  have h9 : (9 ^ n : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3 : (9 ^ n : ℂ) * κ ^ (2 * (2 * n)) = 9 ^ n * -((t.im ^ 2 / 9 ^ n : ℝ) : ℂ) := by
    rw [← h2, h1]; push_cast; field_simp
  exact mul_left_cancel₀ h9 h3

/-- the same, read the other way: no zero as long as κ^(2k) is not a negative real number, for example at every real κ -/
theorem gauge_no_zero [Nonempty V] (a b : E → V) (n : ℕ) (hn : 0 < n) (K : E → ℝ) (hK : ∀ e, 0 ≤ K e) (κ : ℂ)
    (h : ¬ ∃ r : ℝ, 0 < r ∧ κ ^ (2 * (2 * n)) = -(r : ℂ)) : Zfield a b n K κ ≠ 0 := fun h0 => h (gauge_lee_yang a b n hn K hK κ h0)
theorem gauge_real [Nonempty V] (a b : E → V) (n : ℕ) (hn : 0 < n) (K : E → ℝ) (hK : ∀ e, 0 ≤ K e) (κ : ℝ) : Zfield a b n K (κ : ℂ) ≠ 0 := by
  refine gauge_no_zero a b n hn K hK _ ?_
  rintro ⟨r, hr, h⟩
  have h1 : κ ^ (2 * (2 * n)) = -r := by exact_mod_cast h
  have h2 : 0 ≤ κ ^ (2 * (2 * n)) := by rw [pow_mul]; positivity
  linarith
end Graph
end Twin
#print axioms Twin.lee_yang
#print axioms Twin.twin_in_field
#print axioms Twin.gauge_lee_yang
#print axioms Twin.gauge_real
