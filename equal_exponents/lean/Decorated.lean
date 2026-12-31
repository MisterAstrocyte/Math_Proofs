import Mathlib.Analysis.Complex.Polynomial.Basic

/-
  Small networks in place of the bonds of an Ising magnet, for the paper "Different magnets in space with provably equal critical exponents", for Lean 4 with Mathlib (checked with version 4.33.0 of both). 28 December 2026.

  THE THEOREMS
    `Deco.sandwich`        Outer atoms `V` with bonds J ≥ 0. Any finite family of small ferromagnetic networks with inner atoms is hung in: each inner atom may be bound to
                           other inner atoms of its network and to any outer atoms. A field h ≥ 0 acts on every outer atom, and h times its moment on every inner atom.
                           The mean of every growing function of the outer spins lies between its means in the magnet of the outer atoms alone (with the bonds that the
                           networks leave behind when no field acts) in the field h and in the field h (1 + load x). `load x` is the sum of the inner moments of the
                           networks that touch the atom x.
    `Deco.bond_field`      Raise the strength of any bonds. The mean of a growing function is then at most its mean with the old strengths, when the field on every atom
                           is raised by the sum of these additions at this atom.
    `Deco.same_exponent`   If A (t / c) ≤ B t ≤ A (c t) for small t > 0 and ln A(t) / ln t tends to β, then ln B(t) / ln t tends to β.

  WHAT A READER HAS TO CHECK: the definitions `sp`, `field`, `mean`, `outer`, `Small`, `Small.cell` (its fields `w`, `X`, `size`, `ends`), `Cell.out`, `full`, `bare`, `load`
  and the statements of the three theorems. `full` is the weight of the outer spins after the inner spins are summed out in the field; `bare` is the same without a field on
  the inner atoms.
  NOT CHECKED HERE: the limit of large boxes, the monotonicity in the bonds (Griffiths), Theorems 1, 3, 4 and 10 of the paper as a whole, and everything that is quoted.

  The four functions theorem (Ahlswede and Daykin 1978) and the FKG inequality are proved again for this file.
  There is no `sorry`. The last lines print the axioms. Made with Claude, an AI model by Anthropic.
-/

namespace Deco
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ### The four functions theorem on states of finitely many atoms (Ahlswede, Daykin 1978), proved here again because it is needed -/

theorem four_two (a0 a1 b0 b1 c0 c1 d0 d1 : ℝ) (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hd0 : 0 ≤ d0) (hd1 : 0 ≤ d1)
    (h00 : a0 * b0 ≤ c0 * d0) (h01 : a0 * b1 ≤ c0 * d1) (h10 : a1 * b0 ≤ c0 * d1) (h11 : a1 * b1 ≤ c1 * d1) :
    (a0 + a1) * (b0 + b1) ≤ (c0 + c1) * (d0 + d1) := by
  have key : a0 * b1 + a1 * b0 ≤ c0 * d1 + c1 * d0 := by
    rcases eq_or_lt_of_le (mul_nonneg hc0 hd1) with h | h
    · have e1 : a0 * b1 = 0 := le_antisymm (by linarith) (mul_nonneg ha0 hb1)
      have e2 : a1 * b0 = 0 := le_antisymm (by linarith) (mul_nonneg ha1 hb0)
      have := mul_nonneg hc1 hd0
      linarith
    · have p : (a0 * b1) * (a1 * b0) ≤ (c0 * d1) * (c1 * d0) := by
        have := mul_le_mul h00 h11 (mul_nonneg ha1 hb1) (mul_nonneg hc0 hd0)
        nlinarith [this]
      have q : 0 ≤ (c0 * d1 - a0 * b1) * (c0 * d1 - a1 * b0) := mul_nonneg (by linarith) (by linarith)
      have r : (c0 * d1) * (a0 * b1 + a1 * b0) ≤ (c0 * d1) * (c0 * d1 + c1 * d0) := by nlinarith [p, q]
      exact le_of_mul_le_mul_left r h
  nlinarith [key, h00, h11]

theorem four_fin : ∀ (n : ℕ) (a b c d : (Fin n → Bool) → ℝ), (∀ s, 0 ≤ a s) → (∀ s, 0 ≤ b s) → (∀ s, 0 ≤ c s) → (∀ s, 0 ≤ d s) →
    (∀ s t, a s * b t ≤ c (s ⊓ t) * d (s ⊔ t)) → (∑ s, a s) * ∑ s, b s ≤ (∑ s, c s) * ∑ s, d s := by
  intro n
  induction n with
  | zero =>
    intro a b c d _ _ _ _ h
    simp only [Fintype.sum_unique]
    refine (le_of_eq ?_).trans ((h default default).trans (le_of_eq ?_))
    · exact congrArg₂ (· * ·) (congrArg a (Subsingleton.elim _ _)) (congrArg b (Subsingleton.elim _ _))
    · exact congrArg₂ (· * ·) (congrArg c (Subsingleton.elim _ _)) (congrArg d (Subsingleton.elim _ _))
  | succ n ih =>
    intro a b c d ha hb hc hd h
    have split : ∀ f : (Fin (n + 1) → Bool) → ℝ, ∑ s, f s = (∑ s : Fin n → Bool, f (Fin.cons false s)) + ∑ s : Fin n → Bool, f (Fin.cons true s) := by
      intro f
      rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      rfl
    have inf_cons : ∀ (p q : Bool) (s t : Fin n → Bool), (Fin.cons p s : Fin (n + 1) → Bool) ⊓ Fin.cons q t = Fin.cons (p ⊓ q) (s ⊓ t) := by
      intro p q s t; ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
    have sup_cons : ∀ (p q : Bool) (s t : Fin n → Bool), (Fin.cons p s : Fin (n + 1) → Bool) ⊔ Fin.cons q t = Fin.cons (p ⊔ q) (s ⊔ t) := by
      intro p q s t; ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
    have part : ∀ p q : Bool, (∑ s : Fin n → Bool, a (Fin.cons p s)) * ∑ s : Fin n → Bool, b (Fin.cons q s) ≤
        (∑ s : Fin n → Bool, c (Fin.cons (p ⊓ q) s)) * ∑ s : Fin n → Bool, d (Fin.cons (p ⊔ q) s) := by
      intro p q
      refine ih _ _ _ _ (fun _ => ha _) (fun _ => hb _) (fun _ => hc _) (fun _ => hd _) fun s t => ?_
      have := h (Fin.cons p s) (Fin.cons q t)
      rwa [inf_cons, sup_cons] at this
    rw [split a, split b, split c, split d]
    have nn : ∀ f : (Fin (n + 1) → Bool) → ℝ, (∀ s, 0 ≤ f s) → ∀ p : Bool, 0 ≤ ∑ s : Fin n → Bool, f (Fin.cons p s) := fun f hf p => sum_nonneg fun _ _ => hf _
    exact four_two _ _ _ _ _ _ _ _ (nn a ha _) (nn a ha _) (nn b hb _) (nn b hb _) (nn c hc _) (nn c hc _) (nn d hd _) (nn d hd _)
      (by simpa using part false false) (by simpa using part false true) (by simpa using part true false) (by simpa using part true true)

theorem four {V : Type} [Fintype V] (a b c d : (V → Bool) → ℝ) (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s) (hc : ∀ s, 0 ≤ c s) (hd : ∀ s, 0 ≤ d s)
    (h : ∀ s t, a s * b t ≤ c (s ⊓ t) * d (s ⊔ t)) [DecidableEq V] : (∑ s, a s) * ∑ s, b s ≤ (∑ s, c s) * ∑ s, d s := by
  let e : (Fin (Fintype.card V) → Bool) ≃ (V → Bool) := (Fintype.equivFin V).symm.arrowCongr (Equiv.refl Bool)
  have he : ∀ s v, e s v = s (Fintype.equivFin V v) := fun s v => rfl
  rw [← e.sum_comp a, ← e.sum_comp b, ← e.sum_comp c, ← e.sum_comp d]
  refine four_fin _ _ _ _ _ (fun _ => ha _) (fun _ => hb _) (fun _ => hc _) (fun _ => hd _) fun s t => ?_
  have h1 : e (s ⊓ t) = e s ⊓ e t := by ext v; simp [he]
  have h2 : e (s ⊔ t) = e s ⊔ e t := by ext v; simp [he]
  rw [h1, h2]; exact h _ _

variable {V : Type} [Fintype V] [DecidableEq V]

/-- a weight that likes agreement: the condition of Fortuin, Kasteleyn and Ginibre -/
def Agree (μ : (V → Bool) → ℝ) : Prop := ∀ s t, μ s * μ t ≤ μ (s ⊓ t) * μ (s ⊔ t)

/-- the mean of `f` with the weight `μ` -/
noncomputable def mean (μ f : (V → Bool) → ℝ) : ℝ := (∑ s, μ s * f s) / ∑ s, μ s

/-- multiplying the weight by a growing function `g` makes the mean of a growing function larger -/
theorem mean_le_mul (μ f g : (V → Bool) → ℝ) (hμ : ∀ s, 0 < μ s) (hA : Agree μ) (hf0 : ∀ s, 0 ≤ f s) (hf : Monotone f)
    (hg0 : ∀ s, 0 < g s) (hg : Monotone g) : mean μ f ≤ mean (fun s => μ s * g s) f := by
  have h := four (fun s => μ s * f s) (fun s => μ s * g s) μ (fun s => μ s * g s * f s)
    (fun s => mul_nonneg (hμ s).le (hf0 s)) (fun s => (mul_pos (hμ s) (hg0 s)).le) (fun s => (hμ s).le)
    (fun s => mul_nonneg (mul_pos (hμ s) (hg0 s)).le (hf0 s)) (by
      intro s t
      have h1 := hA s t
      have h2 : f s ≤ f (s ⊔ t) := hf le_sup_left
      have h3 : g t ≤ g (s ⊔ t) := hg le_sup_right
      have h4 : f s * g t ≤ f (s ⊔ t) * g (s ⊔ t) := mul_le_mul h2 h3 (hg0 t).le ((hf0 s).trans h2)
      have h5 := mul_le_mul h1 h4 (mul_nonneg (hf0 s) (hg0 t).le) (mul_pos (hμ _) (hμ _)).le
      calc μ s * f s * (μ t * g t) = μ s * μ t * (f s * g t) := by ring
        _ ≤ _ := h5
        _ = _ := by ring)
  have p1 : 0 < ∑ s, μ s := sum_pos (fun s _ => hμ s) univ_nonempty
  have p2 : 0 < ∑ s, μ s * g s := sum_pos (fun s _ => mul_pos (hμ s) (hg0 s)) univ_nonempty
  unfold mean
  rw [div_le_div_iff₀ p1 p2]
  linarith

/-- the spin of an atom as a number -/
def sp (b : Bool) : ℝ := if b then 1 else -1

theorem sp_mono {a b : Bool} (h : a ≤ b) : sp a ≤ sp b := by
  cases a <;> cases b
  · exact le_refl _
  · norm_num [sp]
  · exact absurd h (by decide)
  · exact le_refl _
theorem sp_abs (a : Bool) : |sp a| = 1 := by cases a <;> simp [sp]

/-- the weight of a field `H x` on every atom `x` -/
noncomputable def field (H : V → ℝ) (s : V → Bool) : ℝ := Real.exp (∑ x, H x * sp (s x))

theorem sp_mod (a b : Bool) : sp a + sp b = sp (a ⊓ b) + sp (a ⊔ b) := by cases a <;> cases b <;> simp [sp]

theorem agree_field (H : V → ℝ) : Agree (field H) := by
  intro s t
  unfold field
  rw [← Real.exp_add, ← Real.exp_add, ← sum_add_distrib, ← sum_add_distrib]
  refine (congrArg Real.exp (sum_congr rfl fun x _ => ?_)).le
  have := sp_mod (s x) (t x)
  simp only [Pi.inf_apply, Pi.sup_apply]
  linear_combination H x * this

theorem agree_mul {μ ν : (V → Bool) → ℝ} (h1 : Agree μ) (h2 : Agree ν) (p1 : ∀ s, 0 ≤ μ s) (p2 : ∀ s, 0 ≤ ν s) : Agree fun s => μ s * ν s := by
  intro s t
  have := mul_le_mul (h1 s t) (h2 s t) (mul_nonneg (p2 _) (p2 _)) (mul_nonneg (p1 _) (p1 _))
  calc μ s * ν s * (μ t * ν t) = μ s * μ t * (ν s * ν t) := by ring
    _ ≤ _ := this
    _ = _ := by ring

theorem agree_prod {C : Type} (S : Finset C) (μ : C → (V → Bool) → ℝ) (h : ∀ c, Agree (μ c)) (p : ∀ c s, 0 ≤ μ c s) : Agree fun s => ∏ c ∈ S, μ c s := by
  classical
  induction S using Finset.induction_on with
  | empty => intro s t; simp
  | insert c S hc ih =>
    have := agree_mul (h c) ih (p c) (fun s => prod_nonneg fun c _ => p c s)
    simpa only [prod_insert hc] using this

/-! ### Cells: small networks with inner atoms, hung into a magnet -/

/-- A cell: inner atoms `I`, a positive weight `w s t` for the state `s` of the outer atoms and `t` of the inner ones, the moment `X t` of the inner atoms.
`ends` are the outer atoms that it touches. `agree` is the ferromagnetic condition. -/
structure Cell (V : Type) [Fintype V] where
  I : Type
  [fI : Fintype I]
  [dI : DecidableEq I]
  ends : Finset V
  w : (V → Bool) → (I → Bool) → ℝ
  X : (I → Bool) → ℝ
  size : ℝ
  pos : ∀ s t, 0 < w s t
  agree : ∀ s s' t t', w s t * w s' t' ≤ w (s ⊓ s') (t ⊓ t') * w (s ⊔ s') (t ⊔ t')
  loc : ∀ s s' t, (∀ x ∈ ends, s x = s' x) → w s t = w s' t
  mono : Monotone X
  bound : ∀ t, |X t| ≤ size
attribute [instance] Cell.fI Cell.dI

/-- the weight that remains for the outer atoms when the inner atoms, in the field `h`, are summed out -/
noncomputable def Cell.out (c : Cell V) (h : ℝ) (s : V → Bool) : ℝ := ∑ t, c.w s t * Real.exp (h * c.X t)

theorem Cell.out_pos (c : Cell V) (h : ℝ) (s : V → Bool) : 0 < c.out h s :=
  sum_pos (fun _ _ => mul_pos (c.pos _ _) (Real.exp_pos _)) univ_nonempty

theorem Cell.out_agree (c : Cell V) : Agree (c.out 0) := by
  intro s s'
  refine four _ _ _ _ (fun _ => ?_) (fun _ => ?_) (fun _ => ?_) (fun _ => ?_) fun t t' => ?_
  any_goals exact (mul_pos (c.pos _ _) (Real.exp_pos _)).le
  simpa using c.agree s s' t t'

/-- the factor that the field on the inner atoms brings -/
noncomputable def Cell.gain (c : Cell V) (h : ℝ) (s : V → Bool) : ℝ := c.out h s / c.out 0 s

theorem Cell.gain_pos (c : Cell V) (h : ℝ) (s : V → Bool) : 0 < c.gain h s := div_pos (c.out_pos _ _) (c.out_pos _ _)

theorem Cell.gain_mono (c : Cell V) {h : ℝ} (hh : 0 ≤ h) : Monotone (c.gain h) := by
  intro s s' hs
  unfold Cell.gain
  rw [div_le_div_iff₀ (c.out_pos _ _) (c.out_pos _ _), mul_comm (c.out h s')]
  refine four _ _ _ _ (fun _ => ?_) (fun _ => ?_) (fun _ => ?_) (fun _ => ?_) fun t t' => ?_
  any_goals exact (mul_pos (c.pos _ _) (Real.exp_pos _)).le
  have h1 := c.agree s s' t t'
  rw [inf_eq_left.mpr hs, sup_eq_right.mpr hs] at h1
  have h2 : Real.exp (h * c.X t) ≤ Real.exp (h * c.X (t ⊔ t')) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (c.mono le_sup_left) hh)
  have h3 := mul_le_mul h1 h2 (Real.exp_pos _).le (mul_pos (c.pos _ _) (c.pos _ _)).le
  simp only [zero_mul, Real.exp_zero, mul_one]
  calc c.w s t * Real.exp (h * c.X t) * c.w s' t' = c.w s t * c.w s' t' * Real.exp (h * c.X t) := by ring
    _ ≤ _ := h3
    _ = _ := by ring

theorem Cell.gain_le (c : Cell V) {h : ℝ} (hh : 0 ≤ h) (s : V → Bool) : c.gain h s ≤ Real.exp (h * c.size) := by
  unfold Cell.gain
  rw [div_le_iff₀ (c.out_pos _ _)]
  unfold Cell.out
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  have h2 : Real.exp (h * c.X t) ≤ Real.exp (h * c.size) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (c.bound t)) hh)
  have := mul_le_mul_of_nonneg_left h2 (c.pos s t).le
  simp only [zero_mul, Real.exp_zero, mul_one]
  linarith

theorem Cell.gain_ge (c : Cell V) {h : ℝ} (hh : 0 ≤ h) (s : V → Bool) : Real.exp (-(h * c.size)) ≤ c.gain h s := by
  unfold Cell.gain
  rw [le_div_iff₀ (c.out_pos _ _)]
  unfold Cell.out
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  have h2 : Real.exp (-(h * c.size)) ≤ Real.exp (h * c.X t) := by
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (c.bound t)) hh
    linarith
  have := mul_le_mul_of_nonneg_left h2 (c.pos s t).le
  simp only [zero_mul, Real.exp_zero, mul_one]
  linarith

theorem Cell.out_only (c : Cell V) (h : ℝ) (s s' : V → Bool) (hs : ∀ x ∈ c.ends, s x = s' x) : c.out h s = c.out h s' := by
  unfold Cell.out
  exact sum_congr rfl fun t _ => by rw [c.loc s s' t hs]

theorem Cell.size_nonneg (c : Cell V) : 0 ≤ c.size := (abs_nonneg _).trans (c.bound fun _ => false)

/-- against the field `h * size` on each of its ends the gain is falling -/
theorem Cell.gain_anti (c : Cell V) {h : ℝ} (hh : 0 ≤ h) :
    Monotone fun s => Real.exp (h * c.size * ∑ x ∈ c.ends, sp (s x)) / c.gain h s := by
  intro s s' hs
  simp only
  rw [div_le_div_iff₀ (c.gain_pos _ _) (c.gain_pos _ _)]
  by_cases hsame : ∀ x ∈ c.ends, s x = s' x
  · have e1 : c.gain h s = c.gain h s' := by unfold Cell.gain; rw [c.out_only h s s' hsame, c.out_only 0 s s' hsame]
    have e2 : ∑ x ∈ c.ends, sp (s x) = ∑ x ∈ c.ends, sp (s' x) := sum_congr rfl fun x hx => by rw [hsame x hx]
    rw [e1, e2]
  · push Not at hsame
    obtain ⟨y, hy, hne⟩ := hsame
    have hstep : ∑ x ∈ c.ends, sp (s x) + 2 ≤ ∑ x ∈ c.ends, sp (s' x) := by
      rw [← add_sum_erase _ _ hy, ← add_sum_erase _ (fun x => sp (s' x)) hy]
      have h1 : ∑ x ∈ c.ends.erase y, sp (s x) ≤ ∑ x ∈ c.ends.erase y, sp (s' x) := sum_le_sum fun x _ => sp_mono (hs x)
      have h2 : sp (s y) + 2 = sp (s' y) := by
        have h3 := hs y
        cases hh1 : s y <;> cases hh2 : s' y
        · exact absurd (hh1.trans hh2.symm) hne
        · norm_num [sp]
        · have h4 := sp_mono h3; rw [hh1, hh2] at h4; norm_num [sp] at h4
        · exact absurd (hh1.trans hh2.symm) hne
      linarith
    have k1 := c.gain_le hh s'
    have k2 := c.gain_ge hh s
    have hn : 0 ≤ h * c.size := mul_nonneg hh c.size_nonneg
    calc Real.exp (h * c.size * ∑ x ∈ c.ends, sp (s x)) * c.gain h s'
        ≤ Real.exp (h * c.size * ∑ x ∈ c.ends, sp (s x)) * Real.exp (h * c.size) := mul_le_mul_of_nonneg_left k1 (Real.exp_pos _).le
      _ = Real.exp (h * c.size * ∑ x ∈ c.ends, sp (s x) + h * c.size) := by rw [Real.exp_add]
      _ ≤ Real.exp (h * c.size * ∑ x ∈ c.ends, sp (s' x) + -(h * c.size)) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith [mul_le_mul_of_nonneg_left hstep hn]
      _ = Real.exp (h * c.size * ∑ x ∈ c.ends, sp (s' x)) * Real.exp (-(h * c.size)) := by rw [Real.exp_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left k2 (Real.exp_pos _).le

section
variable {C : Type} [Fintype C]

/-- the magnet B: outer weight `u`, all cells, the field `h` on every outer atom and on the inner ones -/
noncomputable def full (u : (V → Bool) → ℝ) (c : C → Cell V) (h : ℝ) (s : V → Bool) : ℝ := u s * field (fun _ => h) s * ∏ i, (c i).out h s

/-- the magnet A: the same outer couplings (the cells summed out without a field) and the field `H x` on the outer atoms only -/
noncomputable def bare (u : (V → Bool) → ℝ) (c : C → Cell V) (H : V → ℝ) (s : V → Bool) : ℝ := u s * field H s * ∏ i, (c i).out 0 s

theorem field_pos (H : V → ℝ) (s : V → Bool) : 0 < field H s := Real.exp_pos _

theorem bare_pos (u : (V → Bool) → ℝ) (hu : ∀ s, 0 < u s) (c : C → Cell V) (H : V → ℝ) (s : V → Bool) : 0 < bare u c H s :=
  mul_pos (mul_pos (hu s) (field_pos _ _)) (prod_pos fun i _ => (c i).out_pos _ _)

theorem bare_agree (u : (V → Bool) → ℝ) (hu : ∀ s, 0 < u s) (hA : Agree u) (c : C → Cell V) (H : V → ℝ) : Agree (bare u c H) :=
  agree_mul (agree_mul hA (agree_field H) (fun s => (hu s).le) fun s => (field_pos _ _).le)
    (agree_prod univ (fun i => (c i).out 0) (fun i => (c i).out_agree) fun i s => ((c i).out_pos _ _).le)
    (fun s => (mul_pos (hu s) (field_pos _ _)).le) fun s => (prod_pos fun i _ => (c i).out_pos _ _).le

theorem prod_mono (g : C → (V → Bool) → ℝ) (h0 : ∀ i s, 0 < g i s) (h : ∀ i, Monotone (g i)) : Monotone fun s => ∏ i, g i s :=
  fun s s' hs => prod_le_prod (fun i _ => (h0 i s).le) fun i _ => h i hs

/-- **The lower half.** A field on the inner atoms only helps. -/
theorem lower (u : (V → Bool) → ℝ) (hu : ∀ s, 0 < u s) (hA : Agree u) (c : C → Cell V) {h : ℝ} (hh : 0 ≤ h) (f : (V → Bool) → ℝ)
    (hf0 : ∀ s, 0 ≤ f s) (hf : Monotone f) : mean (bare u c fun _ => h) f ≤ mean (full u c h) f := by
  have key := mean_le_mul (bare u c fun _ => h) f (fun s => ∏ i, (c i).gain h s) (bare_pos u hu c _) (bare_agree u hu hA c _) hf0 hf
    (fun s => prod_pos fun i _ => (c i).gain_pos _ _) (prod_mono _ (fun i s => (c i).gain_pos _ _) fun i => (c i).gain_mono hh)
  have e : (fun s => bare u c (fun _ => h) s * ∏ i, (c i).gain h s) = full u c h := by
    funext s
    unfold bare full Cell.gain
    rw [mul_assoc, ← prod_mul_distrib]
    congr 1
    exact prod_congr rfl fun i _ => mul_div_cancel₀ _ ((c i).out_pos 0 s).ne'
  rwa [e] at key

/-- the inner moment in all cells that touch the outer atom `x` -/
noncomputable def load (c : C → Cell V) (x : V) : ℝ := ∑ i, if x ∈ (c i).ends then (c i).size else 0

theorem load_sum (c : C → Cell V) (h : ℝ) (s : V → Bool) :
    ∑ x, h * load c x * sp (s x) = ∑ i, h * (c i).size * ∑ x ∈ (c i).ends, sp (s x) := by
  unfold load
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter_add_sum_filter_not univ (fun x => x ∈ (c i).ends)]
  have h1 : ∑ x ∈ univ.filter (fun x => ¬ x ∈ (c i).ends), h * (if x ∈ (c i).ends then (c i).size else 0) * sp (s x) = 0 :=
    sum_eq_zero fun x hx => by simp [(mem_filter.mp hx).2]
  rw [h1, add_zero]
  have h2 : univ.filter (fun x => x ∈ (c i).ends) = (c i).ends := by ext x; simp
  rw [h2]
  exact sum_congr rfl fun x hx => by simp [hx]

/-- **The upper half.** A field on the inner atoms is worth at most the field `h * load x` on the outer atom `x`. -/
theorem upper (u : (V → Bool) → ℝ) (hu : ∀ s, 0 < u s) (hA : Agree u) (c : C → Cell V) {h : ℝ} (hh : 0 ≤ h) (f : (V → Bool) → ℝ)
    (hf0 : ∀ s, 0 ≤ f s) (hf : Monotone f) : mean (full u c h) f ≤ mean (bare u c fun x => h * (1 + load c x)) f := by
  let g : (V → Bool) → ℝ := fun s => ∏ i, Real.exp (h * (c i).size * ∑ x ∈ (c i).ends, sp (s x)) / (c i).gain h s
  have g0 : ∀ s, 0 < g s := fun s => prod_pos fun i _ => div_pos (Real.exp_pos _) ((c i).gain_pos _ _)
  have gm : Monotone g := prod_mono _ (fun i s => div_pos (Real.exp_pos _) ((c i).gain_pos _ _)) fun i => (c i).gain_anti hh
  have e : ∀ s, bare u c (fun x => h * (1 + load c x)) s = full u c h s * g s := by
    intro s
    have e1 : field (fun x => h * (1 + load c x)) s = field (fun _ => h) s * ∏ i, Real.exp (h * (c i).size * ∑ x ∈ (c i).ends, sp (s x)) := by
      unfold field
      rw [← Real.exp_sum, ← Real.exp_add, ← load_sum, ← sum_add_distrib]
      exact congrArg Real.exp (sum_congr rfl fun x _ => by ring)
    have e2 : (∏ i, (c i).out h s) * g s = (∏ i, Real.exp (h * (c i).size * ∑ x ∈ (c i).ends, sp (s x))) * ∏ i, (c i).out 0 s := by
      simp only [g]
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      unfold Cell.gain
      have q0 := ((c i).out_pos 0 s).ne'
      have q1 := ((c i).out_pos h s).ne'
      rw [div_div_eq_mul_div, mul_div_assoc', mul_comm ((c i).out h s), mul_div_assoc, div_self q1, mul_one]
    unfold bare full
    rw [e1]
    calc u s * (field (fun _ => h) s * ∏ i, Real.exp (h * (c i).size * ∑ x ∈ (c i).ends, sp (s x))) * ∏ i, (c i).out 0 s
        = u s * field (fun _ => h) s * ((∏ i, Real.exp (h * (c i).size * ∑ x ∈ (c i).ends, sp (s x))) * ∏ i, (c i).out 0 s) := by ring
      _ = u s * field (fun _ => h) s * ((∏ i, (c i).out h s) * g s) := by rw [e2]
      _ = _ := by ring
  have pb := bare_pos u hu c fun x => h * (1 + load c x)
  have ab := bare_agree u hu hA c fun x => h * (1 + load c x)
  have pf : ∀ s, 0 < full u c h s := fun s => mul_pos (mul_pos (hu s) (field_pos _ _)) (prod_pos fun i _ => (c i).out_pos _ _)
  have k := four (fun s => full u c h s * f s) (bare u c fun x => h * (1 + load c x)) (full u c h) (fun s => bare u c (fun x => h * (1 + load c x)) s * f s)
    (fun s => mul_nonneg (pf s).le (hf0 s)) (fun s => (pb s).le)
    (fun s => (pf s).le) (fun s => mul_nonneg (pb s).le (hf0 s)) (by
      intro s t
      have h1 := ab s t
      rw [e s, e (s ⊓ t)] at h1
      have h2 : g (s ⊓ t) ≤ g s := gm inf_le_left
      have h3 : f s ≤ f (s ⊔ t) := hf le_sup_left
      have h5 : g s * (full u c h s * bare u c (fun x => h * (1 + load c x)) t) ≤
          g s * (full u c h (s ⊓ t) * bare u c (fun x => h * (1 + load c x)) (s ⊔ t)) := by
        have h7 := mul_le_mul_of_nonneg_right h2 (mul_pos (pf (s ⊓ t)) (pb (s ⊔ t))).le
        linarith
      have h4 := le_of_mul_le_mul_left h5 (g0 s)
      have h6 := mul_le_mul h4 h3 (hf0 s) (mul_pos (pf _) (pb _)).le
      linarith)
  have p1 : 0 < ∑ s, full u c h s := sum_pos (fun s _ => pf s) univ_nonempty
  have p2 : 0 < ∑ s, bare u c (fun x => h * (1 + load c x)) s := sum_pos (fun s _ => pb s) univ_nonempty
  unfold mean
  rw [div_le_div_iff₀ p1 p2]
  linarith
end

/-! ### The Ising magnet with small networks hung in -/

theorem mean_add (μ f : (V → Bool) → ℝ) (hμ : ∀ s, 0 < μ s) (r : ℝ) : mean μ (fun s => f s + r) = mean μ f + r := by
  have p : (∑ s, μ s) ≠ 0 := (sum_pos (fun s _ => hμ s) univ_nonempty).ne'
  unfold mean
  rw [div_add' _ _ _ p]
  congr 1
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun s _ => by ring

/-- two spins that like to be equal -/
theorem pair_agree (a b a' b' : Bool) : sp a * sp b + sp a' * sp b' ≤ sp (a ⊓ a') * sp (b ⊓ b') + sp (a ⊔ a') * sp (b ⊔ b') := by
  cases a <;> cases b <;> cases a' <;> cases b' <;> norm_num [sp]

/-- the weight of the outer bonds: the strength `J x y ≥ 0` for every pair -/
noncomputable def outer (J : V → V → ℝ) (s : V → Bool) : ℝ := Real.exp (∑ x, ∑ y, J x y * (sp (s x) * sp (s y)))

theorem outer_agree (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) : Agree (outer J) := by
  intro s t
  unfold outer
  rw [← Real.exp_add, ← Real.exp_add, ← sum_add_distrib, ← sum_add_distrib]
  refine Real.exp_le_exp.mpr (sum_le_sum fun x _ => ?_)
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have := mul_le_mul_of_nonneg_left (pair_agree (s x) (s y) (t x) (t y)) (hJ x y)
  simp only [Pi.inf_apply, Pi.sup_apply]
  linarith

/-- A small ferromagnetic network with inner atoms `I`: strengths `k i j ≥ 0` between inner atoms, `l i x ≥ 0` between the inner atom `i` and the outer atom `x`,
moments `m i ≥ 0` of the inner atoms. -/
structure Small (V : Type) [Fintype V] where
  I : Type
  [fI : Fintype I]
  [dI : DecidableEq I]
  k : I → I → ℝ
  l : I → V → ℝ
  m : I → ℝ
  hk : ∀ i j, 0 ≤ k i j
  hl : ∀ i x, 0 ≤ l i x
  hm : ∀ i, 0 ≤ m i
attribute [instance] Small.fI Small.dI

open Classical in
/-- the small network as a cell; its ends are the outer atoms with a bond into it, its size is the sum of its moments -/
noncomputable def Small.cell (n : Small V) : Cell V where
  I := n.I
  ends := univ.filter fun x => ∃ i, n.l i x ≠ 0
  w := fun s t => Real.exp (∑ i, ∑ j, n.k i j * (sp (t i) * sp (t j)) + ∑ i, ∑ x, n.l i x * (sp (t i) * sp (s x)))
  X := fun t => ∑ i, n.m i * sp (t i)
  size := ∑ i, n.m i
  pos := fun _ _ => Real.exp_pos _
  agree := by
    intro s s' t t'
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : ∑ i, ∑ j, n.k i j * (sp (t i) * sp (t j)) + ∑ i, ∑ j, n.k i j * (sp (t' i) * sp (t' j)) ≤
        ∑ i, ∑ j, n.k i j * (sp ((t ⊓ t') i) * sp ((t ⊓ t') j)) + ∑ i, ∑ j, n.k i j * (sp ((t ⊔ t') i) * sp ((t ⊔ t') j)) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      have := mul_le_mul_of_nonneg_left (pair_agree (t i) (t j) (t' i) (t' j)) (n.hk i j)
      simp only [Pi.inf_apply, Pi.sup_apply]
      linarith
    have h2 : ∑ i, ∑ x, n.l i x * (sp (t i) * sp (s x)) + ∑ i, ∑ x, n.l i x * (sp (t' i) * sp (s' x)) ≤
        ∑ i, ∑ x, n.l i x * (sp ((t ⊓ t') i) * sp ((s ⊓ s') x)) + ∑ i, ∑ x, n.l i x * (sp ((t ⊔ t') i) * sp ((s ⊔ s') x)) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      have := mul_le_mul_of_nonneg_left (pair_agree (t i) (s x) (t' i) (s' x)) (n.hl i x)
      simp only [Pi.inf_apply, Pi.sup_apply]
      linarith
    have h3 := add_le_add h1 h2
    refine (le_of_eq ?_).trans (h3.trans (le_of_eq ?_)) <;> exact add_add_add_comm _ _ _ _
  loc := by
    intro s s' t h
    refine congrArg Real.exp (congrArg _ (sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_))
    by_cases hx : n.l i x = 0
    · simp [hx]
    · rw [h x (by simp only [mem_filter, mem_univ, true_and]; exact ⟨i, hx⟩)]
  mono := fun t t' h => sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sp_mono (h i)) (n.hm i)
  bound := fun t => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by rw [abs_mul, sp_abs, mul_one, abs_of_nonneg (n.hm i)])

/-- **The field sandwich.** Outer atoms `V` with bonds `J ≥ 0`, any finite family of small ferromagnetic networks hung in, a field `h ≥ 0` on all outer atoms and
`h` times the moment on every inner atom. Compare with the magnet of the outer atoms alone, whose bonds are the ones that the small networks leave behind without a field.
The mean of every growing function `f` of the outer atoms lies between its mean there in the field `h` and in the field `h * (1 + load x)`. -/
theorem sandwich {C : Type} [Fintype C] (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (n : C → Small V) {h : ℝ} (hh : 0 ≤ h) (f : (V → Bool) → ℝ) (hf : Monotone f) :
    mean (bare (outer J) (fun i => (n i).cell) fun _ => h) f ≤ mean (full (outer J) (fun i => (n i).cell) h) f ∧
    mean (full (outer J) (fun i => (n i).cell) h) f ≤ mean (bare (outer J) (fun i => (n i).cell) fun x => h * (1 + load (fun i => (n i).cell) x)) f := by
  have hu : ∀ s, 0 < outer J s := fun s => Real.exp_pos _
  set c := fun i => (n i).cell
  have pf : ∀ s, 0 < full (outer J) c h s := fun s => mul_pos (mul_pos (hu s) (field_pos _ _)) (prod_pos fun i _ => (c i).out_pos _ _)
  let r : ℝ := -f fun _ => false
  have g0 : ∀ s, 0 ≤ f s + r := fun s => by have := hf (show (fun _ => false) ≤ s from fun x => Bool.false_le _); simp only [r]; linarith
  have gm : Monotone fun s => f s + r := fun s t hs => by have := hf hs; simp only; linarith
  have a := lower (outer J) hu (outer_agree J hJ) c hh _ g0 gm
  have b := upper (outer J) hu (outer_agree J hJ) c hh _ g0 gm
  rw [mean_add _ _ (bare_pos _ hu _ _), mean_add _ _ pf] at a
  rw [mean_add _ _ (bare_pos _ hu _ _), mean_add _ _ pf] at b
  exact ⟨by linarith, by linarith⟩

/-! ### A stronger bond is worth at most a field on its two ends -/

/-- **Bond against field.** Raise the strength of every bond `x y` by `e x y ≥ 0`. The mean of a growing function is then at most its mean with the old strengths, when the field
on every atom is raised by the sum of the `e` of the bonds at this atom. The fields `H` may have any sign. -/
theorem bond_field (J e : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (he : ∀ x y, 0 ≤ e x y) (H : V → ℝ) (f : (V → Bool) → ℝ) (hf : Monotone f) :
    mean (fun s => outer (fun x y => J x y + e x y) s * field H s) f ≤
    mean (fun s => outer J s * field (fun x => H x + (∑ y, e x y + ∑ y, e y x)) s) f := by
  have p1 : ∀ s, 0 < outer (fun x y => J x y + e x y) s * field H s := fun s => mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have p2 : ∀ s, 0 < outer J s * field (fun x => H x + (∑ y, e x y + ∑ y, e y x)) s := fun s => mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have ag : Agree fun s => outer (fun x y => J x y + e x y) s * field H s :=
    agree_mul (outer_agree _ fun x y => add_nonneg (hJ x y) (he x y)) (agree_field H) (fun s => (Real.exp_pos _).le) fun s => (Real.exp_pos _).le
  let g : (V → Bool) → ℝ := fun s => Real.exp (∑ x, ∑ y, e x y * (sp (s x) + sp (s y) - sp (s x) * sp (s y)))
  have one : ∀ a b a' b' : Bool, a ≤ a' → b ≤ b' → sp a + sp b - sp a * sp b ≤ sp a' + sp b' - sp a' * sp b' := by
    intro a b a' b' h1 h2
    have h3 := sp_mono h1
    have h4 := sp_mono h2
    cases a <;> cases b <;> cases a' <;> cases b' <;>
      first | (exfalso; norm_num [sp] at h3; done) | (exfalso; norm_num [sp] at h4; done) | norm_num [sp]
  have gm : Monotone g := fun s t h => Real.exp_le_exp.mpr (sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (one _ _ _ _ (h x) (h y)) (he x y))
  let r : ℝ := -f fun _ => false
  have g0 : ∀ s, 0 ≤ f s + r := fun s => by have := hf (show (fun _ => false) ≤ s from fun x => Bool.false_le _); simp only [r]; linarith
  have fm : Monotone fun s => f s + r := fun s t hs => by have := hf hs; simp only; linarith
  have key := mean_le_mul _ _ g p1 ag g0 fm (fun s => Real.exp_pos _) gm
  have eq : (fun s => outer (fun x y => J x y + e x y) s * field H s * g s) = fun s => outer J s * field (fun x => H x + (∑ y, e x y + ∑ y, e y x)) s := by
    funext s
    simp only [outer, field, g]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    have h1 : ∑ x, (H x + (∑ y, e x y + ∑ y, e y x)) * sp (s x) = ∑ x, H x * sp (s x) + (∑ x, ∑ y, e x y * sp (s x) + ∑ x, ∑ y, e x y * sp (s y)) := by
      rw [sum_comm (f := fun x y => e x y * sp (s y)), ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_mul, ← sum_mul]; ring
    rw [h1]
    simp only [mul_add, mul_sub, add_mul, sum_add_distrib, sum_sub_distrib]
    ring
  rw [eq, mean_add _ _ p1, mean_add _ _ p2] at key
  linarith

/-! ### Two magnets that enclose each other have the same exponent -/

open Filter Topology in
/-- If `A (t / c) ≤ B t ≤ A (c * t)` for small `t > 0` and `ln A / ln t` tends to `β`, then `ln B / ln t` tends to `β`. No power law is assumed. -/
theorem same_exponent (A B : ℝ → ℝ) (c r β : ℝ) (hc : 1 ≤ c) (hr : 0 < r) (hA : ∀ t, 0 < t → 0 < A t)
    (h : ∀ t, 0 < t → t < r → A (t / c) ≤ B t ∧ B t ≤ A (c * t))
    (lim : Tendsto (fun t => Real.log (A t) / Real.log t) (𝓝[>] 0) (𝓝 β)) :
    Tendsto (fun t => Real.log (B t) / Real.log t) (𝓝[>] 0) (𝓝 β) := by
  have c0 : 0 < c := by linarith
  have llog : Tendsto Real.log (𝓝[>] 0) atBot := Real.tendsto_log_nhdsGT_zero
  have scale : ∀ k : ℝ, 0 < k → Tendsto (fun t => Real.log (A (k * t)) / Real.log t) (𝓝[>] 0) (𝓝 β) := by
    intro k hk
    have m0 : Tendsto (fun t : ℝ => k * t) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ => k * t) (𝓝 0) (𝓝 (k * 0)) := (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos hk ht
    have m1 : Tendsto (fun t => Real.log (k * t) / Real.log t) (𝓝[>] 0) (𝓝 1) := by
      have h0 : Tendsto (fun t => Real.log k / Real.log t + 1) (𝓝[>] 0) (𝓝 (0 + 1)) := (tendsto_const_nhds.div_atBot llog).add tendsto_const_nhds
      rw [zero_add] at h0
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin, llog.eventually (eventually_lt_atBot 0)] with t ht hl
      rw [Real.log_mul hk.ne' (ne_of_gt ht), add_div, div_self hl.ne]
    have m2 := (lim.comp m0).mul m1
    rw [mul_one] at m2
    refine m2.congr' ?_
    filter_upwards [(llog.comp m0).eventually (eventually_lt_atBot 0)] with t hl
    simp only [Function.comp] at hl ⊢
    exact div_mul_div_cancel₀ hl.ne
  have s1 := scale c c0
  have s2 := scale (1 / c) (by positivity)
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), t < r := (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' s1 s2 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, small, llog.eventually (eventually_lt_atBot 0)] with t ht hs hl
    have ht' : 0 < t := ht
    have h1 := h t ht' hs
    have pB : 0 < B t := lt_of_lt_of_le (hA _ (div_pos ht' c0)) h1.1
    exact div_le_div_of_nonpos_of_le hl.le (Real.log_le_log pB h1.2)
  · filter_upwards [self_mem_nhdsWithin, small, llog.eventually (eventually_lt_atBot 0)] with t ht hs hl
    have ht' : 0 < t := ht
    have h1 := h t ht' hs
    have pA := hA _ (div_pos ht' c0)
    have e : 1 / c * t = t / c := by ring
    rw [e]
    exact div_le_div_of_nonpos_of_le hl.le (Real.log_le_log pA h1.1)

end Deco
#print axioms Deco.sandwich
#print axioms Deco.bond_field
#print axioms Deco.same_exponent
