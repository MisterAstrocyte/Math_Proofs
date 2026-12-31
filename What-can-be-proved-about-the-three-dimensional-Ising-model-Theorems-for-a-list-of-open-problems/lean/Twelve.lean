import Mathlib.Analysis.Complex.Polynomial.Basic

/-
  The exact coefficients of the cubic magnet, for Lean 4 with Mathlib (checked with version 4.33.0 of both). 27 December 2026.

  A box of the cubic lattice with one bond in its middle, from o = (0,0,0) to e = (1,0,0). Count the sets of n other bonds of the box in which an odd number of
  bonds meets exactly at the atoms o and e. These are the loops of the magnet that the middle bond closes.
    `Magnet.four_divides`    This number is divisible by 4, for every box and every n.
    `Magnet.twelve_divides`  Let N(X) and D(X) be the generating functions of these sets and of the sets in which every atom has an even number of bonds.
                             In the power series 3 X N / (D + X N), which is three times t (<s_o s_e> - t) / (1 - t²) for t = tanh K, every coefficient is
                             divisible by 12. (The series is given by its coefficients c n and the rule for its product with D + X N.)

  There is no `sorry`. The last lines print the axioms: only propext, Classical.choice and Quot.sound. Made with Claude, an AI model by Anthropic.
-/
set_option linter.unusedVariables false
namespace Magnet
open Finset

/-- a map f with f⁴ = 1 on a finite set, without a point that f² leaves in its place: the number of points is divisible by 4 -/
theorem four_dvd {α : Type*} [DecidableEq α] (f : α → α) :
    ∀ (n : ℕ) (S : Finset α), S.card = n → (∀ x ∈ S, f x ∈ S) → (∀ x ∈ S, f (f (f (f x))) = x) → (∀ x ∈ S, f (f x) ≠ x) → 4 ∣ S.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn h1 h4 h2
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    have a1 := h1 x hx; have a2 := h1 _ a1; have a3 := h1 _ a2
    have q0 := h4 x hx
    have d02 : f (f x) ≠ x := h2 x hx
    have d13 : f (f (f x)) ≠ f x := h2 _ a1
    have d01 : f x ≠ x := fun h => d02 (by rw [h, h])
    have d12 : f (f x) ≠ f x := fun h => d13 (by rw [h, h])
    have d03 : f (f (f x)) ≠ x := fun h => d01 (by rw [h] at q0; exact q0)
    have d23 : f (f (f x)) ≠ f (f x) := fun h => d03 (by have := congrArg f h; rw [q0] at this; exact this.symm)
    have hO : ({x, f x, f (f x), f (f (f x))} : Finset α).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [d01.symm, d02.symm, d03.symm, d12.symm, d13.symm, d23.symm]
    have hsub : ({x, f x, f (f x), f (f (f x))} : Finset α) ⊆ S := by
      intro y hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> assumption
    have hc := card_sdiff_add_card_eq_card hsub
    have := ih (S \ {x, f x, f (f x), f (f (f x))}).card (by omega) _ rfl ?_ (fun y hy => h4 y (mem_sdiff.mp hy).1) (fun y hy => h2 y (mem_sdiff.mp hy).1)
    · omega
    · intro y hy
      obtain ⟨hyS, hyO⟩ := mem_sdiff.mp hy
      refine mem_sdiff.mpr ⟨h1 y hyS, fun h => hyO ?_⟩
      have qy := h4 y hyS
      simp only [mem_insert, mem_singleton] at h ⊢
      rcases h with h | h | h | h
      · right; right; right; rw [h] at qy; exact qy.symm
      · left; rw [h, q0] at qy; exact qy.symm
      · right; left; rw [h, q0] at qy; exact qy.symm
      · right; right; left; rw [h, q0] at qy; exact qy.symm

abbrev P := ℤ × ℤ × ℤ
/-- neighbours in the cubic lattice -/
def near (p q : P) : Prop := |p.1 - q.1| + |p.2.1 - q.2.1| + |p.2.2 - q.2.2| = 1
instance : DecidableRel near := fun _ _ => inferInstanceAs (Decidable (_ = _))
/-- the quarter turn around the axis through o and e -/
def rot (p : P) : P := (p.1, -p.2.2, p.2.1)
def o : P := (0, 0, 0)
def e : P := (1, 0, 0)
/-- the box: L + 1 atoms on each side of the middle bond, and M atoms in the four directions across -/
noncomputable def box (L M : ℕ) : Finset P := Icc (-(L : ℤ), -(M : ℤ), -(M : ℤ)) ((L : ℤ) + 1, (M : ℤ), (M : ℤ))
/-- all bonds of the box except the middle one -/
noncomputable def bonds (L M : ℕ) : Finset (Sym2 P) := (((box L M ×ˢ box L M).filter fun p => near p.1 p.2).image fun p => s(p.1, p.2)).erase s(o, e)
/-- the number of bonds of η that meet at v -/
def ends (η : Finset (Sym2 P)) (v : P) : ℕ := (η.filter fun b => v ∈ b).card
/-- sets of bonds with an odd number of bonds exactly at o and e, and with an even number at every atom -/
noncomputable def paths (L M : ℕ) : Finset (Finset (Sym2 P)) := (bonds L M).powerset.filter fun η => ∀ v ∈ box L M, Odd (ends η v) ↔ v = o ∨ v = e
noncomputable def loops (L M : ℕ) : Finset (Finset (Sym2 P)) := (bonds L M).powerset.filter fun η => ∀ v ∈ box L M, Even (ends η v)

theorem mem_box (L M : ℕ) (p : P) : p ∈ box L M ↔ (-(L : ℤ) ≤ p.1 ∧ p.1 ≤ L + 1) ∧ (-(M : ℤ) ≤ p.2.1 ∧ p.2.1 ≤ M) ∧ (-(M : ℤ) ≤ p.2.2 ∧ p.2.2 ≤ M) := by
  obtain ⟨x, y, z⟩ := p
  simp only [box, mem_Icc, Prod.mk_le_mk]; tauto

theorem mem_bonds (L M : ℕ) (p q : P) : s(p, q) ∈ bonds L M ↔ p ∈ box L M ∧ q ∈ box L M ∧ near p q ∧ s(p, q) ≠ s(o, e) := by
  have hs : ∀ a b : P, near a b → near b a := by intro a b h; unfold near at *; rw [abs_sub_comm b.1, abs_sub_comm b.2.1, abs_sub_comm b.2.2]; exact h
  simp only [bonds, mem_erase, mem_image, mem_filter, mem_product]
  constructor
  · rintro ⟨h1, ⟨a, b⟩, ⟨⟨ha, hb⟩, hn⟩, h⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, hn, h1⟩
    · exact ⟨hb, ha, hs _ _ hn, h1⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h4, (p, q), ⟨⟨h1, h2⟩, h3⟩, rfl⟩

attribute [irreducible] box bonds

theorem rot_inj : Function.Injective rot := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
  simp only [rot, Prod.mk.injEq, neg_inj] at h
  obtain ⟨h1, h2, h3⟩ := h; subst h1 h2 h3; rfl
theorem rot4 (p : P) : rot (rot (rot (rot p))) = p := by simp [rot]
theorem rot_box (L M : ℕ) (p : P) (h : p ∈ box L M) : rot p ∈ box L M := by
  rw [mem_box] at *; simp only [rot]; omega
theorem near_rot (p q : P) (h : near p q) : near (rot p) (rot q) := by
  unfold near at *; simp only [rot]
  have : |-p.2.2 - -q.2.2| = |p.2.2 - q.2.2| := by rw [← abs_neg]; congr 1; ring
  rw [this]; linarith

/-- the quarter turn of a set of bonds -/
def turn (η : Finset (Sym2 P)) : Finset (Sym2 P) := η.image (Sym2.map rot)
theorem turn4 (η : Finset (Sym2 P)) : turn (turn (turn (turn η))) = η := by
  have h : ∀ b : Sym2 P, Sym2.map rot (Sym2.map rot (Sym2.map rot (Sym2.map rot b))) = b := by
    intro b; induction b with | _ p q => simp [rot4]
  unfold turn; ext b
  simp only [mem_image, exists_exists_and_eq_and, h, exists_eq_right]
theorem map_inj : Function.Injective (Sym2.map rot) := Sym2.map.injective rot_inj
theorem turn_card (η : Finset (Sym2 P)) : (turn η).card = η.card := card_image_of_injective _ map_inj
theorem turn_ends (η : Finset (Sym2 P)) (v : P) : ends (turn η) (rot v) = ends η v := by
  unfold ends turn
  rw [filter_image, card_image_of_injective _ map_inj]
  congr 1; ext b
  simp only [mem_filter, Sym2.mem_map, and_congr_right_iff]
  intro _
  exact ⟨fun ⟨a, ha, h⟩ => rot_inj h ▸ ha, fun h => ⟨v, h, rfl⟩⟩
theorem turn_bonds (L M : ℕ) (b : Sym2 P) (h : b ∈ bonds L M) : Sym2.map rot b ∈ bonds L M := by
  induction b with | _ p q =>
  rw [Sym2.map_mk, mem_bonds] at *
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨rot_box L M p h1, rot_box L M q h2, near_rot p q h3, fun h5 => h4 (map_inj ?_)⟩
  rw [Sym2.map_mk, h5]; rfl
theorem turn_paths (L M : ℕ) (η : Finset (Sym2 P)) (h : η ∈ paths L M) : turn η ∈ paths L M := by
  obtain ⟨h1, h2⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨mem_powerset.mpr fun b hb => ?_, fun v hv => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := mem_image.mp hb; exact turn_bonds L M a (mem_powerset.mp h1 ha)
  · have hv' : rot (rot (rot v)) ∈ box L M := rot_box _ _ _ (rot_box _ _ _ (rot_box _ _ _ hv))
    have hr : rot (rot (rot (rot v))) = v := rot4 v
    have h3 := h2 _ hv'
    rw [← turn_ends, hr] at h3
    rw [h3]
    constructor
    · rintro (h | h)
      · left; rw [← hr, h]; rfl
      · right; rw [← hr, h]; rfl
    · rintro (rfl | rfl)
      · left; rfl
      · right; rfl

/-- the six bonds at an atom of the axis -/
theorem six (L M : ℕ) (η : Finset (Sym2 P)) (h : η ⊆ bonds L M) (k : ℤ) :
    ends η (k, 0, 0) = (if s(((k, 0, 0) : P), (k + 1, 0, 0)) ∈ η then 1 else 0) + ((if s(((k, 0, 0) : P), (k - 1, 0, 0)) ∈ η then 1 else 0)
      + ((if s(((k, 0, 0) : P), (k, 1, 0)) ∈ η then 1 else 0) + ((if s(((k, 0, 0) : P), (k, -1, 0)) ∈ η then 1 else 0)
      + ((if s(((k, 0, 0) : P), (k, 0, 1)) ∈ η then 1 else 0) + (if s(((k, 0, 0) : P), (k, 0, -1)) ∈ η then 1 else 0))))) := by
  have key : η.filter (fun b => ((k, 0, 0) : P) ∈ b) = ({s(((k, 0, 0) : P), (k + 1, 0, 0)), s(((k, 0, 0) : P), (k - 1, 0, 0)), s(((k, 0, 0) : P), (k, 1, 0)),
      s(((k, 0, 0) : P), (k, -1, 0)), s(((k, 0, 0) : P), (k, 0, 1)), s(((k, 0, 0) : P), (k, 0, -1))} : Finset (Sym2 P)).filter (fun b => b ∈ η) := by
    ext b
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1⟩
      obtain ⟨⟨x, y, z⟩, rfl⟩ := Sym2.mem_iff_exists.mp h2
      have h3 := ((mem_bonds L M _ _).mp (h h1)).2.2.1
      unfold near at h3; simp only at h3
      have hx := abs_nonneg (k - x); have hy := abs_nonneg (0 - y); have hz := abs_nonneg (0 - z)
      have c : (|k - x| = 1 ∧ |0 - y| = 0 ∧ |0 - z| = 0) ∨ (|k - x| = 0 ∧ |0 - y| = 1 ∧ |0 - z| = 0) ∨ (|k - x| = 0 ∧ |0 - y| = 0 ∧ |0 - z| = 1) := by omega
      rcases c with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
      · have hy' : y = 0 := by have := abs_eq_zero.mp b; omega
        have hz' : z = 0 := by have := abs_eq_zero.mp c; omega
        subst hy' hz'
        rcases (abs_eq (by norm_num)).mp a with a | a
        · right; left; have : x = k - 1 := by omega
          rw [this]
        · left; have : x = k + 1 := by omega
          rw [this]
      · have hx' : x = k := by have := abs_eq_zero.mp a; omega
        have hz' : z = 0 := by have := abs_eq_zero.mp c; omega
        subst hx' hz'
        rcases (abs_eq (by norm_num)).mp b with b | b
        · right; right; right; left; have : y = -1 := by omega
          rw [this]
        · right; right; left; have : y = 1 := by omega
          rw [this]
      · have hx' : x = k := by have := abs_eq_zero.mp a; omega
        have hy' : y = 0 := by have := abs_eq_zero.mp b; omega
        subst hx' hy'
        rcases (abs_eq (by norm_num)).mp c with c | c
        · right; right; right; right; right; have : z = -1 := by omega
          rw [this]
        · right; right; right; right; left; have : z = 1 := by omega
          rw [this]
    · rintro ⟨h1, h2⟩
      refine ⟨h2, ?_⟩
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Sym2.mem_mk_left _ _
  unfold ends
  rw [key, card_filter, sum_insert, sum_insert, sum_insert, sum_insert, sum_insert, sum_singleton] <;>
    simp [Sym2.eq_iff, Prod.ext_iff] <;> omega

/-- no such set stays in its place under a half turn -/
theorem no_half_turn (L M : ℕ) (hM : 0 < M) (η : Finset (Sym2 P)) (h : η ∈ paths L M) : turn (turn η) ≠ η := by
  intro ht
  obtain ⟨h1, h2⟩ := mem_filter.mp h
  have hsub := mem_powerset.mp h1
  have half : ∀ b, b ∈ η → Sym2.map rot (Sym2.map rot b) ∈ η := fun b hb => by
    have : Sym2.map rot (Sym2.map rot b) ∈ turn (turn η) := mem_image_of_mem _ (mem_image_of_mem _ hb)
    rw [ht] at this; exact this
  -- the bonds across the axis come in pairs
  have py : ∀ k : ℤ, s(((k, 0, 0) : P), (k, 1, 0)) ∈ η ↔ s(((k, 0, 0) : P), (k, -1, 0)) ∈ η := by
    intro k; constructor <;> intro hk <;> have := half _ hk <;> simpa [rot] using this
  have pz : ∀ k : ℤ, s(((k, 0, 0) : P), (k, 0, 1)) ∈ η ↔ s(((k, 0, 0) : P), (k, 0, -1)) ∈ η := by
    intro k; constructor <;> intro hk <;> have := half _ hk <;> simpa [rot] using this
  have parity : ∀ k : ℤ, Odd (ends η (k, 0, 0)) ↔
      ¬ (s(((k, 0, 0) : P), (k + 1, 0, 0)) ∈ η ↔ s(((k, 0, 0) : P), (k - 1, 0, 0)) ∈ η) := by
    intro k
    rw [six L M η hsub k]
    simp only [py k, pz k]
    by_cases a : s(((k, 0, 0) : P), (k + 1, 0, 0)) ∈ η <;> by_cases b : s(((k, 0, 0) : P), (k - 1, 0, 0)) ∈ η <;>
      by_cases c : s(((k, 0, 0) : P), (k, -1, 0)) ∈ η <;> by_cases d : s(((k, 0, 0) : P), (k, 0, -1)) ∈ η <;> simp [a, b, c, d] <;> decide
  -- so the left bond of every atom from o to the end of the box is in η
  have left : ∀ j : ℕ, j ≤ L → s(((-(j : ℤ), 0, 0) : P), (-(j : ℤ) - 1, 0, 0)) ∈ η := by
    intro j
    induction j with
    | zero =>
      intro _
      have hb : ((0, 0, 0) : P) ∈ box L M := by rw [mem_box]; simp; omega
      have ho := (h2 _ hb).mpr (Or.inl rfl)
      rw [parity 0] at ho
      have hn : s(((0, 0, 0) : P), ((0 : ℤ) + 1, 0, 0)) ∉ η := by
        intro hc
        have := ((mem_bonds L M _ _).mp (hsub hc)).2.2.2
        apply this; simp [o, e]
      have : s(((0, 0, 0) : P), ((0 : ℤ) - 1, 0, 0)) ∈ η := by tauto
      simpa using this
    | succ j ih =>
      intro hj
      have h3 := ih (by omega)
      have hb : ((-((j + 1 : ℕ) : ℤ), 0, 0) : P) ∈ box L M := by rw [mem_box]; push_cast; simp; omega
      have hne : ¬ (((-((j + 1 : ℕ) : ℤ), 0, 0) : P) = o ∨ ((-((j + 1 : ℕ) : ℤ), 0, 0) : P) = e) := by
        simp only [o, e, Prod.mk.injEq]; push_cast; omega
      have ho := mt (h2 _ hb).mp hne
      rw [parity] at ho
      have hr : s(((-((j + 1 : ℕ) : ℤ), 0, 0) : P), (-((j + 1 : ℕ) : ℤ) + 1, 0, 0)) ∈ η := by
        rw [Sym2.eq_swap]
        have e1 : (-((j + 1 : ℕ) : ℤ) + 1) = -(j : ℤ) := by push_cast; ring
        have e2 : (-((j + 1 : ℕ) : ℤ)) = -(j : ℤ) - 1 := by push_cast; ring
        rw [e1, e2]; exact h3
      tauto
  have h5 := left L le_rfl
  have h6 := ((mem_bonds L M _ _).mp (hsub h5)).2.1
  rw [mem_box] at h6; simp at h6

/-- THE NUMBER OF PATTERNS IS DIVISIBLE BY 4, for every box and every number n of bonds -/
theorem four_divides (L M : ℕ) (hM : 0 < M) (n : ℕ) : 4 ∣ ((paths L M).filter fun η => η.card = n).card := by
  refine four_dvd turn _ _ rfl (fun η h => ?_) (fun η _ => turn4 η) (fun η h => no_half_turn L M hM η (mem_filter.mp h).1)
  obtain ⟨h1, h2⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨turn_paths L M η h1, by rw [turn_card]; exact h2⟩

open Polynomial in
/-- the generating functions of the patterns and of the closed loops -/
noncomputable def pathPoly (L M : ℕ) : Polynomial ℤ := ∑ η ∈ paths L M, (X : Polynomial ℤ) ^ η.card
open Polynomial in
noncomputable def loopPoly (L M : ℕ) : Polynomial ℤ := ∑ η ∈ loops L M, (X : Polynomial ℤ) ^ η.card

open Polynomial in
theorem coeff_count (S : Finset (Finset (Sym2 P))) (n : ℕ) : (∑ η ∈ S, (X : Polynomial ℤ) ^ η.card).coeff n = ((S.filter fun η => η.card = n).card : ℤ) := by
  rw [finsetSum_coeff, card_filter]; push_cast
  refine sum_congr rfl fun η _ => ?_
  rw [coeff_X_pow]; simp only [eq_comm]

open Polynomial in
/-- EVERY COEFFICIENT IS DIVISIBLE BY 12: c is the power series 3 X N / (D + X N) -/
theorem twelve_divides (L M : ℕ) (hM : 0 < M) (c : ℕ → ℤ)
    (hc : ∀ n, ∑ p ∈ antidiagonal n, c p.1 * (loopPoly L M + X * pathPoly L M).coeff p.2 = (3 * X * pathPoly L M).coeff n) (n : ℕ) : 12 ∣ c n := by
  have hN : ∀ m, (4 : ℤ) ∣ (pathPoly L M).coeff m := by
    intro m; unfold pathPoly; rw [coeff_count]; exact_mod_cast four_divides L M hM m
  have h0 : (loopPoly L M + X * pathPoly L M).coeff 0 = 1 := by
    rw [coeff_add, mul_coeff_zero, coeff_X_zero, zero_mul, add_zero]
    unfold loopPoly; rw [coeff_count]
    have : (loops L M).filter (fun η => η.card = 0) = {∅} := by
      ext η; simp only [mem_filter, card_eq_zero, mem_singleton, loops, mem_powerset]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨⟨empty_subset _, fun v _ => by simp [ends]⟩, rfl⟩
    rw [this]; simp
  have hR : ∀ m, (12 : ℤ) ∣ (3 * X * pathPoly L M).coeff m := by
    intro m
    rw [mul_assoc, show (3 : Polynomial ℤ) = C 3 by simp, coeff_C_mul]
    cases m with
    | zero => simp
    | succ m => rw [coeff_X_mul]; obtain ⟨q, hq⟩ := hN m; exact ⟨q, by rw [hq]; ring⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := hc n
    have h1 := sum_erase_add (antidiagonal n) (fun p => c p.1 * (loopPoly L M + X * pathPoly L M).coeff p.2) (mem_antidiagonal.mpr (add_zero n) : ((n, 0) : ℕ × ℕ) ∈ _)
    rw [h, h0, mul_one] at h1
    have h2 : (12 : ℤ) ∣ ∑ p ∈ (antidiagonal n).erase (n, 0), c p.1 * (loopPoly L M + X * pathPoly L M).coeff p.2 := by
      refine dvd_sum fun p hp => Dvd.dvd.mul_right (ih p.1 ?_) _
      obtain ⟨h3, h4⟩ := mem_erase.mp hp
      have h5 := mem_antidiagonal.mp h4
      have : p.2 ≠ 0 := fun h6 => h3 (Prod.ext (by simp; omega) h6)
      omega
    have h3 := hR n
    rw [← h1] at h3
    exact (dvd_add_right h2).mp h3
end Magnet
#print axioms Magnet.four_divides
#print axioms Magnet.twelve_divides
