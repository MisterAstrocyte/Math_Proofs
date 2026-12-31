import WarmTest

/-!
# The exits of a finite set at the critical temperature

This file belongs to the paper "A closed fence for the magnetization of the Ising magnet in space" by Viet Dang, Dresden, 28 December 2026.

Take a finite set `S` of atoms of the lattice `ℤⁿ` and an atom `a` of `S`. For every way to leave `S`, from an atom `w` of `S` to a neighbour outside of `S`,
write down the correlation `⟨σ_a σ_w⟩` of the magnet on `S` alone. The sum of these numbers is `exitSum t S a`, with `t = tanh K`.

* `Magnet.exits_ge`   Suppose that at the temperature given by `t` the sums of all correlations of an atom are not bounded (this is so at the critical
  temperature), and that no two neighbours in any finite piece of the lattice have a correlation above `g`. Then every finite set `S`, seen from any
  of its atoms, has exits of at least `(1 - t g) / (t (1 - t))`, at this temperature and at every lower one.

It uses `Magnet.finite_test` from the file WarmTest.lean. There is no `sorry`; the last line prints the axioms. Made with Claude, an AI model by Anthropic.
-/

open Finset

namespace Magnet

variable {n : ℕ} {t : ℝ}

/-- The number of neighbours of the atom `w` outside of `S`. -/
def out (S : Finset (Zd n)) (w : Zd n) : ℕ := #{ε : Dir n | w + step ε ∉ S}

/-- **The exits of `S`, seen from `a`:** the sum over all ways to leave `S` of the correlation between `a` and the last atom in `S`. -/
noncomputable def exitSum (t : ℝ) (S : Finset (Zd n)) (a : S) : ℝ := ∑ w : S, out S w.1 * G t (bonds S) a w

/-- The bonds of `S` without the bond between `x` and `y`. -/
def cutBonds (S : Finset (Zd n)) (x y : Zd n) : Finset (Sym2 S) := (bonds S).filter fun e => e.map Subtype.val ≠ s(x, y)

/-- The number of ways to leave `S` at `w`, where the way from `y` to `x` does not count. -/
def waysAt (S : Finset (Zd n)) (x y w : Zd n) : ℕ := #{ε : Dir n | w + step ε ∉ S ∧ ¬ (w = y ∧ w + step ε = x)}

theorem mem_cutBonds {S : Finset (Zd n)} {x y : Zd n} {u v : S} : s(u, v) ∈ cutBonds S x y ↔ Nb u.1 v.1 ∧ s(u.1, v.1) ≠ s(x, y) := by
  rw [cutBonds, Finset.mem_filter, mem_bonds, Sym2.map_mk]

/-- The finite test looks the same from every atom `y` and for every missing bond at `y`. -/
theorem test_turn (ht : 0 ≤ t) (S : Finset (Zd n)) (i₀ : Fin n) (δ : Dir n) (x : Zd n) (y : S) (hy : y.1 = x + step δ) :
    ∃ (B : Finset (Zd n)) (h0 : (0 : Zd n) ∈ B), test t B h0 i₀ = ∑ w : S, waysAt S x y.1 w.1 * (t * G t (cutBonds S x y.1) y w) := by
  set h : Zd n → Zd n := turn i₀ δ y.1 with hh
  have hinj : Function.Injective h := turn_injective _ _ _
  have hy0 : h y.1 = 0 := turn_self _ _ _
  have hx0 : h x = step (i₀, -1) := by rw [hh, hy]; exact turn_back _ _ _
  have hst : ∀ v ε, h (v + step ε) = h v + step (turnDir i₀ δ ε) := fun v ε => turn_step _ _ _ _ _
  have hsurj : Function.Surjective (turnDir i₀ δ) := Finite.surjective_of_injective (turnDir_injective i₀ δ)
  have hnb : ∀ u v, Nb (h u) (h v) ↔ Nb u v := by
    intro u v
    constructor
    · rintro ⟨ε', h1⟩
      obtain ⟨ε, rfl⟩ := hsurj ε'
      exact ⟨ε, hinj (by rw [h1, hst])⟩
    · rintro ⟨ε, rfl⟩; exact ⟨_, hst u ε⟩
  let B := S.image h
  have hB : ∀ v, h v ∈ B ↔ v ∈ S := fun v => by
    constructor
    · intro h1
      obtain ⟨u, hu, huv⟩ := Finset.mem_image.1 h1
      exact hinj huv ▸ hu
    · exact fun h1 => Finset.mem_image_of_mem h h1
  have h0 : (0 : Zd n) ∈ B := by rw [← hy0, hB]; exact y.2
  let ψ : S → B := fun u => ⟨h u.1, (hB _).2 u.2⟩
  have hψ : Function.Injective ψ := fun u v huv => Subtype.ext (hinj (congrArg Subtype.val huv))
  have hψs : Function.Surjective ψ := by
    rintro ⟨w, hw⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
    exact ⟨⟨u, hu⟩, rfl⟩
  have hψy : ψ y = ⟨0, h0⟩ := Subtype.ext hy0
  have hbonds : blockBonds B i₀ = (cutBonds S x y.1).image (Sym2.map ψ) := by
    ext e
    induction e using Sym2.ind with
    | _ p q =>
      obtain ⟨u, rfl⟩ := hψs p
      obtain ⟨v, rfl⟩ := hψs q
      have h1 : s(ψ u, ψ v) ∈ (cutBonds S x y.1).image (Sym2.map ψ) ↔ s(u, v) ∈ cutBonds S x y.1 := by
        rw [← Sym2.map_mk, Finset.mem_image]
        constructor
        · rintro ⟨f, hf, hfe⟩; exact Sym2.map.injective hψ hfe ▸ hf
        · intro hf; exact ⟨_, hf, rfl⟩
      rw [h1, mem_cutBonds, blockBonds, Finset.mem_filter, mem_bonds, Sym2.map_mk]
      refine and_congr (hnb _ _) (not_congr ?_)
      show s(h u.1, h v.1) = s(0, step (i₀, -1)) ↔ _
      rw [← hy0, ← hx0, Sym2.eq_iff, Sym2.eq_iff, hinj.eq_iff, hinj.eq_iff, hinj.eq_iff, hinj.eq_iff]
      exact or_comm
  refine ⟨B, h0, ?_⟩
  rw [test, ← Function.Bijective.sum_comp ⟨hψ, hψs⟩]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hG : G t (blockBonds B i₀) ⟨0, h0⟩ (ψ u) = G t (cutBonds S x y.1) y u := by rw [← hψy, hbonds, G_map ht hψ]
  have hw : ways B i₀ (ψ u).1 = waysAt S x y.1 u.1 := by
    symm
    refine Finset.card_bij (fun ε _ => turnDir i₀ δ ε) (fun ε hε => ?_) (fun ε _ ε' _ he => turnDir_injective _ _ he) (fun ε' hε' => ?_)
    · obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hε).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
      · show h u.1 + _ ∉ B
        rw [← hst, hB]; exact h1
      · rintro ⟨h3, h4⟩
        have h5 : u.1 = y.1 := hinj ((show h u.1 = 0 from h3).trans hy0.symm)
        refine h2 ⟨h5, hinj ?_⟩
        rw [hst, h4, hx0, show h u.1 = 0 from h3, zero_add]
    · obtain ⟨ε, rfl⟩ := hsurj ε'
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hε').2
      refine ⟨ε, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
      · have h1' : h u.1 + step (turnDir i₀ δ ε) ∉ B := h1
        rwa [← hst, hB] at h1'
      · rintro ⟨h3, h4⟩
        have h5 : h u.1 = 0 := by rw [h3, hy0]
        refine h2 ⟨h5, step_injective ?_⟩
        have h6 := hst u.1 ε
        rw [h4, hx0, h5, zero_add] at h6
        exact h6.symm
  rw [hG, hw]

/-- Where the sums of the correlations are not bounded, no block passes the finite test, seen from any atom and with any missing bond at it. -/
theorem no_test (ht : 0 ≤ t) (ht1 : t ≤ 1) (i₀ : Fin n) (hχ : ¬ ∃ C : ℝ, ∀ (A : Finset (Zd n)) (a : A), ∑ z, G t (bonds A) a z ≤ C)
    (S : Finset (Zd n)) (δ : Dir n) (x : Zd n) (y : S) (hy : y.1 = x + step δ) :
    1 ≤ ∑ w : S, waysAt S x y.1 w.1 * (t * G t (cutBonds S x y.1) y w) := by
  obtain ⟨B, h0, hB⟩ := test_turn ht S i₀ δ x y hy
  rw [← hB]
  by_contra h
  exact hχ ⟨_, fun A a => finite_test ht le_rfl ht1 B h0 i₀ (not_le.1 h) A a⟩

/-- A single bond already gives the correlation `t`. -/
theorem le_nb (ht : 0 ≤ t) (ht1 : t ≤ 1) (A : Finset (Zd n)) (x y : A) (h : Nb x.1 y.1) : t ≤ G t (bonds A) x y := by
  have hne : x ≠ y := fun he => not_Nb_self _ (he ▸ h)
  have h1 := G_step (E := (∅ : Finset (Sym2 A))) ht (Finset.notMem_empty s(x, y)) y
  rw [G_self _ ht, G_isolated ∅ x y (fun e he => absurd he (Finset.notMem_empty e)) hne] at h1
  have h2 := G_mono ht ht1 (E := insert s(x, y) ∅) (F := bonds A)
    (Finset.insert_subset_iff.2 ⟨mem_bonds.2 h, Finset.empty_subset _⟩) x y
  rw [h1] at h2
  simpa using h2

/-- **Every finite set has at least `(1 - t g) / (t (1 - t))` exits** at a temperature at which the sums of the correlations are not bounded, and at every
lower temperature `t' ≥ t`. Here `g` is any number that no correlation of two neighbours exceeds at `t`. -/
theorem exits_ge (ht : 0 < t) (ht1 : t < 1) (i₀ : Fin n) (hχ : ¬ ∃ C : ℝ, ∀ (A : Finset (Zd n)) (a : A), ∑ z, G t (bonds A) a z ≤ C)
    {g : ℝ} (hg1 : g ≤ 1) (hg : ∀ (A : Finset (Zd n)) (x y : A), Nb x.1 y.1 → G t (bonds A) x y ≤ g)
    (S : Finset (Zd n)) (a : S) {t' : ℝ} (htt : t ≤ t') (ht1' : t' ≤ 1) : (1 - t * g) / (t * (1 - t)) ≤ exitSum t' S a := by
  -- colder: every correlation grows
  have hcold : exitSum t S a ≤ exitSum t' S a :=
    Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (G_mono_t _ ht.le htt ht1' a w) (Nat.cast_nonneg _)
  refine le_trans ?_ hcold
  have htg : t * g < 1 := by nlinarith
  -- `t ≤ g`, from a piece with two atoms
  have hgt : t ≤ g := by
    let A : Finset (Zd n) := {a.1, a.1 + step (i₀, 1)}
    have h1 : a.1 ∈ A := by simp [A]
    have h2 : a.1 + step (i₀, 1) ∈ A := by simp [A]
    exact (le_nb ht.le ht1.le A ⟨_, h1⟩ ⟨_, h2⟩ ⟨_, rfl⟩).trans (hg A _ _ ⟨_, rfl⟩)
  rw [div_le_iff₀ (mul_pos ht (by linarith))]
  by_cases hcase : ∃ δ : Dir n, a.1 + step δ ∉ S
  · -- Case A: a neighbour of `a` is not in `S`
    obtain ⟨⟨i, s⟩, hδ⟩ := hcase
    set x := a.1 + step (i, s) with hx
    have hy : a.1 = x + step (i, -s) := by rw [hx, step_neg]; abel
    have h1 := no_test ht.le ht1.le i₀ hχ S (i, -s) x a hy
    have hb : cutBonds S x a.1 = bonds S := by
      refine Finset.filter_true_of_mem fun e _ he => ?_
      have : x ∈ e.map Subtype.val := by rw [he]; exact Sym2.mem_mk_left _ _
      obtain ⟨u, _, hu⟩ := Sym2.mem_map.1 this
      exact hδ (hu ▸ u.2)
    have hw : ∀ w : S, (out S w.1 : ℝ) = waysAt S x a.1 w.1 + if w = a then 1 else 0 := by
      intro w
      split_ifs with hwa
      · subst hwa
        have : (univ.filter fun ε : Dir n => w.1 + step ε ∉ S) =
            insert (i, s) (univ.filter fun ε : Dir n => w.1 + step ε ∉ S ∧ ¬ (w.1 = w.1 ∧ w.1 + step ε = x)) := by
          ext ε
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro h2
            by_cases h3 : w.1 + step ε = x
            · left; exact step_injective (add_left_cancel (h3.trans hx))
            · right; exact ⟨h2, h3⟩
          · rintro (rfl | h2)
            · exact hδ
            · exact h2.1
        rw [out, waysAt, this, Finset.card_insert_of_notMem (by simp [hx])]
        push_cast; ring
      · rw [add_zero, out, waysAt]
        congr 2
        ext ε
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h2 => ⟨h2, fun h3 => hwa (Subtype.ext h3.1)⟩, fun h2 => h2.1⟩
    rw [hb] at h1
    have h2 : exitSum t S a * t = ∑ w : S, waysAt S x a.1 w.1 * (t * G t (bonds S) a w) + t := by
      have h3 : ∀ w : S, (out S w.1 : ℝ) * G t (bonds S) a w = waysAt S x a.1 w.1 * G t (bonds S) a w + if w = a then 1 else 0 := by
        intro w
        rw [hw w]
        split_ifs with hwa
        · rw [hwa, G_self _ ht.le]; ring
        · ring
      rw [exitSum, Finset.sum_congr rfl fun w _ => h3 w, Finset.sum_add_distrib, Finset.sum_ite_eq' univ a, if_pos (Finset.mem_univ _), add_mul,
        one_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun w _ => by ring
    have h4 : 1 + t ≤ exitSum t S a * t := by rw [h2]; linarith
    nlinarith [mul_le_mul_of_nonneg_right h4 (by linarith : (0:ℝ) ≤ 1 - t), mul_nonneg ht.le (sub_nonneg.2 hgt)]
  · -- Case B: all neighbours of `a` are in `S`
    push Not at hcase
    set z : S := ⟨a.1 + step (i₀, 1), hcase _⟩ with hz
    have hnb : Nb a.1 z.1 := ⟨(i₀, 1), rfl⟩
    set F := cutBonds S z.1 a.1 with hF
    have hF' : cutBonds S a.1 z.1 = F := by rw [hF, cutBonds, cutBonds, Sym2.eq_swap]
    have hP := no_test ht.le ht1.le i₀ hχ S (i₀, -1) z.1 a (by rw [hz, step_neg]; simp)
    have hQ := no_test ht.le ht1.le i₀ hχ S (i₀, 1) a.1 z rfl
    rw [hF'] at hQ
    have hway : ∀ (p q : S) (w : S), waysAt S p.1 q.1 w.1 = out S w.1 := by
      intro p q w
      rw [waysAt, out]
      congr 1
      ext ε
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h2 => h2.1, fun h2 => ⟨h2, fun h3 => h2 (h3.2 ▸ p.2)⟩⟩
    simp only [hway] at hP hQ
    have hmem : s(a, z) ∉ F := fun h => (mem_cutBonds.1 h).2 Sym2.eq_swap
    have hins : bonds S = insert s(a, z) F := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        rw [Finset.mem_insert, hF, mem_cutBonds, mem_bonds]
        constructor
        · intro h2
          by_cases h3 : s(u.1, v.1) = s(z.1, a.1)
          · left
            rw [Sym2.eq_iff] at h3 ⊢
            rcases h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
            · right; exact ⟨Subtype.ext h4, Subtype.ext h5⟩
            · left; exact ⟨Subtype.ext h4, Subtype.ext h5⟩
          · right; exact ⟨h2, h3⟩
        · rintro (h2 | h2)
          · rw [Sym2.eq_iff] at h2
            rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnb
            · exact hnb.symm
          · exact h2.1
    set g₁ := G t F a z with hg₁
    have hg₁0 : 0 ≤ g₁ := G_nonneg _ ht.le _ _
    have hD : 0 < 1 + t * g₁ := by have := mul_nonneg ht.le hg₁0; linarith
    -- the identity for one bond, summed over the exits
    have hsum : exitSum t S a * t * (1 + t * g₁) =
        ∑ w : S, out S w.1 * (t * G t F a w) + t * ∑ w : S, out S w.1 * (t * G t F z w) := by
      rw [exitSum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hins, G_step F ht.le hmem w, ← hg₁]
      field_simp
    have h5 : (g₁ + t) / (1 + t * g₁) ≤ g := by
      have h6 := hg S a z hnb
      rwa [hins, G_step F ht.le hmem z, G_self _ ht.le, mul_one, ← hg₁] at h6
    rw [div_le_iff₀ hD] at h5
    have h7 : 1 + t ≤ exitSum t S a * t * (1 + t * g₁) := by rw [hsum]; nlinarith
    -- (1 + t g₁)(1 - t g) ≤ 1 - t²
    have h8 : (1 + t * g₁) * (1 - t * g) ≤ (1 + t) * (1 - t) := by nlinarith
    have h9 : (1 + t * g₁) * (1 - t * g) ≤ (1 + t * g₁) * (exitSum t S a * (t * (1 - t))) := by
      calc (1 + t * g₁) * (1 - t * g) ≤ (1 + t) * (1 - t) := h8
        _ ≤ (exitSum t S a * t * (1 + t * g₁)) * (1 - t) := mul_le_mul_of_nonneg_right h7 (by linarith)
        _ = _ := by ring
    exact le_of_mul_le_mul_left h9 hD

end Magnet

#print axioms Magnet.exits_ge
