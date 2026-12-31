/-
Finite sets of cells of the cubic lattice Z^3: the volume and the surface.
Belongs to the paper "In a field, the Ising magnet in space obeys no algebraic differential equation in the temperature"
(Viet Dang, 28 December 2026).  Made with Claude, an AI model by Anthropic.
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Finset

namespace Droplets

/-- a cell of Z^3 -/
abbrev Cell := ℤ × ℤ × ℤ

/-- number of pairs of neighbouring cells of `A` in direction 1, 2, 3 -/
def pairs1 (A : Finset Cell) : ℕ := (A.filter fun p => (p.1 + 1, p.2.1, p.2.2) ∈ A).card
def pairs2 (A : Finset Cell) : ℕ := (A.filter fun p => (p.1, p.2.1 + 1, p.2.2) ∈ A).card
def pairs3 (A : Finset Cell) : ℕ := (A.filter fun p => (p.1, p.2.1, p.2.2 + 1) ∈ A).card

/-- half the surface: `k(A) = 3 |A| - (number of pairs of neighbours in A)` -/
def k (A : Finset Cell) : ℤ := 3 * (A.card : ℤ) - pairs1 A - pairs2 A - pairs3 A

/-- the three projections (shadows) -/
def shadow1 (A : Finset Cell) : Finset (ℤ × ℤ) := A.image fun p => (p.2.1, p.2.2)
def shadow2 (A : Finset Cell) : Finset (ℤ × ℤ) := A.image fun p => (p.1, p.2.2)
def shadow3 (A : Finset Cell) : Finset (ℤ × ℤ) := A.image fun p => (p.1, p.2.1)

/-- In every nonempty finite set of cells of a line there is a last one. General form for the three directions:
`f` is the coordinate along the line, `g` the other two, `s` the step to the next cell. -/
lemma shadow_le (A : Finset Cell) (f : Cell → ℤ) (g : Cell → ℤ × ℤ) (s : Cell → Cell)
    (hf : ∀ p, f (s p) = f p + 1) (hg : ∀ p, g (s p) = g p) :
    (A.image g).card + (A.filter fun p => s p ∈ A).card ≤ A.card := by
  have h1 : (A.image g).card ≤ (A.filter fun p => ¬ s p ∈ A).card := by
    refine (card_le_card ?_).trans (card_image_le (f := g))
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    have hne : (A.filter fun x => g x = g p).Nonempty := ⟨p, mem_filter.2 ⟨hp, rfl⟩⟩
    obtain ⟨x, hx, hmax⟩ := exists_max_image _ f hne
    obtain ⟨hxA, hxg⟩ := mem_filter.1 hx
    refine mem_image.2 ⟨x, mem_filter.2 ⟨hxA, fun hs => ?_⟩, hxg⟩
    have := hmax (s x) (mem_filter.2 ⟨hs, (hg x).trans hxg⟩)
    rw [hf] at this
    linarith
  have h2 := card_filter_add_card_filter_not (s := A) (fun p => s p ∈ A)
  omega

/-- the half-surface is at least the sum of the three shadows -/
theorem shadows_le_k (A : Finset Cell) :
    ((shadow1 A).card : ℤ) + (shadow2 A).card + (shadow3 A).card ≤ k A := by
  have h1 := shadow_le A (fun p => p.1) (fun p => (p.2.1, p.2.2)) (fun p => (p.1 + 1, p.2.1, p.2.2))
    (fun _ => rfl) (fun _ => rfl)
  have h2 := shadow_le A (fun p => p.2.1) (fun p => (p.1, p.2.2)) (fun p => (p.1, p.2.1 + 1, p.2.2))
    (fun _ => rfl) (fun _ => rfl)
  have h3 := shadow_le A (fun p => p.2.2) (fun p => (p.1, p.2.1)) (fun p => (p.1, p.2.1, p.2.2 + 1))
    (fun _ => rfl) (fun _ => rfl)
  unfold k shadow1 shadow2 shadow3 pairs1 pairs2 pairs3
  omega

/-- the inequality of Loomis and Whitney for finite sets of cells -/
theorem loomis_whitney (A : Finset Cell) :
    A.card ^ 2 ≤ (shadow1 A).card * (shadow2 A).card * (shadow3 A).card := by
  classical
  let col : ℤ × ℤ → Finset Cell := fun q => A.filter fun p => (p.1, p.2.1) = q
  have h1 : A.card = ∑ q ∈ shadow3 A, (col q).card :=
    card_eq_sum_card_fiberwise fun p hp => mem_image_of_mem _ hp
  have h2 : ∑ q ∈ shadow3 A, (col q).card ^ 2 ≤ (shadow1 A).card * (shadow2 A).card := by
    have e : ∑ q ∈ shadow3 A, (col q).card ^ 2
        = ((shadow3 A).sigma fun q => col q ×ˢ col q).card := by
      rw [card_sigma]; exact sum_congr rfl fun q _ => by rw [card_product, sq]
    rw [e, ← card_product]
    refine card_le_card_of_injOn (fun t => ((t.2.1.2.1, t.2.1.2.2), (t.2.2.1, t.2.2.2.2))) ?_ ?_
    · rintro ⟨q, p, p'⟩ h
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_product, col, mem_filter] at h
      simp only [mem_coe, mem_product, shadow1, shadow2, mem_image]
      exact ⟨⟨p, h.2.1.1, rfl⟩, ⟨p', h.2.2.1, rfl⟩⟩
    · rintro ⟨q, ⟨x, y, z⟩, ⟨x', y', z'⟩⟩ h ⟨r, ⟨a, b, c⟩, ⟨a', b', c'⟩⟩ h' he
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_product, col, mem_filter] at h h'
      obtain ⟨-, ⟨-, hq⟩, ⟨-, hq'⟩⟩ := h
      obtain ⟨-, ⟨-, hr⟩, ⟨-, hr'⟩⟩ := h'
      simp only [Prod.mk.injEq] at he
      obtain ⟨⟨e1, e2⟩, e3, e4⟩ := he
      subst hq; subst hr
      simp only [Prod.mk.injEq] at hq' hr'
      obtain ⟨u1, u2⟩ := hq'
      obtain ⟨v1, v2⟩ := hr'
      subst e1 e2 e3 e4 u1 u2 v1 v2
      rfl
  calc A.card ^ 2 = (∑ q ∈ shadow3 A, (col q).card) ^ 2 := by rw [← h1]
    _ ≤ (shadow3 A).card * ∑ q ∈ shadow3 A, (col q).card ^ 2 := by
        have := sum_mul_sq_le_sq_mul_sq (shadow3 A) (fun _ => (1 : ℕ)) fun q => (col q).card
        simpa using this
    _ ≤ (shadow3 A).card * ((shadow1 A).card * (shadow2 A).card) := Nat.mul_le_mul_left _ h2
    _ = _ := by ring

lemma amgm3 (a b c : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  nlinarith [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (a - c)), mul_nonneg hc (sq_nonneg (a - b)),
    mul_nonneg ha (sq_nonneg (a - b)), mul_nonneg ha (sq_nonneg (a - c)), mul_nonneg hb (sq_nonneg (b - c)),
    mul_nonneg hb (sq_nonneg (a - b)), mul_nonneg hc (sq_nonneg (a - c)), mul_nonneg hc (sq_nonneg (b - c))]

/-- **Volume and surface**: `27 |A|^2 ≤ k(A)^3` for every finite set of cells of Z^3 -/
theorem volume_surface (A : Finset Cell) : 27 * (A.card : ℤ) ^ 2 ≤ k A ^ 3 := by
  have h1 : (A.card : ℤ) ^ 2 ≤ (shadow1 A).card * (shadow2 A).card * (shadow3 A).card := by
    exact_mod_cast loomis_whitney A
  have h2 := amgm3 (shadow1 A).card (shadow2 A).card (shadow3 A).card (by positivity) (by positivity) (by positivity)
  have h3 : (((shadow1 A).card : ℤ) + (shadow2 A).card + (shadow3 A).card) ^ 3 ≤ k A ^ 3 :=
    pow_le_pow_left₀ (by positivity) (shadows_le_k A) 3
  linarith

/-- a set with half-surface at most that of the cube of side `m` has at most `m^3` cells -/
theorem volume_le_cube (A : Finset Cell) (m : ℕ) (h : k A ≤ 3 * (m : ℤ) ^ 2) : A.card ≤ m ^ 3 := by
  have h0 : 0 ≤ k A := le_trans (by positivity) (shadows_le_k A)
  have h1 := volume_surface A
  have h2 : k A ^ 3 ≤ (3 * (m : ℤ) ^ 2) ^ 3 := pow_le_pow_left₀ h0 h 3
  have h3 : (A.card : ℤ) ^ 2 ≤ ((m : ℤ) ^ 3) ^ 2 := by nlinarith
  exact_mod_cast (le_abs_self _).trans (abs_le_of_sq_le_sq h3 (by positivity))

/-- **Several droplets**: if finitely many sets have together the half-surface of the cube of side `m`, and `c`
is one with the largest half-surface, then the missing volume is at least `m/6` times the half-surface of the others. -/
theorem several_droplets {ι : Type*} (s : Finset ι) (A : ι → Finset Cell) (c : ι) (m : ℕ)
    (hmax : ∀ i ∈ s, k (A i) ≤ k (A c)) (hsum : ∑ i ∈ s, k (A i) = 3 * (m : ℤ) ^ 2) :
    (m : ℤ) * (3 * (m : ℤ) ^ 2 - k (A c)) ≤ 6 * ((m : ℤ) ^ 3 - ∑ i ∈ s, ((A i).card : ℤ)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hz : ∀ i ∈ s, ((A i).card : ℤ) = 0 := by
      have h0 : ∀ i ∈ s, 0 ≤ k (A i) := fun i _ => le_trans (by positivity) (shadows_le_k (A i))
      have h1 := (sum_eq_zero_iff_of_nonneg h0).1 (by simpa using hsum)
      intro i hi
      have h2 := volume_surface (A i)
      rw [h1 i hi] at h2
      have : ((A i).card : ℤ) ^ 2 ≤ 0 := by linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
    rw [sum_congr rfl hz]; simp
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hc0 : 0 ≤ k (A c) := le_trans (by positivity) (shadows_le_k (A c))
  -- one set: 18 m |A_i| ≤ k_i (3 m^2 + k_c)
  have key : ∀ i ∈ s, 18 * (m : ℤ) * ((A i).card : ℤ) ≤ k (A i) * (3 * (m : ℤ) ^ 2 + k (A c)) := by
    intro i hi
    have h0 : 0 ≤ k (A i) := le_trans (by positivity) (shadows_le_k (A i))
    have h1 := volume_surface (A i)
    have h2 : k (A i) ^ 3 ≤ k (A i) ^ 2 * k (A c) := by
      have := mul_le_mul_of_nonneg_left (hmax i hi) (sq_nonneg (k (A i)))
      calc k (A i) ^ 3 = k (A i) ^ 2 * k (A i) := by ring
        _ ≤ _ := this
    have h3 : 12 * (m : ℤ) ^ 2 * k (A c) ≤ (3 * (m : ℤ) ^ 2 + k (A c)) ^ 2 := by
      nlinarith [sq_nonneg (3 * (m : ℤ) ^ 2 - k (A c))]
    have h4 : (18 * (m : ℤ) * ((A i).card : ℤ)) ^ 2 ≤ (k (A i) * (3 * (m : ℤ) ^ 2 + k (A c))) ^ 2 := by
      calc (18 * (m : ℤ) * ((A i).card : ℤ)) ^ 2 = 12 * (m : ℤ) ^ 2 * (27 * ((A i).card : ℤ) ^ 2) := by ring
        _ ≤ 12 * (m : ℤ) ^ 2 * (k (A i) ^ 2 * k (A c)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
        _ = k (A i) ^ 2 * (12 * (m : ℤ) ^ 2 * k (A c)) := by ring
        _ ≤ k (A i) ^ 2 * (3 * (m : ℤ) ^ 2 + k (A c)) ^ 2 := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
        _ = _ := by ring
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h4 (by positivity))
  have h5 := sum_le_sum key
  rw [← mul_sum, ← sum_mul, hsum] at h5
  have h6 : 3 * (m : ℤ) * (6 * ∑ i ∈ s, ((A i).card : ℤ)) ≤ 3 * (m : ℤ) * ((m : ℤ) * (3 * (m : ℤ) ^ 2 + k (A c))) := by
    linarith
  have h7 := le_of_mul_le_mul_left h6 (by positivity)
  nlinarith

/-- the cube of side `m` -/
def cube (m : ℕ) : Finset Cell := Ico (0 : ℤ) m ×ˢ Ico (0 : ℤ) m ×ˢ Ico (0 : ℤ) m

lemma steps (m : ℕ) (hm : 1 ≤ m) : (Ico (0 : ℤ) (m - 1)).card = m - 1 := by
  rw [Int.card_Ico]; omega

/-- the cube has `m^3` cells and the half-surface `3 m^2`, so `volume_surface` and `volume_le_cube` are sharp -/
theorem cube_sharp (m : ℕ) (hm : 1 ≤ m) : (cube m).card = m ^ 3 ∧ k (cube m) = 3 * (m : ℤ) ^ 2 := by
  have h0 : (Ico (0 : ℤ) m).card = m := by rw [Int.card_Ico]; omega
  have hc : (cube m).card = m * (m * m) := by unfold cube; rw [card_product, card_product, h0]
  have h1 : pairs1 (cube m) = (m - 1) * (m * m) := by
    have : (cube m).filter (fun p => (p.1 + 1, p.2.1, p.2.2) ∈ cube m)
        = Ico (0 : ℤ) (m - 1) ×ˢ Ico (0 : ℤ) m ×ˢ Ico (0 : ℤ) m := by
      ext ⟨x, y, z⟩; simp only [cube, mem_filter, mem_product, mem_Ico]; omega
    unfold pairs1; rw [this, card_product, card_product, h0, steps m hm]
  have h2 : pairs2 (cube m) = m * ((m - 1) * m) := by
    have : (cube m).filter (fun p => (p.1, p.2.1 + 1, p.2.2) ∈ cube m)
        = Ico (0 : ℤ) m ×ˢ Ico (0 : ℤ) (m - 1) ×ˢ Ico (0 : ℤ) m := by
      ext ⟨x, y, z⟩; simp only [cube, mem_filter, mem_product, mem_Ico]; omega
    unfold pairs2; rw [this, card_product, card_product, h0, steps m hm]
  have h3 : pairs3 (cube m) = m * (m * (m - 1)) := by
    have : (cube m).filter (fun p => (p.1, p.2.1, p.2.2 + 1) ∈ cube m)
        = Ico (0 : ℤ) m ×ˢ Ico (0 : ℤ) m ×ˢ Ico (0 : ℤ) (m - 1) := by
      ext ⟨x, y, z⟩; simp only [cube, mem_filter, mem_product, mem_Ico]; omega
    unfold pairs3; rw [this, card_product, card_product, h0, steps m hm]
  refine ⟨by rw [hc]; ring, ?_⟩
  unfold k
  rw [hc, h1, h2, h3]
  push_cast [Nat.cast_sub hm]
  ring

end Droplets

#print axioms Droplets.cube_sharp
#print axioms Droplets.shadows_le_k
#print axioms Droplets.loomis_whitney
#print axioms Droplets.volume_surface
#print axioms Droplets.volume_le_cube
#print axioms Droplets.several_droplets
