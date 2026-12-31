import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sums of power products below s = d - 1: the finite core of Theorem 12 of the paper
31 December 2026.  Made with Claude, an AI model by Anthropic.

`B` is the finite set of the exponents `b` on the line of the largest exponent `m`, `c b` the coefficient of the point `(m, b, s-m-b)`.
The two analytic inputs are hypotheses:
* `top`    : a negative coefficient on the line `b*` = `s-m-b` (not zero) needs a higher line `b*+k ≤ m`, `k ≥ 1`   (step (i));
* `ratio`  : inequality (4), under the conditions of step (iii).
Conclusion: the strength of the lightest scalar, `∑ c b`, is positive.
-/

open Finset

namespace Powers

/-- Steps (i)-(iii): the position of a negative coefficient. -/
theorem position {s m nu b k k' : ℝ} (hnu1 : nu ≤ 1) (hs : s < 1 + 2 * nu) (hm : m ≤ s - nu)
    (hk : 1 ≤ k) (hk' : 1 ≤ k') (h : s - m - b ≠ 0 → s - m - b + k ≤ m) (h' : b ≠ 0 → b + k' ≤ m) (hm0 : 0 < s - m) :
    b ≠ 0 ∧ s - m - b ≠ 0 ∧ m < s - m - b + 2 ∧ s - 2 * m + 1 ≤ b := by
  have hb : b ≠ 0 := by
    intro hb
    have h1 := h (by rw [hb]; intro h2; linarith)
    rw [hb] at h1; linarith
  have hbs : s - m - b ≠ 0 := by
    intro hbs
    have h1 := h' hb
    linarith
  have h1 := h hbs
  have h2 := h' hb
  exact ⟨hb, hbs, by linarith, by linarith⟩

/-- Step (v): a finite sum in which every negative term `c b` is beaten by the positive term `c (b-1)`. -/
theorem sum_pos_of_partner (B : Finset ℝ) (c : ℝ → ℝ) (hB : B.Nonempty) (h0 : ∀ b ∈ B, c b ≠ 0)
    (hp : ∀ b ∈ B, c b < 0 → b - 1 ∈ B ∧ 0 < c (b - 1) + c b ∧ 0 < c (b - 1)) : 0 < ∑ b ∈ B, c b := by
  classical
  set N := B.filter (fun b => c b < 0) with hN
  set P := B.filter (fun b => ¬ c b < 0) with hP
  have split : ∑ b ∈ B, c b = ∑ b ∈ N, c b + ∑ b ∈ P, c b := (sum_filter_add_sum_filter_not B _ _).symm
  set I := N.image (fun b => b - 1) with hI
  have inj : ∀ x ∈ N, ∀ y ∈ N, x - 1 = y - 1 → x = y := fun x _ y _ h => by linarith
  have IP : I ⊆ P := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
    obtain ⟨hb1, hb2⟩ := mem_filter.mp hb
    obtain ⟨h1, _, h3⟩ := hp b hb1 hb2
    exact mem_filter.mpr ⟨h1, not_lt.mpr h3.le⟩
  have sI : ∑ x ∈ I, c x = ∑ b ∈ N, c (b - 1) := sum_image inj
  have posP : ∀ x ∈ P, 0 < c x := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_filter.mp hx
    exact lt_of_le_of_ne (not_lt.mp h2) (Ne.symm (h0 x h1))
  by_cases hNe : N.Nonempty
  · have h1 : ∑ x ∈ I, c x ≤ ∑ x ∈ P, c x := sum_le_sum_of_subset_of_nonneg IP (fun x hx _ => (posP x hx).le)
    have h2 : 0 < ∑ b ∈ N, (c (b - 1) + c b) := sum_pos (fun b hb => by
      obtain ⟨hb1, hb2⟩ := mem_filter.mp hb
      exact (hp b hb1 hb2).2.1) hNe
    rw [sum_add_distrib] at h2
    rw [split]; linarith
  · have hN0 : N = ∅ := not_nonempty_iff_eq_empty.mp hNe
    have hPB : P = B := by
      ext x; constructor
      · intro hx; exact (mem_filter.mp hx).1
      · intro hx
        refine mem_filter.mpr ⟨hx, fun h => ?_⟩
        have : x ∈ N := mem_filter.mpr ⟨hx, h⟩
        rw [hN0] at this; simp at this
    rw [split, hN0, hPB]; simp only [sum_empty, zero_add]
    exact sum_pos (fun b hb => posP b (by rw [hPB]; exact hb)) hB

/-- The finite core of Theorem 12: the lightest scalar has a positive strength. -/
theorem lightest_scalar_pos {s m nu : ℝ} (hnu1 : nu ≤ 1) (hs : s < 1 + 2 * nu) (hm : m ≤ s - nu) (hm0 : 0 < s - m)
    (B : Finset ℝ) (c : ℝ → ℝ) (hB : B.Nonempty) (h0 : ∀ b ∈ B, c b ≠ 0)
    (top : ∀ b ∈ B, c b < 0 → s - m - b ≠ 0 → ∃ k : ℝ, 1 ≤ k ∧ s - m - b + k ≤ m)
    (sym : ∀ b ∈ B, s - m - b ∈ B ∧ c (s - m - b) = c b)
    (ratio : ∀ b ∈ B, c b < 0 → s - m - b ≠ 0 → m < s - m - b + 2 →
      b - 1 ∈ B ∧ 0 < c (b - 1) ∧ -((m - b + 1 - nu) / 2) * c (b - 1) ≤ c b) :
    0 < ∑ b ∈ B, c b := by
  refine sum_pos_of_partner B c hB h0 (fun b hb hneg => ?_)
  obtain ⟨hsB, hsc⟩ := sym b hb
  have t1 : s - m - b ≠ 0 → ∃ k : ℝ, 1 ≤ k ∧ s - m - b + k ≤ m := top b hb hneg
  have t2 : b ≠ 0 → ∃ k : ℝ, 1 ≤ k ∧ b + k ≤ m := by
    intro hb0
    have := top (s - m - b) hsB (by rw [hsc]; exact hneg) (by simpa using hb0)
    simpa using this
  have q1 : s - m - b ≠ 0 → s - m - b + 1 ≤ m := fun h => by obtain ⟨k, hk, h2⟩ := t1 h; linarith
  have q2 : b ≠ 0 → b + 1 ≤ m := fun h => by obtain ⟨k, hk, h2⟩ := t2 h; linarith
  obtain ⟨_, p2, p3, p4⟩ := position hnu1 hs hm le_rfl le_rfl q1 q2 hm0
  obtain ⟨r1, r2, r3⟩ := ratio b hb hneg p2 p3
  refine ⟨r1, ?_, r2⟩
  have key : 0 < 1 - (m - b + 1 - nu) / 2 := by linarith
  have := mul_pos key r2
  linarith

end Powers

#print axioms Powers.lightest_scalar_pos
