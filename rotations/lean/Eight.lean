import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Ring.Parity

/-!
# The end of the rotation proof (Steps 7 to 9 in Section 2 of the paper)
31 December 2026. Made with Claude, an AI model by Anthropic.
`D j` is the highest angular frequency of the 2j-point function.
-/

namespace Rotations

/-- Convexity (mirror positivity), multiples of eight (rule of eight) and growth with a slope below eight leave only the frequency 0. -/
theorem only_zero (D : ℕ → ℤ) (h0 : D 0 = 0) (hpos : ∀ j, 0 ≤ D j)
    (hconv : ∀ j, 2 * D (j + 1) ≤ D j + D (j + 2)) (h8 : ∀ j, (8 : ℤ) ∣ D j)
    (K : ℤ) (hgrow : ∀ j : ℕ, D j ≤ 7 * (j : ℤ) + K) : ∀ j, D j = 0 := by
  have key : ∀ i, D (i + 1) ≤ D i := by
    intro i
    by_contra h
    have h := not_le.mp h
    have h1 : 8 ≤ D (i + 1) - D i := by
      obtain ⟨a, ha⟩ := h8 i
      obtain ⟨b, hb⟩ := h8 (i + 1)
      omega
    have h2 : ∀ n : ℕ, 8 ≤ D (i + n + 1) - D (i + n) := by
      intro n
      induction n with
      | zero => simpa using h1
      | succ n ih =>
        have h := hconv (i + n)
        have e1 : i + (n + 1) = i + n + 1 := by ring
        have e2 : i + n + 1 + 1 = i + n + 2 := by ring
        rw [e1, e2]; linarith
    have h3 : ∀ n : ℕ, 8 * (n : ℤ) ≤ D (i + n) := by
      intro n
      induction n with
      | zero => simpa using hpos i
      | succ n ih =>
        have h := h2 n
        have e1 : i + (n + 1) = i + n + 1 := by ring
        rw [e1]; push_cast; linarith
    have h4 := h3 (7 * i + K.toNat + 1)
    have h5 := hgrow (i + (7 * i + K.toNat + 1))
    have h6 : K ≤ (K.toNat : ℤ) := Int.self_le_toNat K
    push_cast at h4 h5
    linarith
  intro j
  have hj : D j ≤ 0 := by
    induction j with
    | zero => exact h0.le
    | succ n ih => exact (key n).trans ih
  exact le_antisymm hj (hpos j)

/-- The sign of the frequency: a quantity that is not negative, and not negative after multiplication with `(-1)^k`, vanishes if `k` is odd. -/
theorem odd_quarter_vanishes (c : ℝ) (k : ℕ) (hk : Odd k) (h1 : 0 ≤ c) (h2 : 0 ≤ (-1 : ℝ) ^ k * c) : c = 0 := by
  rw [hk.neg_one_pow] at h2
  linarith

end Rotations

#print axioms Rotations.only_zero
#print axioms Rotations.odd_quarter_vanishes
