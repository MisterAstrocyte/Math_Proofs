import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Cores of Lemma 1(c) and of the uniqueness step in Section 2 of "Exact solutions of the crossing equation" (31 December 2026), p = 1.
q = m + 1/2, c = lam + 3/4, D(q) = q^2 + c. -/
namespace Ladder

/-- twice the source: (X+1)/D_m - ((m+1)^3/D_(m+1) + m^3/D_(m-1))/(2m+1) = 2 N/(D_(m-1) D_m D_(m+1)) -/
theorem source (q c : ℝ) (hq : 0 < q) (hc : 0 < c) :
    (q ^ 2 + 3 / 4) / (q ^ 2 + c) - ((q + 1 / 2) ^ 3 / ((q + 1) ^ 2 + c) + (q - 1 / 2) ^ 3 / ((q - 1) ^ 2 + c)) / (2 * q)
      = 2 * ((2 * c - 1 / 2) * q ^ 2 + c / 2 + 3 / 8) / (((q - 1) ^ 2 + c) * (q ^ 2 + c) * ((q + 1) ^ 2 + c)) := by
  have h0 : q ^ 2 + c ≠ 0 := by positivity
  have h1 : (q + 1) ^ 2 + c ≠ 0 := by positivity
  have h2 : (q - 1) ^ 2 + c ≠ 0 := by positivity
  have h3 : q ≠ 0 := hq.ne'
  field_simp
  ring

/-- the neighbours: D_(m-1) D_(m+1) - 2 N is a square -/
theorem square (q c : ℝ) :
    ((q - 1) ^ 2 + c) * ((q + 1) ^ 2 + c) - 2 * ((2 * c - 1 / 2) * q ^ 2 + c / 2 + 3 / 8) = (q ^ 2 - c - 1 / 2) ^ 2 := by
  ring

/-- 0 < N/(D_(m-1) D_(m+1)) ≤ 1/2, that is 0 < s_m ≤ 1/(2 D_m) -/
theorem source_bound (q c : ℝ) (hc : 1 / 4 ≤ c) :
    0 < ((2 * c - 1 / 2) * q ^ 2 + c / 2 + 3 / 8) / (((q - 1) ^ 2 + c) * ((q + 1) ^ 2 + c)) ∧
    ((2 * c - 1 / 2) * q ^ 2 + c / 2 + 3 / 8) / (((q - 1) ^ 2 + c) * ((q + 1) ^ 2 + c)) ≤ 1 / 2 := by
  have hD : 0 < ((q - 1) ^ 2 + c) * ((q + 1) ^ 2 + c) := by
    have : 0 < c := by linarith
    positivity
  have hN : 0 < (2 * c - 1 / 2) * q ^ 2 + c / 2 + 3 / 8 := by
    have h1 : 0 ≤ (2 * c - 1 / 2) * q ^ 2 := mul_nonneg (by linarith) (sq_nonneg q)
    linarith
  refine ⟨div_pos hN hD, ?_⟩
  rw [div_le_iff₀ hD]
  have := square q c
  nlinarith [sq_nonneg (q ^ 2 - c - 1 / 2)]

/-- the uniqueness step: x ≤ M x with M ≥ 0 and M v < v for some v > 0 forces x = 0 (three numbers) -/
theorem only_zero (M : Fin 3 → Fin 3 → ℝ) (x v : Fin 3 → ℝ) (hM : ∀ i j, 0 ≤ M i j) (hx : ∀ i, 0 ≤ x i) (hv : ∀ i, 0 < v i)
    (h1 : ∀ i, x i ≤ M i 0 * x 0 + M i 1 * x 1 + M i 2 * x 2)
    (h2 : ∀ i, M i 0 * v 0 + M i 1 * v 1 + M i 2 * v 2 < v i) : ∀ i, x i = 0 := by
  -- t = the largest quotient x i / v i, attained at some k
  have key : ∀ k : Fin 3, (∀ j, x j * v k ≤ x k * v j) → x k = 0 := by
    intro k hk
    by_contra hne
    have hpos : 0 < x k := lt_of_le_of_ne (hx k) (Ne.symm hne)
    have a0 := mul_le_mul_of_nonneg_left (hk 0) (hM k 0)
    have a1 := mul_le_mul_of_nonneg_left (hk 1) (hM k 1)
    have a2 := mul_le_mul_of_nonneg_left (hk 2) (hM k 2)
    have b := mul_le_mul_of_nonneg_right (h1 k) (hv k).le
    have d := mul_lt_mul_of_pos_left (h2 k) hpos
    nlinarith
  have fin : ∀ k : Fin 3, (∀ j, x j * v k ≤ x k * v j) → ∀ i, x i = 0 := by
    intro k hk i
    have hz := key k hk
    have hi := hk i
    rw [hz, zero_mul] at hi
    have : x i ≤ 0 := by
      by_contra hcon
      have : 0 < x i * v k := mul_pos (not_le.mp hcon) (hv k)
      linarith
    exact le_antisymm this (hx i)
  obtain ⟨k, hk⟩ := Finite.exists_max (fun i => x i / v i)
  apply fin k
  intro j
  have := hk j
  rwa [div_le_div_iff₀ (hv j) (hv k)] at this

end Ladder
#print axioms Ladder.source
#print axioms Ladder.source_bound
#print axioms Ladder.only_zero
