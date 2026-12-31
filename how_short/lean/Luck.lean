/-
  Compression and the Ising magnet: the counting behind the paper
  "How short can the critical magnet be written?" (Viet Dang, 28 December 2026)

  1. `card_words`     fewer than 2^(m+1) words of zeros and ones have at most m letters
  2. `no_universal`   no scheme without loss makes every word of length n shorter
  3. `luck`           a formula that is k + 1 bits shorter than the known digits of a random number fits by luck
                      with a chance of at most 2^(-k), for every language of formulas
  4. `tangent`        the entropy f - K f' of a convex free energy f lies between two secants

  The library Mathlib is needed. There is no `sorry`. Made with Claude, an AI model by Anthropic.
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push

open MeasureTheory Set

namespace Short

/-- All words of zeros and ones with at most `m` letters. -/
noncomputable def words (m : ℕ) : Finset (List Bool) := by
  classical
  exact (Finset.range (m + 1)).biUnion (fun n => (Finset.univ : Finset (Fin n → Bool)).image List.ofFn)

theorem mem_words {m : ℕ} {w : List Bool} (h : w.length ≤ m) : w ∈ words m := by
  classical
  unfold words
  refine Finset.mem_biUnion.2 ⟨w.length, Finset.mem_range.2 (Nat.lt_succ_of_le h), ?_⟩
  exact Finset.mem_image.2 ⟨w.get, Finset.mem_univ _, List.ofFn_get w⟩

/-- Fewer than `2^(m+1)` words of zeros and ones have at most `m` letters. -/
theorem card_words (m : ℕ) (S : Finset (List Bool)) (h : ∀ w ∈ S, w.length ≤ m) :
    S.card < 2 ^ (m + 1) := by
  classical
  have hsub : S ⊆ words m := fun w hw => mem_words (h w hw)
  unfold words at hsub
  have h1 : S.card ≤ ∑ n ∈ Finset.range (m + 1), 2 ^ n := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine Finset.sum_le_sum fun n _ => Finset.card_image_le.trans ?_
    simp
  have h2 : ∑ n ∈ Finset.range (m + 1), 2 ^ n + 1 = 2 ^ (m + 1) := by
    have := Nat.geomSum_eq (le_refl 2) (m + 1)
    have hp : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    simp only [Nat.add_one_sub_one, Nat.div_one] at this
    omega
  omega

/-- No scheme without loss makes every word of length `n` shorter. -/
theorem no_universal (n : ℕ) (f : List Bool → List Bool) (hf : Function.Injective f) :
    ∃ w : List Bool, w.length = n ∧ n ≤ (f w).length := by
  classical
  by_contra hcon
  push Not at hcon
  set A : Finset (List Bool) := (Finset.univ : Finset (Fin n → Bool)).image List.ofFn
  have hA : A.card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ List.ofFn_injective]; simp
  have hlen : ∀ w ∈ A, w.length = n := by
    intro w hw
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hw
    simp
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    have := hcon [] rfl
    omega
  · have h1 := card_words (n - 1) (A.image f) (by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
      have := hcon u (hlen u hu)
      omega)
    rw [Finset.card_image_of_injective _ hf, hA, Nat.sub_add_cancel hpos] at h1
    exact lt_irrefl _ h1

/-- The rule of luck. `code` writes every formula as a word of zeros and ones, different formulas as different words.
`v F` is the value of the formula. A number is drawn evenly from `[0,1]` and is known up to a window of width `2^(-b)`.
The chance that some formula with at most `b - k - 1` bits lies in the window is at most `2^(-k)`. -/
theorem luck {ι : Type*} (code : ι → List Bool) (hc : Function.Injective code) (v : ι → ℝ) (b k : ℕ) :
    volume {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ ∃ F, (code F).length + k + 1 ≤ b ∧ |x - v F| ≤ (1 / 2 : ℝ) ^ (b + 1)}
      ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
  classical
  set I : Set ι := {F | (code F).length + k + 1 ≤ b}
  -- finitely many formulas are that short
  have hfin : I.Finite := by
    have : (code '' I).Finite := by
      refine (words b).finite_toSet.subset ?_
      rintro w ⟨F, hF, rfl⟩
      have : (code F).length + k + 1 ≤ b := hF
      exact Finset.mem_coe.2 (mem_words (by omega))
    exact this.of_finite_image hc.injOn
  set S := hfin.toFinset
  have hmem : ∀ F, F ∈ S ↔ (code F).length + k + 1 ≤ b := fun F => by
    simp only [S, Set.Finite.mem_toFinset]; rfl
  by_cases hbk : k + 1 ≤ b
  · have hcard : S.card ≤ 2 ^ (b - k) := by
      have h1 := card_words (b - k - 1) (S.image code) (by
        intro w hw
        obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hw
        have := (hmem F).1 hF
        omega)
      rw [Finset.card_image_of_injective _ hc] at h1
      have : b - k - 1 + 1 = b - k := by omega
      rw [this] at h1
      exact h1.le
    calc volume {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ ∃ F, (code F).length + k + 1 ≤ b ∧ |x - v F| ≤ (1 / 2 : ℝ) ^ (b + 1)}
        ≤ volume (⋃ F ∈ S, Metric.closedBall (v F) ((1 / 2 : ℝ) ^ (b + 1))) := by
          refine measure_mono ?_
          rintro x ⟨-, F, hF, hx⟩
          refine mem_iUnion₂.2 ⟨F, (hmem F).2 hF, ?_⟩
          simpa [Metric.mem_closedBall, Real.dist_eq] using hx
      _ ≤ ∑ F ∈ S, volume (Metric.closedBall (v F) ((1 / 2 : ℝ) ^ (b + 1))) := measure_biUnion_finset_le _ _
      _ = S.card * ENNReal.ofReal ((1 / 2 : ℝ) ^ b) := by
          simp only [Real.volume_closedBall, Finset.sum_const, nsmul_eq_mul]
          congr 2
          rw [pow_succ]; ring
      _ ≤ ((2 ^ (b - k) : ℕ) : ENNReal) * ENNReal.ofReal ((1 / 2 : ℝ) ^ b) := by
          gcongr
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hb : b = (b - k) + k := by omega
          conv_lhs => rw [hb]
          rw [Nat.add_sub_cancel, pow_add]
          push_cast
          rw [← mul_assoc, ← mul_pow]
          norm_num
  · have : {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ ∃ F, (code F).length + k + 1 ≤ b ∧ |x - v F| ≤ (1 / 2 : ℝ) ^ (b + 1)} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_exists]
      intro _ F hF
      omega
    rw [this]; simp

/-- The entropy `f K - K * d` of a convex free energy `f` lies between two secants. Of `f` we need only a line with the slope `d`
that touches it at `K` and lies below it, so also a corner of `f` is allowed. -/
theorem tangent (f : ℝ → ℝ) {K K₁ K₂ d : ℝ} (h₁ : K₁ < K) (h₂ : K < K₂) (hK : 0 < K) 
    (hd : ∀ x, f K + d * (x - K) ≤ f x) :
    (K₂ * f K - K * f K₂) / (K₂ - K) ≤ f K - K * d ∧ f K - K * d ≤ (K * f K₁ - K₁ * f K) / (K - K₁) := by
  have a := mul_le_mul_of_nonneg_left (hd K₂) hK.le
  have b := mul_le_mul_of_nonneg_left (hd K₁) hK.le
  constructor
  · rw [div_le_iff₀ (sub_pos.2 h₂)]; nlinarith
  · rw [le_div_iff₀ (sub_pos.2 h₁)]; nlinarith

end Short

#print axioms Short.card_words
#print axioms Short.no_universal
#print axioms Short.luck
#print axioms Short.tangent
