import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The second number of the magnet: small cores of the proofs
31 December 2026.  Made with Claude, an AI model by Anthropic, for Dang Van Viet.
-/

open Finset

namespace Second

/-- Zooming out divides the contact term by `v / 2^d >= 1`: it can only fall, and it stands still only if it is zero or `v = 2^d` (theorem "white or no white at all"). -/
theorem contact_only_falls {B v D : ℝ} (hB : 0 ≤ B) (hD : 0 < D) (hv : D ≤ v) :
    D * B / v ≤ B ∧ (D * B / v = B → B = 0 ∨ v = D) := by
  have hv0 : 0 < v := lt_of_lt_of_le hD hv
  constructor
  · rw [div_le_iff₀ hv0]; nlinarith
  · intro h
    rw [div_eq_iff hv0.ne'] at h
    have : B * (v - D) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)

/-- If zooming brings any two different views strictly closer, there is only one view (subsection "Single views"). -/
theorem one_view {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] (Z : Ω → Ω) (hZ : Function.Surjective Z)
    (h : ∀ x y, x ≠ y → dist (Z x) (Z y) < dist x y) : Subsingleton Ω := by
  by_contra hne
  rw [not_subsingleton_iff_nontrivial] at hne
  obtain ⟨p, q, hpq⟩ := hne
  have : Nonempty Ω := ⟨p⟩
  obtain ⟨m, -, hm⟩ := (isCompact_univ (X := Ω × Ω)).exists_isMaxOn ⟨(p, q), trivial⟩ (continuous_dist.continuousOn)
  have hmax : ∀ x y : Ω, dist x y ≤ dist m.1 m.2 := fun x y => hm (Set.mem_univ (x, y))
  obtain ⟨a, ha⟩ := hZ m.1
  obtain ⟨b, hb⟩ := hZ m.2
  have hab : a ≠ b := by
    rintro rfl
    have h0 : dist m.1 m.2 = 0 := by rw [← ha, ← hb, dist_self]
    have := hmax p q
    exact hpq (dist_le_zero.1 (by linarith))
  have h1 := h a b hab
  rw [ha, hb] at h1
  exact absurd (hmax a b) (not_le.2 h1)

/-- The Cauchy-Schwarz step in the theorem on heating, for finitely many states: `p i ^ 2` and `q i ^ 2` are two laws, `F` an observable. -/
theorem invisible {ι : Type*} (s : Finset ι) (p q F : ι → ℝ) (hp : ∑ i ∈ s, p i ^ 2 = 1) (hq : ∑ i ∈ s, q i ^ 2 = 1) :
    (∑ i ∈ s, F i * p i ^ 2 - ∑ i ∈ s, F i * q i ^ 2) ^ 2
      ≤ 2 * (∑ i ∈ s, F i ^ 2 * p i ^ 2 + ∑ i ∈ s, F i ^ 2 * q i ^ 2) * (2 - 2 * ∑ i ∈ s, p i * q i) := by
  have e1 : ∑ i ∈ s, F i * p i ^ 2 - ∑ i ∈ s, F i * q i ^ 2 = ∑ i ∈ s, (F i * (p i + q i)) * (p i - q i) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ i ∈ s, (p i - q i) ^ 2 = 2 - 2 * ∑ i ∈ s, p i * q i := by
    have : ∀ i ∈ s, (p i - q i) ^ 2 = p i ^ 2 + q i ^ 2 - 2 * (p i * q i) := fun i _ => by ring
    rw [sum_congr rfl this, sum_sub_distrib, sum_add_distrib, hp, hq, ← mul_sum]; ring
  have e3 : ∑ i ∈ s, (F i * (p i + q i)) ^ 2 ≤ 2 * (∑ i ∈ s, F i ^ 2 * p i ^ 2 + ∑ i ∈ s, F i ^ 2 * q i ^ 2) := by
    rw [← sum_add_distrib, mul_sum]
    exact sum_le_sum fun i _ => by nlinarith [mul_nonneg (sq_nonneg (F i)) (sq_nonneg (p i - q i))]
  rw [e1, ← e2]
  exact (sum_mul_sq_le_sq_mul_sq s _ _).trans (mul_le_mul_of_nonneg_right e3 (sum_nonneg fun i _ => sq_nonneg _))

/-- The sum over triangles is at most the 3/2 power of the sum of the squares (for a condition on three bonds; not used in the paper). -/
theorem triangle_sum {ι : Type*} (s : Finset ι) (F : ι → ι → ℝ) :
    (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, F a b * F b c * F c a) ^ 2 ≤ (∑ a ∈ s, ∑ b ∈ s, F a b ^ 2) ^ 3 := by
  set V := ∑ a ∈ s, ∑ b ∈ s, F a b ^ 2 with hV
  have hV0 : 0 ≤ V := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hV' : ∑ c ∈ s, ∑ a ∈ s, F c a ^ 2 = V := hV.symm
  -- G a c = sum over b of F a b * F b c
  have hG : ∀ a c, (∑ b ∈ s, F a b * F b c) ^ 2 ≤ (∑ b ∈ s, F a b ^ 2) * ∑ b ∈ s, F b c ^ 2 := fun a c =>
    sum_mul_sq_le_sq_mul_sq s _ _
  have e : ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, F a b * F b c * F c a = ∑ x ∈ s ×ˢ s, (∑ b ∈ s, F x.1 b * F b x.2) * F x.2 x.1 := by
    rw [sum_product]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun c _ => by rw [sum_mul]
  rw [e]
  refine (sum_mul_sq_le_sq_mul_sq (s ×ˢ s) _ _).trans ?_
  have h1 : ∑ x ∈ s ×ˢ s, (∑ b ∈ s, F x.1 b * F b x.2) ^ 2 ≤ V * V := by
    calc ∑ x ∈ s ×ˢ s, (∑ b ∈ s, F x.1 b * F b x.2) ^ 2
        ≤ ∑ x ∈ s ×ˢ s, (∑ b ∈ s, F x.1 b ^ 2) * ∑ b ∈ s, F b x.2 ^ 2 := sum_le_sum fun x _ => hG x.1 x.2
      _ = (∑ a ∈ s, ∑ b ∈ s, F a b ^ 2) * ∑ c ∈ s, ∑ b ∈ s, F b c ^ 2 := by rw [sum_product, sum_mul_sum]
      _ = V * V := by rw [sum_comm (f := fun c b => F b c ^ 2)]
  have h2 : ∑ x ∈ s ×ˢ s, F x.2 x.1 ^ 2 = V := by
    rw [sum_product, sum_comm]
  rw [h2]
  calc _ ≤ V * V * V := mul_le_mul_of_nonneg_right h1 hV0
    _ = V ^ 3 := by ring

/-- Not used in the paper.  The two ends of a heating: if the relative entropy is 1/8, one of the two energy variances is at least of the order `1/t^2`. -/
theorem two_ends {t D V W : ℝ} (ht : 0 < t) (hD : 1 / 8 / t ≤ D) (h : D ^ 2 ≤ 2 * (1 / 8) * (V + W + D ^ 2)) :
    3 / 64 ≤ t ^ 2 * (V + W) := by
  have h1 : (1:ℝ) / 8 ≤ t * D := by
    have := mul_le_mul_of_nonneg_left hD ht.le
    have e : t * (1 / 8 / t) = 1 / 8 := by field_simp
    linarith
  have h2 : 3 * D ^ 2 ≤ V + W := by linarith
  have h3 : (1 / 8 : ℝ) ^ 2 ≤ (t * D) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg t)
  nlinarith

end Second

#print axioms Second.contact_only_falls
#print axioms Second.one_view
#print axioms Second.invisible
#print axioms Second.triangle_sum
#print axioms Second.two_ends
