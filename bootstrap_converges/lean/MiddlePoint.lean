import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The middle point is enough

Lean proof for the paper "Convergence of the numerical conformal bootstrap for four identical scalars"
by Dang Van Viet, Dresden, Germany, 30 December 2026.  Made with Claude, an AI model by Anthropic.

The crossing equation of four equal scalar fields of size `s` is tested at one point only, the middle point `z = zbar = 1/2`,
through its derivatives of odd order.  This file proves that nothing is lost by that, and how good a finite test is.

**On the line** `z = zbar` the four-point function is a sum `∑ p i * z ^ E i` with `p i ≥ 0` and `E i ≥ 0`; the field 1 is the
term `E = 0`.  Put `t = 2 s`, `z = (1+w)/2`, `q i = p i * 2 ^ (- E i)`.  The equation says that `(1-w)^t * ∑ q i * (1+w)^(E i)` is even
in `w`.  Divided by the even function `(1-w^2)^t` it says that `∑ q i * (1+w)^(x i)` is even, with `x i = E i - t`.  So the test
of order `L` is `∑ q i * bin (x i) k = 0` for all odd `k ≤ L`, where `bin x k` is the binomial coefficient of the real number `x`.
The proof is short: in this equation all terms with `x i ≥ k` are positive, and all others are small (`abs_bin_le`).

* `finite_test`: if the derivatives of odd order up to `L` vanish at the middle point, then the terms with `E i ≥ 2 L + t` have
  almost no weight, and the other terms obey the crossing equation at every `1/2 ≤ z < 1` up to an error of the size `z^(2 L)`.
* `finite_test_uniform`: the same for `s ≥ 1/2`, with one bound `2 (2L+1) binom(t+L, L+1) z^(2L+t)` for all these `z`.
* `crossing_from_the_middle`: if all derivatives of odd order vanish, the sum converges for all `0 < z < 1` and the equation holds.
* `Passes.slow_growth`, `Passes.light_terms`, `Passes.heavy_terms`, `Passes.error_inside`: the four statements behind this,
  also for equations that hold only up to an error `δ`.

**In the square** `0 < z, zbar < 1` the four-point function is a sum `∑ p i * z ^ a i * zbar ^ b i` with `p i, a i, b i ≥ 0`.

* `finite_test_square`, `finite_test_square_explicit`: if the derivatives of odd order `m + n ≤ L` vanish at the middle point, the
  terms with `a i + b i < 2 L + 2 s` obey the crossing equation in the square up to an exponentially small error.
* `crossing_in_the_square`: if all derivatives of odd order vanish, the equation holds in the whole square.

**The total weight.**  `weight_from_first_equation`: the first equation bounds it, if every field is heavier than `t`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace MiddlePoint

/-! ## Binomial coefficients of real numbers -/

section part1

/-- `bin x k = x (x-1) ... (x-k+1) / k!`, the binomial coefficient of a real number `x` -/
noncomputable def bin (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | (k+1) => bin x k * ((x - k) / (k+1))

/-- `B τ k = τ (τ+1) ... (τ+k-1) / k!`, the coefficient of `w^k` in `(1-w)^(-τ)` -/
noncomputable def B (τ : ℝ) : ℕ → ℝ
  | 0 => 1
  | (k+1) => B τ k * ((τ + k) / (k+1))

@[simp] lemma bin_zero (x : ℝ) : bin x 0 = 1 := rfl
lemma bin_succ (x : ℝ) (k : ℕ) : bin x (k+1) = bin x k * ((x - k) / (k+1)) := rfl
@[simp] lemma B_zero (τ : ℝ) : B τ 0 = 1 := rfl
lemma B_succ (τ : ℝ) (k : ℕ) : B τ (k+1) = B τ k * ((τ + k) / (k+1)) := rfl

/-- `bin` is the binomial coefficient of Mathlib -/
lemma bin_eq_choose (x : ℝ) (k : ℕ) : bin x k = Ring.choose x k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [bin_succ, ih, Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
      Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
      Nat.factorial_succ]
    simp only [smul_eq_mul, pow_one, pow_zero, nsmul_eq_mul, mul_one]
    push_cast
    have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (k:ℝ) + 1 ≠ 0 := by positivity
    field_simp

lemma bin_nat (n k : ℕ) : bin (n:ℝ) k = (n.choose k : ℝ) := by
  rw [bin_eq_choose, Ring.choose_natCast]

/-- the binomial series -/
lemma hasSum_bin (x : ℝ) {w : ℝ} (hw : |w| < 1) : HasSum (fun k => bin x k * w^k) ((1+w)^x) := by
  have h1 : w ∈ Metric.eball (0:ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ENNReal.coe_lt_one_iff, ← NNReal.coe_lt_one,
      coe_nnnorm, Real.norm_eq_abs]
    exact hw
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := x)).hasSum h1
  simpa [-FormalMultilinearSeries.apply_eq_prod_smul_coeff, binomialSeries_apply, bin_eq_choose,
    List.ofFn_const, List.prod_replicate] using h

lemma B_eq (τ : ℝ) (k : ℕ) : B τ k = (-1)^k * bin (-τ) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [B_succ, bin_succ, ih, pow_succ]; ring

lemma hasSum_B (τ : ℝ) {w : ℝ} (hw : |w| < 1) : HasSum (fun k => B τ k * w^k) ((1-w)^(-τ)) := by
  have h := hasSum_bin (-τ) (w := -w) (by rwa [abs_neg])
  rw [← sub_eq_add_neg] at h
  refine h.congr_fun ?_ |> fun h => h
  intro k; rw [B_eq, neg_pow]; ring

variable {τ : ℝ}

lemma one_le_B (hτ : 1 ≤ τ) (k : ℕ) : 1 ≤ B τ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [B_succ]
    have : 1 ≤ (τ + k) / (k+1) := by rw [le_div_iff₀ (by positivity)]; linarith
    nlinarith

lemma B_mono (hτ : 1 ≤ τ) : Monotone (B τ) := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [B_succ]
  have h1 := one_le_B hτ k
  have : 1 ≤ (τ + k) / (k+1) := by rw [le_div_iff₀ (by positivity)]; linarith
  nlinarith

lemma B_add_le (hτ : 1 ≤ τ) (m n : ℕ) : B τ (m+n) ≤ B τ m * B τ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, B_succ, B_succ, ← mul_assoc]
    have h1 := one_le_B hτ (m+n)
    have h2 := one_le_B hτ m
    have h3 := one_le_B hτ n
    have h4 : (τ + (m+n : ℕ)) / (((m+n : ℕ):ℝ)+1) ≤ (τ + n) / (n+1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      have : (0:ℝ) ≤ m := Nat.cast_nonneg m
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    exact mul_le_mul ih h4 (by positivity) (by positivity)

/-! ### size of the binomial coefficients -/

lemma bin_nonneg {x : ℝ} {k : ℕ} (h : (k:ℝ) ≤ x + 1) : 0 ≤ bin x k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast at h
    rw [bin_succ]
    exact mul_nonneg (ih (by linarith)) (div_nonneg (by linarith) (by positivity))

lemma bin_mono {x y : ℝ} {k : ℕ} (h : (k:ℝ) ≤ x + 1) (hxy : x ≤ y) : bin x k ≤ bin y k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast at h
    rw [bin_succ, bin_succ]
    refine mul_le_mul (ih (by linarith)) (div_le_div_of_nonneg_right (by linarith) (by positivity))
      (div_nonneg (by linarith) (by positivity)) (bin_nonneg (by linarith))

/-- the binomial coefficient is small when `k` is above `x ≥ 0` -/
lemma abs_bin_le_one {x : ℝ} (h0 : 0 ≤ x) {k : ℕ} (h : x < k) : |bin x k| ≤ 1 := by
  induction k with
  | zero => simp at h; linarith
  | succ k ih =>
    push_cast at h
    have hk : (0:ℝ) < (k:ℝ)+1 := by positivity
    rw [bin_succ, abs_mul, abs_div, abs_of_pos hk]
    rcases lt_or_ge x k with h1 | h1
    · have h2 : |x - k| / ((k:ℝ)+1) ≤ 1 := by
        rw [div_le_one hk, abs_le]; constructor <;> linarith
      calc |bin x k| * (|x - k| / ((k:ℝ)+1)) ≤ 1 * 1 :=
            mul_le_mul (ih h1) h2 (by positivity) (by norm_num)
        _ = 1 := by norm_num
    · have h2 : |bin x k| ≤ (k:ℝ)+1 := by
        rw [abs_of_nonneg (bin_nonneg (by linarith))]
        have := bin_mono (x := x) (y := ((k+1 : ℕ):ℝ)) (k := k) (by linarith) (by push_cast; linarith)
        rw [bin_nat, Nat.choose_succ_self_right] at this
        push_cast at this; exact this
      have h3 : |x - k| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      calc |bin x k| * (|x - k| / ((k:ℝ)+1)) ≤ ((k:ℝ)+1) * (1 / ((k:ℝ)+1)) :=
            mul_le_mul h2 (div_le_div_of_nonneg_right h3 hk.le) (by positivity) hk.le
        _ = 1 := by field_simp

/-- **Light terms.**  For `-τ ≤ x < k` the binomial coefficient is at most the one at `x = -τ`. -/
lemma abs_bin_le (hτ : 1 ≤ τ) {x : ℝ} (hx : -τ ≤ x) {k : ℕ} (h : x < k) : |bin x k| ≤ B τ k := by
  rcases lt_or_ge x 0 with h0 | h0
  · clear h
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : (0:ℝ) < (k:ℝ)+1 := by positivity
      rw [bin_succ, B_succ, abs_mul, abs_div, abs_of_pos hk]
      have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      refine mul_le_mul ih (div_le_div_of_nonneg_right ?_ hk.le) (by positivity)
        (le_trans zero_le_one (one_le_B hτ k))
      rw [abs_le]; constructor <;> linarith
  · exact (abs_bin_le_one h0 h).trans (one_le_B hτ k)

/-- **Heavy terms.**  For `x ≥ N` the coefficient of order `k ≤ m` is a small part of the one of order `m`. -/
lemma heavy_ratio {x : ℝ} {N : ℕ} (hx : (N:ℝ) ≤ x) {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ N) :
    bin x k * (N.choose m : ℝ) ≤ bin x m * (N.choose k : ℝ) := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hkm ih =>
    have h1 := ih (by omega)
    have hmN : (m:ℝ) + 1 ≤ N := by exact_mod_cast hm
    have hk : (0:ℝ) < (m:ℝ)+1 := by positivity
    have e : (N.choose (m+1) : ℝ) = (N.choose m : ℝ) * (((N:ℝ) - m) / (m+1)) := by
      rw [← bin_nat, ← bin_nat, bin_succ]
    rw [e, bin_succ]
    have h2 : 0 ≤ ((N:ℝ) - m) / (m+1) := div_nonneg (by linarith) hk.le
    have h3 : ((N:ℝ) - m) / (m+1) ≤ (x - m) / (m+1) := div_le_div_of_nonneg_right (by linarith) hk.le
    have h4 : 0 ≤ bin x m * (N.choose k : ℝ) := mul_nonneg (bin_nonneg (by linarith)) (Nat.cast_nonneg _)
    calc bin x k * ((N.choose m : ℝ) * (((N:ℝ) - m) / (m+1)))
        = (bin x k * (N.choose m : ℝ)) * (((N:ℝ) - m) / (m+1)) := by ring
      _ ≤ (bin x m * (N.choose k : ℝ)) * (((N:ℝ) - m) / (m+1)) := mul_le_mul_of_nonneg_right h1 h2
      _ ≤ (bin x m * (N.choose k : ℝ)) * ((x - m) / (m+1)) := mul_le_mul_of_nonneg_left h3 h4
      _ = _ := by ring

/-- the same between two orders above `N/2`: for `m ≤ k ≤ x < N` the ratio is at most the one at `N` -/
lemma middle_ratio {x : ℝ} {N : ℕ} (hx : x ≤ N) {k m : ℕ} (hkm : m ≤ k) (hk : (k:ℝ) ≤ x) :
    bin x k * (N.choose m : ℝ) ≤ bin x m * (N.choose k : ℝ) := by
  induction k, hkm using Nat.le_induction with
  | base => exact le_rfl
  | succ k hkm ih =>
    push_cast at hk
    have h1 := ih (by linarith)
    have hp : (0:ℝ) < (k:ℝ)+1 := by positivity
    have e : (N.choose (k+1) : ℝ) = (N.choose k : ℝ) * (((N:ℝ) - k) / (k+1)) := by
      rw [← bin_nat, ← bin_nat, bin_succ]
    rw [e, bin_succ]
    have h2 : 0 ≤ (x - k) / (k+1) := div_nonneg (by linarith) hp.le
    have h3 : (x - k) / (k+1) ≤ ((N:ℝ) - k) / (k+1) := div_le_div_of_nonneg_right (by linarith) hp.le
    have hmk : (m:ℝ) ≤ k := by exact_mod_cast hkm
    have h4 : 0 ≤ bin x m * (N.choose k : ℝ) := mul_nonneg (bin_nonneg (by linarith)) (Nat.cast_nonneg _)
    calc bin x k * ((x - k) / (k+1)) * (N.choose m : ℝ)
        = (bin x k * (N.choose m : ℝ)) * ((x - k) / (k+1)) := by ring
      _ ≤ (bin x m * (N.choose k : ℝ)) * ((x - k) / (k+1)) := mul_le_mul_of_nonneg_right h1 h2
      _ ≤ (bin x m * (N.choose k : ℝ)) * (((N:ℝ) - k) / (k+1)) := mul_le_mul_of_nonneg_left h3 h4
      _ = _ := by ring

end part1

/-! ## The test on the line, for exponents `x i ≥ -τ` -/

section part2

variable {ι : Type*} {τ δ : ℝ} {L : ℕ} {q x : ι → ℝ}

/-- **The test at the middle point.**  The sum `g w = ∑ q i * (1+w)^(x i)` has positive terms and exponents `x i ≥ -τ`.
It passes the test of order `L` if its Taylor coefficients of odd order `k ≤ L` at `w = 0` vanish,
or are at least not larger than `δ * B τ k * g 0`. -/
structure Passes (τ δ : ℝ) (L : ℕ) (q x : ι → ℝ) : Prop where
  pos : ∀ i, 0 ≤ q i
  low : ∀ i, -τ ≤ x i
  conv : ∀ k ≤ L, Summable fun i => q i * |bin (x i) k|
  eqs : ∀ k ≤ L, Odd k → |∑' i, q i * bin (x i) k| ≤ δ * B τ k * ∑' i, q i

namespace Passes

variable (h : Passes τ δ L q x)
include h

lemma sum_q : Summable q := by simpa using h.conv 0 (Nat.zero_le _)

lemma S_nonneg : 0 ≤ ∑' i, q i := tsum_nonneg h.pos

lemma sum_bin {k : ℕ} (hk : k ≤ L) : Summable fun i => q i * bin (x i) k := by
  refine Summable.of_abs ((h.conv k hk).congr fun i => ?_)
  rw [abs_mul, abs_of_nonneg (h.pos i)]

/-- a part of the terms, chosen by a condition that makes them positive, still converges -/
lemma sum_part {k : ℕ} (hk : k ≤ L) (p : ι → Prop) [DecidablePred p] :
    Summable fun i => if p i then q i * bin (x i) k else 0 := by
  refine Summable.of_norm_bounded (h.conv k hk) fun i => ?_
  split_ifs
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.pos i)]
  · rw [norm_zero]; exact mul_nonneg (h.pos i) (abs_nonneg _)

/-- **(i) Slow growth.**  One equation of odd order `k`, positivity, and the size of the light terms: that is the whole proof. -/
theorem slow_growth (hτ : 1 ≤ τ) {k : ℕ} (hk : Odd k) (hkL : k ≤ L) :
    ∑' i, (if (k:ℝ) ≤ x i then q i * bin (x i) k else 0) ≤ (1+δ) * B τ k * ∑' i, q i := by
  have h1 := h.sum_bin hkL
  have h2 := h.sum_q.mul_right (B τ k)
  have a : ∑' i, (if (k:ℝ) ≤ x i then q i * bin (x i) k else 0) ≤ ∑' i, (q i * bin (x i) k + q i * B τ k) := by
    refine (h.sum_part hkL _).tsum_le_tsum (fun i => ?_) (h1.add h2)
    have hq := h.pos i
    split_ifs with c
    · have := mul_nonneg hq (le_trans zero_le_one (one_le_B hτ k)); linarith
    · have := (abs_le.1 (abs_bin_le hτ (h.low i) (not_le.1 c))).1
      nlinarith
  rw [h1.tsum_add h2, tsum_mul_right] at a
  have b := (abs_le.1 (h.eqs k hkL hk)).2
  linarith

/-- the same for all odd orders, for the terms with `x i < 2 L` -/
lemma growth_below (hτ : 1 ≤ τ) (hδ : 0 ≤ δ) (hL : Odd L) {k : ℕ} (hk : Odd k) :
    Summable (fun i => if (k:ℝ) ≤ x i ∧ x i < 2*L then q i * bin (x i) k else 0) ∧
    ∑' i, (if (k:ℝ) ≤ x i ∧ x i < 2*L then q i * bin (x i) k else 0) ≤ (1+δ) * B τ k * ∑' i, q i := by
  have nn : ∀ i, 0 ≤ (if (k:ℝ) ≤ x i ∧ x i < 2*L then q i * bin (x i) k else 0) := by
    intro i
    split_ifs with c
    · exact mul_nonneg (h.pos i) (bin_nonneg (by linarith [c.1]))
    · exact le_rfl
  rcases le_or_gt k L with hkL | hkL
  · have le : ∀ i, (if (k:ℝ) ≤ x i ∧ x i < 2*L then q i * bin (x i) k else 0)
        ≤ if (k:ℝ) ≤ x i then q i * bin (x i) k else 0 := by
      intro i
      by_cases c : (k:ℝ) ≤ x i
      · rw [if_pos c]
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (h.pos i) (bin_nonneg (by linarith))
      · rw [if_neg c, if_neg (fun a => c a.1)]
    have s := h.sum_part hkL (fun i => (k:ℝ) ≤ x i)
    have s' := Summable.of_nonneg_of_le nn le s
    exact ⟨s', (s'.tsum_le_tsum le s).trans (h.slow_growth hτ hk hkL)⟩
  · have le : ∀ i, (if (k:ℝ) ≤ x i ∧ x i < 2*L then q i * bin (x i) k else 0)
        ≤ if (L:ℝ) ≤ x i then q i * bin (x i) L else 0 := by
      intro i
      have hLk : (L:ℝ) < k := by exact_mod_cast hkL
      by_cases c : (k:ℝ) ≤ x i ∧ x i < 2*L
      · rw [if_pos c, if_pos (by linarith [c.1])]
        refine mul_le_mul_of_nonneg_left ?_ (h.pos i)
        have r := middle_ratio (x := x i) (N := 2*L) (by push_cast; exact c.2.le) hkL.le c.1
        have m := Nat.choose_le_middle k (2*L)
        rw [Nat.mul_div_cancel_left L (by norm_num)] at m
        have m' : ((2*L).choose k : ℝ) ≤ ((2*L).choose L : ℝ) := by exact_mod_cast m
        have p : (0:ℝ) < ((2*L).choose L : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
        have b0 : 0 ≤ bin (x i) L := bin_nonneg (by linarith [c.1])
        exact le_of_mul_le_mul_right (r.trans (mul_le_mul_of_nonneg_left m' b0)) p
      · rw [if_neg c]
        split_ifs with d
        · exact mul_nonneg (h.pos i) (bin_nonneg (by linarith))
        · exact le_rfl
    have s := h.sum_part le_rfl (fun i => (L:ℝ) ≤ x i)
    have s' := Summable.of_nonneg_of_le nn le s
    refine ⟨s', (s'.tsum_le_tsum le s).trans ((h.slow_growth hτ hL le_rfl).trans ?_)⟩
    have := B_mono hτ hkL.le
    have S0 := h.S_nonneg
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by linarith)) S0

end Passes

/-- one power: only the odd binomial coefficients with `k ≤ x` are needed -/
lemma power_le (x : ℝ) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) {K : ℕ} (hK : x < K) :
    (1+w)^x ≤ (1+w) * (1 + 2 * ∑ k ∈ range K,
      if Odd k then (if (k:ℝ) ≤ x then bin x k else 0) * w^k else 0) := by
  have nn : ∀ k ∈ range K, 0 ≤ (if Odd k then (if (k:ℝ) ≤ x then bin x k else 0) * w^k else 0) := by
    intro k _
    split_ifs with a b
    · exact mul_nonneg (bin_nonneg (by linarith)) (by positivity)
    · simp
    · exact le_rfl
  rcases lt_or_ge x 0 with hx | hx
  · have a := Real.rpow_le_one_of_one_le_of_nonpos (by linarith : 1 ≤ 1+w) hx.le
    have b := Finset.sum_nonneg nn
    nlinarith
  · set n := ⌊x⌋₊ with hn
    have hnx : (n:ℝ) ≤ x := Nat.floor_le hx
    have hnK : n + 1 ≤ K := by
      have : n < K := (Nat.floor_lt hx).2 hK
      omega
    have a1 : (1+w)^x ≤ (1+w)^n * (1+w) := by
      calc (1+w)^x ≤ (1+w)^(((n+1 : ℕ)):ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; exact (Nat.lt_floor_add_one x).le)
        _ = _ := by rw [Real.rpow_natCast, pow_succ]
    have a2 : (1+w)^n - (1-w)^n = 2 * ∑ k ∈ range (n+1), if Odd k then (n.choose k : ℝ) * w^k else 0 := by
      have a := add_pow w 1 n
      have b := add_pow (-w) 1 n
      rw [add_comm w 1] at a
      rw [show (-w) + 1 = 1 - w by ring] at b
      rw [a, b, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases Nat.even_or_odd k with h | h
      · rw [if_neg (Nat.not_odd_iff_even.2 h), h.neg_pow]; ring
      · rw [if_pos h, h.neg_pow]; ring
    have a3 : (1-w)^n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have a4 : ∑ k ∈ range (n+1), (if Odd k then (n.choose k : ℝ) * w^k else 0)
        ≤ ∑ k ∈ range K, if Odd k then (if (k:ℝ) ≤ x then bin x k else 0) * w^k else 0 := by
      calc _ ≤ ∑ k ∈ range (n+1), (if Odd k then (if (k:ℝ) ≤ x then bin x k else 0) * w^k else 0) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkn : (k:ℝ) ≤ n := by have := Finset.mem_range.1 hk; exact_mod_cast (by omega : k ≤ n)
            split_ifs with h c
            · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [← bin_nat]; exact bin_mono (by linarith) hnx
            · exact absurd (hkn.trans hnx) c
            · exact le_rfl
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnK) fun k hk _ => nn k hk
    calc (1+w)^x ≤ (1+w)^n * (1+w) := a1
      _ ≤ _ := by nlinarith

/-- the odd part of the series of `(1-w)^(-τ)`, together with its first term `1` -/
lemma odd_B_le (hτ : 1 ≤ τ) {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) (K : ℕ) :
    1 + ∑ k ∈ range K, (if Odd k then B τ k * w^k else 0) ≤ (1-w)^(-τ) := by
  have hs := hasSum_B τ (w := w) (by rw [abs_of_nonneg h0]; exact h1)
  have nn : ∀ k, 0 ≤ B τ k * w^k := fun k =>
    mul_nonneg (le_trans zero_le_one (one_le_B hτ k)) (by positivity)
  have a := sum_le_hasSum (range (K+1)) (fun k _ => nn k) hs
  refine le_trans ?_ a
  rw [Finset.sum_range_succ', B_zero, pow_zero, mul_one, add_comm]
  refine add_le_add_left ?_ _
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m, K = m+1 := ⟨K-1, by omega⟩
    rw [Finset.sum_range_succ']
    simp only [Nat.not_odd_zero, if_false, add_zero]
    calc ∑ k ∈ range m, (if Odd (k+1) then B τ (k+1) * w^(k+1) else 0)
        ≤ ∑ k ∈ range m, B τ (k+1) * w^(k+1) := by
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs
          · exact le_rfl
          · exact nn _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun k _ _ => nn _

namespace Passes
variable (h : Passes τ δ L q x)
include h

/-- **(ii) The light terms converge inside,** with a bound that does not depend on `L`. -/
theorem light_terms (hτ : 1 ≤ τ) (hδ : 0 ≤ δ) (hL : Odd L) {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) :
    Summable (fun i => if x i < 2*L then q i * (1+w)^(x i) else 0) ∧
    ∑' i, (if x i < 2*L then q i * (1+w)^(x i) else 0) ≤ 2 * (1+δ) * (1+w) * (1-w)^(-τ) * ∑' i, q i := by
  set S := ∑' i, q i with hS
  have S0 : 0 ≤ S := h.S_nonneg
  let u : ℕ → ι → ℝ := fun k i => if (k:ℝ) ≤ x i ∧ x i < 2*L then q i * bin (x i) k else 0
  let G : ι → ℝ := fun i => (1+w) * (q i + 2 * ∑ k ∈ range (2*L), if Odd k then w^k * u k i else 0)
  have su : ∀ k ∈ range (2*L), Summable fun i => if Odd k then w^k * u k i else 0 := by
    intro k _
    by_cases hk : Odd k
    · simp only [if_pos hk]; exact (h.growth_below hτ hδ hL hk).1.mul_left _
    · simp only [if_neg hk]; exact summable_zero
  have sG : Summable G := (h.sum_q.add ((summable_sum su).mul_left 2)).mul_left (1+w)
  have nn : ∀ i, 0 ≤ (if x i < 2*L then q i * (1+w)^(x i) else 0) := by
    intro i
    split_ifs
    · exact mul_nonneg (h.pos i) (Real.rpow_nonneg (by linarith) _)
    · exact le_rfl
  have u0 : ∀ k i, 0 ≤ u k i := by
    intro k i
    by_cases c : (k:ℝ) ≤ x i ∧ x i < 2*L
    · simp only [u, if_pos c]; exact mul_nonneg (h.pos i) (bin_nonneg (by linarith [c.1]))
    · simp only [u, if_neg c]; exact le_rfl
  have le : ∀ i, (if x i < 2*L then q i * (1+w)^(x i) else 0) ≤ G i := by
    intro i
    by_cases c : x i < 2*L
    · rw [if_pos c]
      have a := mul_le_mul_of_nonneg_left (power_le (x i) h0 h1.le (K := 2*L) (by push_cast; exact c)) (h.pos i)
      refine a.trans (le_of_eq ?_)
      have e : q i * ∑ k ∈ range (2*L), (if Odd k then (if (k:ℝ) ≤ x i then bin (x i) k else 0) * w^k else 0)
          = ∑ k ∈ range (2*L), if Odd k then w^k * u k i else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : Odd k
        · simp only [if_pos hk, u]
          by_cases d : (k:ℝ) ≤ x i
          · rw [if_pos d, if_pos ⟨d, c⟩]; ring
          · rw [if_neg d, if_neg (fun a => d a.1)]; ring
        · simp only [if_neg hk, mul_zero]
      simp only [G]; rw [← e]; ring
    · rw [if_neg c]
      refine mul_nonneg (by linarith) (add_nonneg (h.pos i) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => ?_)))
      split_ifs
      · exact mul_nonneg (by positivity) (u0 k i)
      · exact le_rfl
  have sl := Summable.of_nonneg_of_le nn le sG
  refine ⟨sl, (sl.tsum_le_tsum le sG).trans ?_⟩
  have e : ∑' i, G i = (1+w) * (S + 2 * ∑ k ∈ range (2*L), if Odd k then w^k * ∑' i, u k i else 0) := by
    rw [tsum_mul_left, h.sum_q.tsum_add ((summable_sum su).mul_left 2), tsum_mul_left, Summable.tsum_finsetSum su]
    congr 3
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : Odd k
    · simp only [if_pos hk]; rw [tsum_mul_left]
    · simp only [if_neg hk]; rw [tsum_zero]
  rw [e]
  have b : ∑ k ∈ range (2*L), (if Odd k then w^k * ∑' i, u k i else 0)
      ≤ (1+δ) * S * ∑ k ∈ range (2*L), if Odd k then B τ k * w^k else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : Odd k
    · simp only [if_pos hk]
      have := mul_le_mul_of_nonneg_left (h.growth_below hτ hδ hL hk).2 (by positivity : 0 ≤ w^k)
      refine this.trans (le_of_eq ?_); ring
    · simp only [if_neg hk, mul_zero]; exact le_rfl
  have c := odd_B_le hτ h0 h1 (2*L)
  set O := ∑ k ∈ range (2*L), (if Odd k then B τ k * w^k else 0) with hO
  have d : S + 2 * ((1+δ) * S * O) ≤ 2 * (1+δ) * S * (1-w)^(-τ) := by
    have e1 : 0 ≤ (1+δ) * S := mul_nonneg (by linarith) S0
    have e2 := mul_le_mul_of_nonneg_left c e1
    have e3 : 0 ≤ δ * S := mul_nonneg hδ S0
    linarith
  calc (1+w) * (S + 2 * ∑ k ∈ range (2*L), if Odd k then w^k * ∑' i, u k i else 0)
      ≤ (1+w) * (2 * (1+δ) * S * (1-w)^(-τ)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = _ := by ring

/-- the heavy terms `x i ≥ 2 L` in every order `k ≤ L` -/
lemma heavy_order (hτ : 1 ≤ τ) (hL : Odd L) {k : ℕ} (hkL : k ≤ L) :
    (∑' i, if (2*L:ℝ) ≤ x i then q i * bin (x i) k else 0) * ((2*L).choose L : ℝ)
      ≤ (1+δ) * B τ L * (∑' i, q i) * ((2*L).choose k : ℝ) := by
  have s1 := h.sum_part hkL (fun i => (2*L:ℝ) ≤ x i)
  have s2 := h.sum_part le_rfl (fun i => (L:ℝ) ≤ x i)
  rw [← tsum_mul_right]
  have a : ∑' i, (if (2*L:ℝ) ≤ x i then q i * bin (x i) k else 0) * ((2*L).choose L : ℝ)
      ≤ ∑' i, (if (L:ℝ) ≤ x i then q i * bin (x i) L else 0) * ((2*L).choose k : ℝ) := by
    refine (s1.mul_right _).tsum_le_tsum (fun i => ?_) (s2.mul_right _)
    have hL0 : (0:ℝ) ≤ L := Nat.cast_nonneg L
    by_cases c : (2*L:ℝ) ≤ x i
    · rw [if_pos c, if_pos (by linarith), mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (heavy_ratio (N := 2*L) (by push_cast; exact c) hkL (by omega)) (h.pos i)
    · rw [if_neg c, zero_mul]
      split_ifs
      · exact mul_nonneg (mul_nonneg (h.pos i) (bin_nonneg (by linarith))) (Nat.cast_nonneg _)
      · simp
  rw [tsum_mul_right (a := ((2*L).choose k : ℝ))] at a
  exact a.trans (mul_le_mul_of_nonneg_right (h.slow_growth hτ hL le_rfl) (Nat.cast_nonneg _))

end Passes

/-- the central binomial coefficient is almost `4^L` -/
lemma four_pow_le {L : ℕ} (hL : 0 < L) : (4:ℝ)^L ≤ 2*L * ((2*L).choose L : ℝ) := by
  have := Nat.four_pow_le_two_mul_self_mul_centralBinom L hL
  rw [Nat.centralBinom_eq_two_mul_choose] at this
  exact_mod_cast this

namespace Passes
variable (h : Passes τ δ L q x)
include h

/-- **(iii) The heavy terms are weak.** -/
theorem heavy_terms (hτ : 1 ≤ τ) (hL : Odd L) :
    ∑' i, (if (2*L:ℝ) ≤ x i then q i else 0) ≤ (1+δ) * (2*L) * B τ L / 4^L * ∑' i, q i := by
  have a := h.heavy_order hτ hL (Nat.zero_le L)
  simp only [bin_zero, mul_one, Nat.choose_zero_right, Nat.cast_one] at a
  have b := four_pow_le hL.pos
  have p : (0:ℝ) < 4^L := by positivity
  have L0 : (0:ℝ) < 2*L := by have : (0:ℝ) < L := by exact_mod_cast hL.pos
                              linarith
  have n : 0 ≤ ∑' i, (if (2*L:ℝ) ≤ x i then q i else 0) := tsum_nonneg fun i => by
    split_ifs
    · exact h.pos i
    · exact le_rfl
  rw [div_mul_eq_mul_div, le_div_iff₀ p]
  calc (∑' i, if (2*L:ℝ) ≤ x i then q i else 0) * 4^L
      ≤ (∑' i, if (2*L:ℝ) ≤ x i then q i else 0) * (2*L * ((2*L).choose L : ℝ)) := mul_le_mul_of_nonneg_left b n
    _ = (2*L) * ((∑' i, if (2*L:ℝ) ≤ x i then q i else 0) * ((2*L).choose L : ℝ)) := by ring
    _ ≤ (2*L) * ((1+δ) * B τ L * ∑' i, q i) := mul_le_mul_of_nonneg_left a L0.le
    _ = _ := by ring

end Passes

end part2

/-! ## The error inside, on the line -/

section part3

variable {ι : Type*} {τ δ : ℝ} {L : ℕ} {q x : ι → ℝ}

/-- a rough bound for all orders at once, only used to exchange two sums -/
lemma abs_bin_le_rough (hτ : 1 ≤ τ) {y : ℝ} (hy : -τ ≤ y) {N : ℕ} (hN : y < N) (k : ℕ) :
    |bin y k| ≤ 2^N * B τ k := by
  have hB := one_le_B hτ k
  have h2 : (1:ℝ) ≤ 2^N := one_le_pow₀ (by norm_num)
  rcases lt_or_ge y k with c | c
  · have := abs_bin_le hτ hy c
    nlinarith
  · have a : bin y k ≤ (N.choose k : ℝ) := by
      rw [← bin_nat]; exact bin_mono (by linarith) hN.le
    have b : (N.choose k : ℝ) ≤ 2^N := by exact_mod_cast Nat.choose_le_two_pow N k
    rw [abs_of_nonneg (bin_nonneg (by linarith))]
    nlinarith

lemma hasSum_choose (N : ℕ) (w : ℝ) (hw : |w| < 1) : HasSum (fun k => (N.choose k : ℝ) * w^k) ((1+w)^N) := by
  have a := hasSum_bin (N:ℝ) hw
  simp only [bin_nat, Real.rpow_natCast] at a
  exact a

/-- the tail of the series of `(1-w)^(-τ)` -/
lemma hasSum_tail {w : ℝ} (hw : |w| < 1) (L : ℕ) (C : ℝ) :
    HasSum (fun k => if k ≤ L then 0 else C * B τ (k-(L+1)) * w^k) (C * w^(L+1) * (1-w)^(-τ)) := by
  set f : ℕ → ℝ := fun k => if k ≤ L then 0 else C * B τ (k-(L+1)) * w^k with hf
  have z : ∑ i ∈ range (L+1), f i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [hf]; rw [if_pos (by have := Finset.mem_range.1 hi; omega)]
  have b : HasSum (fun n => f (n + (L+1))) (C * w^(L+1) * (1-w)^(-τ)) := by
    refine ((hasSum_B τ hw).mul_left (C * w^(L+1))).congr_fun ?_ |> fun h => h
    intro n
    simp only [hf]; rw [if_neg (by omega), Nat.add_sub_cancel, pow_add]; ring
  have c := (hasSum_nat_add_iff (L+1)).1 b
  rwa [z, add_zero] at c

namespace Passes
variable (h : Passes τ δ L q x)
include h

/-- the light terms are sums of their Taylor series, also after adding them up -/
lemma taylor (hτ : 1 ≤ τ) {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) :
    ∑' i, (if x i < 2*L then q i * ((1+w)^(x i) - (1-w)^(x i)) else 0)
      = ∑' k, (if Odd k then 2 * w^k * ∑' i, (if x i < 2*L then q i * bin (x i) k else 0) else 0) := by
  have hw : |w| < 1 := by rwa [abs_of_nonneg h0]
  let f : ι → ℕ → ℝ := fun i k => if x i < 2*L then q i * (if Odd k then 2 * bin (x i) k * w^k else 0) else 0
  have row : ∀ i, HasSum (f i) (if x i < 2*L then q i * ((1+w)^(x i) - (1-w)^(x i)) else 0) := by
    intro i
    by_cases c : x i < 2*L
    · simp only [f, if_pos c]
      refine HasSum.mul_left _ ?_
      have a := hasSum_bin (x i) hw
      have b := hasSum_bin (x i) (w := -w) (by rwa [abs_neg])
      rw [← sub_eq_add_neg] at b
      refine (a.sub b).congr_fun ?_ |> fun h => h
      intro k
      rcases Nat.even_or_odd k with e | e
      · rw [if_neg (Nat.not_odd_iff_even.2 e), e.neg_pow]; ring
      · rw [if_pos e, e.neg_pow]; ring
    · simp only [f, if_neg c]; exact hasSum_zero
  have hs : Summable (Function.uncurry f) := by
    have a := h.sum_q
    have b := ((hasSum_B τ hw).summable.mul_left (2 * 2^(2*L)))
    have c := a.mul_of_nonneg b h.pos (fun k => mul_nonneg (by positivity)
      (mul_nonneg (le_trans zero_le_one (one_le_B hτ k)) (by positivity)))
    refine Summable.of_norm_bounded c ?_
    rintro ⟨i, k⟩
    simp only [Function.uncurry, f]
    have B0 : 0 ≤ B τ k := le_trans zero_le_one (one_le_B hτ k)
    by_cases c : x i < 2*L
    · rw [if_pos c, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h.pos i)]
      refine mul_le_mul_of_nonneg_left ?_ (h.pos i)
      split_ifs
      · have r := abs_bin_le_rough hτ (h.low i) (N := 2*L) (by push_cast; exact c) k
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ w^k), abs_of_pos (by norm_num : (0:ℝ) < 2)]
        have wk : 0 ≤ w^k := by positivity
        calc 2 * |bin (x i) k| * w^k ≤ 2 * (2^(2*L) * B τ k) * w^k := by gcongr
          _ = _ := by ring
      · rw [abs_zero]; positivity
    · rw [if_neg c, norm_zero]
      exact mul_nonneg (h.pos i) (by positivity)
  calc _ = ∑' i, ∑' k, f i k := by
        refine tsum_congr fun i => ?_
        exact (row i).tsum_eq.symm
    _ = ∑' k, ∑' i, f i k := (hs.tsum_comm).symm
    _ = _ := by
        refine tsum_congr fun k => ?_
        by_cases e : Odd k
        · simp only [f, if_pos e]
          rw [← tsum_mul_left]
          refine tsum_congr fun i => ?_
          split_ifs <;> ring
        · simp only [f, if_neg e, mul_zero, ite_self, tsum_zero]

/-- the Taylor coefficients of the light terms: small up to order `L` because of the equations,
and later because the terms are light -/
lemma coefficient (hτ : 1 ≤ τ) (hδ : 0 ≤ δ) (hL : Odd L) {k : ℕ} (hk : Odd k) :
    |∑' i, (if x i < 2*L then q i * bin (x i) k else 0)|
      ≤ (if k ≤ L then δ * B τ k * ∑' i, q i else B τ k * ∑' i, q i)
        + (1+δ) * B τ L * (∑' i, q i) * (2*L/4^L) * ((2*L).choose k : ℝ) := by
  set S := ∑' i, q i with hS
  have S0 : 0 ≤ S := h.S_nonneg
  have C0 : (0:ℝ) < ((2*L).choose L : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have inv : 1/((2*L).choose L : ℝ) ≤ 2*L/4^L := by
    rw [div_le_div_iff₀ C0 (by positivity), one_mul]; exact four_pow_le hL.pos
  have A0 : 0 ≤ (1+δ) * B τ L * S :=
    mul_nonneg (mul_nonneg (by linarith) (le_trans zero_le_one (one_le_B hτ L))) S0
  have ck0 : (0:ℝ) ≤ ((2*L).choose k : ℝ) := Nat.cast_nonneg _
  -- the common last step
  have last : ∀ H : ℝ, H * ((2*L).choose L : ℝ) ≤ (1+δ) * B τ L * S * ((2*L).choose k : ℝ) →
      H ≤ (1+δ) * B τ L * S * (2*L/4^L) * ((2*L).choose k : ℝ) := by
    intro H hH
    rw [← le_div_iff₀ C0] at hH
    refine hH.trans ?_
    calc (1+δ) * B τ L * S * ((2*L).choose k : ℝ) / ((2*L).choose L : ℝ)
        = ((1+δ) * B τ L * S * ((2*L).choose k : ℝ)) * (1/((2*L).choose L : ℝ)) := by ring
      _ ≤ ((1+δ) * B τ L * S * ((2*L).choose k : ℝ)) * (2*L/4^L) :=
          mul_le_mul_of_nonneg_left inv (mul_nonneg A0 ck0)
      _ = _ := by ring
  rcases le_or_gt k L with hkL | hkL
  · rw [if_pos hkL]
    have s1 := h.sum_part hkL (fun i => x i < 2*L)
    have s2 := h.sum_part hkL (fun i => (2*L:ℝ) ≤ x i)
    have e : ∑' i, (if x i < 2*L then q i * bin (x i) k else 0)
        = ∑' i, q i * bin (x i) k - ∑' i, (if (2*L:ℝ) ≤ x i then q i * bin (x i) k else 0) := by
      rw [← (h.sum_bin hkL).tsum_sub s2]
      refine tsum_congr fun i => ?_
      by_cases c : x i < 2*L
      · rw [if_pos c, if_neg (not_le.2 c), sub_zero]
      · rw [if_neg c, if_pos (not_lt.1 c), sub_self]
    have n : 0 ≤ ∑' i, (if (2*L:ℝ) ≤ x i then q i * bin (x i) k else 0) := tsum_nonneg fun i => by
      split_ifs with c
      · have hkL' : (k:ℝ) ≤ L := by exact_mod_cast hkL
        have : (0:ℝ) ≤ L := Nat.cast_nonneg L
        exact mul_nonneg (h.pos i) (bin_nonneg (by linarith))
      · exact le_rfl
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg n]
    exact add_le_add (h.eqs k hkL hk) (last _ (h.heavy_order hτ hL hkL))
  · rw [if_neg (not_le.2 hkL)]
    obtain ⟨s1, -⟩ := h.growth_below hτ hδ hL hk
    have s2 := h.sum_q.mul_left (B τ k)
    have m : (∑' i, if (k:ℝ) ≤ x i ∧ x i < 2*L then q i * bin (x i) k else 0) * ((2*L).choose L : ℝ)
        ≤ (1+δ) * B τ L * S * ((2*L).choose k : ℝ) := by
      have sL := h.sum_part le_rfl (fun i => (L:ℝ) ≤ x i)
      rw [← tsum_mul_right]
      have a : ∑' i, (if (k:ℝ) ≤ x i ∧ x i < 2*L then q i * bin (x i) k else 0) * ((2*L).choose L : ℝ)
          ≤ ∑' i, (if (L:ℝ) ≤ x i then q i * bin (x i) L else 0) * ((2*L).choose k : ℝ) := by
        refine (s1.mul_right _).tsum_le_tsum (fun i => ?_) (sL.mul_right _)
        have hLk : (L:ℝ) < k := by exact_mod_cast hkL
        by_cases c : (k:ℝ) ≤ x i ∧ x i < 2*L
        · rw [if_pos c, if_pos (by linarith [c.1]), mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (middle_ratio (N := 2*L) (by push_cast; exact c.2.le) hkL.le c.1) (h.pos i)
        · rw [if_neg c, zero_mul]
          split_ifs
          · exact mul_nonneg (mul_nonneg (h.pos i) (bin_nonneg (by linarith))) ck0
          · simp
      rw [tsum_mul_right (a := ((2*L).choose k : ℝ))] at a
      exact a.trans (mul_le_mul_of_nonneg_right (h.slow_growth hτ hL le_rfl) ck0)
    have t : ‖∑' i, (if x i < 2*L then q i * bin (x i) k else 0)‖
        ≤ ∑' i, (B τ k * q i + if (k:ℝ) ≤ x i ∧ x i < 2*L then q i * bin (x i) k else 0) := by
      refine tsum_of_norm_bounded (s2.add s1).hasSum fun i => ?_
      have B0 : 0 ≤ B τ k := le_trans zero_le_one (one_le_B hτ k)
      by_cases c : x i < 2*L
      · rw [if_pos c, Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.pos i)]
        by_cases d : (k:ℝ) ≤ x i
        · rw [if_pos ⟨d, c⟩, abs_of_nonneg (bin_nonneg (by linarith))]
          have := mul_nonneg B0 (h.pos i); linarith
        · rw [if_neg (fun a => d a.1), add_zero, mul_comm (B τ k)]
          exact mul_le_mul_of_nonneg_left (abs_bin_le hτ (h.low i) (not_le.1 d)) (h.pos i)
      · rw [if_neg c, if_neg (fun a => c a.2), norm_zero, add_zero]
        exact mul_nonneg B0 (h.pos i)
    rw [Real.norm_eq_abs, s2.tsum_add s1, tsum_mul_left] at t
    exact t.trans (add_le_add le_rfl (last _ m))

/-- **(iv) Inside, the light terms obey the full equation up to an exponentially small error.** -/
theorem error_inside (hτ : 1 ≤ τ) (hδ : 0 ≤ δ) (hL : Odd L) {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) :
    |∑' i, (if x i < 2*L then q i * ((1+w)^(x i) - (1-w)^(x i)) else 0)|
      ≤ (2 * (1+δ) * (2*L+1) * B τ (L+1) * ((1+w)/2)^(2*L) + δ) * (1-w)^(-τ) * ∑' i, q i := by
  set S := ∑' i, q i with hS
  have S0 : 0 ≤ S := h.S_nonneg
  have hw : |w| < 1 := by rwa [abs_of_nonneg h0]
  have P0 : 0 < 1 - w := by linarith
  have P1 : 1 ≤ (1-w)^(-τ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos P0 (by linarith) (by linarith)
  have Pw : 0 ≤ (1+w)^(-τ) := Real.rpow_nonneg (by linarith) _
  have BL := one_le_B hτ L
  have BL1 := one_le_B hτ (L+1)
  have Bm := B_mono hτ (Nat.le_succ L)
  -- three series that together bound all coefficients
  have a1 : HasSum (fun k => δ * S * (B τ k * w^k - B τ k * (-w)^k)) (δ * S * ((1-w)^(-τ) - (1+w)^(-τ))) := by
    have b := hasSum_B τ (w := -w) (by rwa [abs_neg])
    rw [sub_neg_eq_add] at b
    exact ((hasSum_B τ hw).sub b).mul_left _
  have a2 := hasSum_tail (τ := τ) hw L (2 * S * B τ (L+1))
  have a3 := (hasSum_choose (2*L) w hw).mul_left (2 * ((1+δ) * B τ L * S * (2*L/4^L)))
  have bound : ∀ k, ‖(if Odd k then 2 * w^k * ∑' i, (if x i < 2*L then q i * bin (x i) k else 0) else 0)‖
      ≤ δ * S * (B τ k * w^k - B τ k * (-w)^k)
        + (if k ≤ L then 0 else 2 * S * B τ (L+1) * B τ (k-(L+1)) * w^k)
        + 2 * ((1+δ) * B τ L * S * (2*L/4^L)) * (((2*L).choose k : ℝ) * w^k) := by
    intro k
    have wk : 0 ≤ w^k := by positivity
    have B0 : 0 ≤ B τ k := le_trans zero_le_one (one_le_B hτ k)
    have t2 : 0 ≤ (if k ≤ L then 0 else 2 * S * B τ (L+1) * B τ (k-(L+1)) * w^k) := by
      split_ifs
      · exact le_rfl
      · have := one_le_B hτ (k-(L+1)); positivity
    have t3 : 0 ≤ 2 * ((1+δ) * B τ L * S * (2*L/4^L)) * (((2*L).choose k : ℝ) * w^k) := by positivity
    by_cases e : Odd k
    · rw [if_pos e, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * w^k), e.neg_pow]
      have c := mul_le_mul_of_nonneg_left (h.coefficient hτ hδ hL e) (by positivity : 0 ≤ 2 * w^k)
      refine c.trans ?_
      by_cases d : k ≤ L
      · rw [if_pos d, if_pos d]; apply le_of_eq; ring
      · rw [if_neg d, if_neg d]
        have m : B τ k ≤ B τ (L+1) * B τ (k-(L+1)) := by
          have := B_add_le hτ (L+1) (k-(L+1))
          rwa [show L+1+(k-(L+1)) = k by omega] at this
        have m' := mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ 2 * w^k * S)
        have t1 : 0 ≤ δ * S * (B τ k * w^k - B τ k * -w^k) := by
          have : 0 ≤ B τ k * w^k := mul_nonneg B0 wk
          exact mul_nonneg (mul_nonneg hδ S0) (by linarith)
        calc 2 * w^k * (B τ k * S + (1+δ) * B τ L * S * (2*L/4^L) * ((2*L).choose k : ℝ))
            = 2 * w^k * S * B τ k + 2 * ((1+δ) * B τ L * S * (2*L/4^L)) * (((2*L).choose k : ℝ) * w^k) := by ring
          _ ≤ 2 * w^k * S * (B τ (L+1) * B τ (k-(L+1)))
              + 2 * ((1+δ) * B τ L * S * (2*L/4^L)) * (((2*L).choose k : ℝ) * w^k) := by linarith
          _ ≤ _ := by linarith
    · rw [if_neg e, norm_zero, (Nat.not_odd_iff_even.1 e).neg_pow, sub_self, mul_zero, zero_add]
      exact add_nonneg t2 t3
  rw [h.taylor hτ h0 h1, ← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded ((a1.add a2).add a3) bound).trans ?_
  -- put the three sums together
  have z : w ≤ ((1+w)/2)^2 := by nlinarith [sq_nonneg (1-w)]
  have z1 : w^(L+1) ≤ ((1+w)/2)^(2*L) := by
    calc w^(L+1) = w^L * w := pow_succ _ _
      _ ≤ w^L * 1 := mul_le_mul_of_nonneg_left h1.le (by positivity)
      _ = w^L := mul_one _
      _ ≤ (((1+w)/2)^2)^L := pow_le_pow_left₀ h0 z L
      _ = _ := by rw [← pow_mul]
  have z2 : 2*(L:ℝ)/4^L * (1+w)^(2*L) = 2*L * ((1+w)/2)^(2*L) := by
    rw [div_pow, pow_mul 2 2 L]; norm_num; ring
  set Z := ((1+w)/2)^(2*L) with hZ
  have Z0 : 0 ≤ Z := by positivity
  set P := (1-w)^(-τ) with hP
  have L0 : (0:ℝ) ≤ L := Nat.cast_nonneg L
  have c1 : δ * S * (P - (1+w)^(-τ)) ≤ δ * S * P :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hδ S0)
  have c2 : 2 * S * B τ (L+1) * w^(L+1) * P ≤ 2 * (1+δ) * S * B τ (L+1) * Z * P := by
    have : 2 * S * B τ (L+1) * w^(L+1) ≤ 2 * (1+δ) * S * B τ (L+1) * Z := by
      calc 2 * S * B τ (L+1) * w^(L+1) ≤ 2 * S * B τ (L+1) * Z := mul_le_mul_of_nonneg_left z1 (by positivity)
        _ ≤ (1+δ) * (2 * S * B τ (L+1) * Z) := by
            have : 0 ≤ 2 * S * B τ (L+1) * Z := by positivity
            nlinarith
        _ = _ := by ring
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have c3 : 2 * ((1+δ) * B τ L * S * (2*L/4^L)) * (1+w)^(2*L) ≤ 2 * (1+δ) * S * B τ (L+1) * (2*L) * Z * P := by
    calc 2 * ((1+δ) * B τ L * S * (2*L/4^L)) * (1+w)^(2*L)
        = 2 * (1+δ) * S * B τ L * (2*(L:ℝ)/4^L * (1+w)^(2*L)) := by ring
      _ = 2 * (1+δ) * S * B τ L * (2*L * Z) := by rw [z2]
      _ ≤ 2 * (1+δ) * S * B τ (L+1) * (2*L * Z) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Bm (by positivity)) (by positivity)
      _ = 2 * (1+δ) * S * B τ (L+1) * (2*L) * Z * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left P1 (by positivity)
  calc _ ≤ δ * S * P + 2 * (1+δ) * S * B τ (L+1) * Z * P + 2 * (1+δ) * S * B τ (L+1) * (2*L) * Z * P := by linarith
    _ = _ := by ring

end Passes

end part3

/-! ## All orders, and the link to the derivatives -/

section part4

variable {ι : Type*} {τ δ : ℝ} {L : ℕ} {q x : ι → ℝ}

/-- the bound of `error_inside` goes to zero -/
lemma bound_to_zero (hτ : 1 ≤ τ) {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) :
    Filter.Tendsto (fun p : ℕ => (2*((2*p+1 : ℕ):ℝ)+1) * B τ ((2*p+1)+1) * ((1+w)/2)^(2*(2*p+1)))
      Filter.atTop (nhds 0) := by
  set r := (1+w)/2 with hr
  have r0 : 0 ≤ r := by rw [hr]; linarith
  have r1 : r < 1 := by rw [hr]; linarith
  have hs := hasSum_B τ (w := r) (by rwa [abs_of_nonneg r0])
  set K := (1-r)^(-τ) with hK
  have B0 : ∀ k, 0 ≤ B τ k := fun k => le_trans zero_le_one (one_le_B hτ k)
  have b : ∀ k, B τ k * r^k ≤ K := fun k =>
    le_hasSum hs k (fun j _ => mul_nonneg (B0 j) (by positivity))
  have hr2 : r^2 < 1 := by nlinarith
  have t1 := tendsto_self_mul_const_pow_of_lt_one (sq_nonneg r) hr2
  have t2 := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) hr2
  have t3 : Filter.Tendsto (fun p : ℕ => K * (4 * ((p:ℝ) * (r^2)^p) + 3 * (r^2)^p)) Filter.atTop (nhds 0) := by
    have := ((t1.const_mul 4).add (t2.const_mul 3)).const_mul K
    simpa using this
  refine squeeze_zero (fun p => ?_) (fun p => ?_) t3
  · have := B0 (2*p+1+1); positivity
  · have e : r^(2*(2*p+1)) = r^(2*p+1+1) * (r^2)^p := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have f : 0 ≤ (4*(p:ℝ)+3) * (r^2)^p := by positivity
    calc (2*((2*p+1 : ℕ):ℝ)+1) * B τ (2*p+1+1) * r^(2*(2*p+1))
        = (B τ (2*p+1+1) * r^(2*p+1+1)) * ((4*(p:ℝ)+3) * (r^2)^p) := by rw [e]; push_cast; ring
      _ ≤ K * ((4*(p:ℝ)+3) * (r^2)^p) := mul_le_mul_of_nonneg_right (b _) f
      _ = _ := by ring

/-- **(v) The middle point is enough.**  If all equations of odd order hold at the middle point, then the sum converges
for all `0 ≤ w < 1`, with an explicit bound, and it is even: the full equation holds. -/
theorem all_orders (hτ : 1 ≤ τ) (h : ∀ L, Passes τ 0 L q x) {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) :
    Summable (fun i => q i * (1+w)^(x i)) ∧
    ∑' i, q i * (1+w)^(x i) ≤ 2 * (1+w) * (1-w)^(-τ) * ∑' i, q i ∧
    ∑' i, q i * (1+w)^(x i) = ∑' i, q i * (1-w)^(x i) := by
  have pos := (h 0).pos
  have low := (h 0).low
  have nn : ∀ i, 0 ≤ q i * (1+w)^(x i) := fun i => mul_nonneg (pos i) (Real.rpow_nonneg (by linarith) _)
  have fin : ∀ s : Finset ι, ∑ i ∈ s, q i * (1+w)^(x i) ≤ 2 * (1+w) * (1-w)^(-τ) * ∑' i, q i := by
    intro s
    set m := s.sup (fun i => ⌈x i⌉₊) with hm
    have hL : Odd (2*m+1) := ⟨m, rfl⟩
    obtain ⟨a, b⟩ := (h (2*m+1)).light_terms hτ le_rfl hL h0 h1
    have c : ∑ i ∈ s, q i * (1+w)^(x i)
        = ∑ i ∈ s, if x i < 2*((2*m+1 : ℕ):ℝ) then q i * (1+w)^(x i) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have d : x i ≤ (m:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Finset.le_sup (f := fun i => ⌈x i⌉₊) hi)
      have : (0:ℝ) ≤ m := Nat.cast_nonneg m
      rw [if_pos (by push_cast; linarith)]
    rw [c]
    refine (a.sum_le_tsum s fun i _ => ?_).trans (b.trans (le_of_eq (by ring)))
    split_ifs
    · exact nn i
    · exact le_rfl
  have s1 := summable_of_sum_le nn fin
  have s2 : Summable (fun i => q i * (1-w)^(x i)) := by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (pos i) (Real.rpow_nonneg (by linarith) _))
      (fun i => mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) (low i)) (pos i))
      ((h 0).sum_q.mul_right _)
  refine ⟨s1, s1.tsum_le_of_sum_le fin, ?_⟩
  -- the light parts converge to the whole sum, and their errors go to zero
  have s3 : Summable (fun i => q i * ((1+w)^(x i) - (1-w)^(x i))) := (s1.sub s2).congr fun i => by ring
  have t1 : Filter.Tendsto (fun p : ℕ => ∑' i, if x i < 2*((2*p+1 : ℕ):ℝ) then q i * ((1+w)^(x i) - (1-w)^(x i)) else 0)
      Filter.atTop (nhds (∑' i, q i * ((1+w)^(x i) - (1-w)^(x i)))) := by
    refine tendsto_tsum_of_dominated_convergence s3.norm (fun i => ?_) (Filter.Eventually.of_forall fun p i => ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop ⌈x i⌉₊] with p hp
      have d : x i ≤ (p:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hp)
      have : (0:ℝ) ≤ p := Nat.cast_nonneg p
      rw [if_pos (by push_cast; linarith)]
    · split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _
  have t2 : Filter.Tendsto (fun p : ℕ => ∑' i, if x i < 2*((2*p+1 : ℕ):ℝ) then q i * ((1+w)^(x i) - (1-w)^(x i)) else 0)
      Filter.atTop (nhds 0) := by
    have b := ((bound_to_zero hτ h0 h1).const_mul 2).mul_const ((1-w)^(-τ) * ∑' i, q i)
    rw [mul_zero, zero_mul] at b
    refine squeeze_zero_norm (fun p => ?_) b
    have e := (h (2*p+1)).error_inside hτ le_rfl ⟨p, rfl⟩ h0 h1
    rw [Real.norm_eq_abs]
    refine e.trans (le_of_eq ?_)
    ring
  have z := tendsto_nhds_unique t1 t2
  have e : ∑' i, q i * ((1+w)^(x i) - (1-w)^(x i)) = ∑' i, q i * (1+w)^(x i) - ∑' i, q i * (1-w)^(x i) := by
    rw [← s1.tsum_sub s2]; exact tsum_congr fun i => by ring
  linarith [e.symm.trans z]

/-! ### The equations in the usual form: derivatives of `(1-w)^t * ∑ q i * (1+w)^(E i)` -/

/-- The Taylor coefficient of order `M` at `w = 0` of `(1-w)^t * ∑ q i * (1+w)^(E i)`,
that is `1/M!` times the derivative of order `M` of one side of the crossing equation. -/
noncomputable def Q (q E : ι → ℝ) (t : ℝ) (M : ℕ) : ℝ :=
  ∑ c ∈ antidiagonal M, (-1)^c.1 * bin t c.1 * ∑' i, q i * bin (E i) c.2

open PowerSeries in
/-- dividing by the even function `(1-w^2)^t` mixes only orders of the same parity -/
lemma shift (t : ℝ) : ∃ U : ℕ → ℝ, (∀ a, Odd a → U a = 0) ∧ ∀ (E : ℝ) (M : ℕ),
    bin (E - t) M = ∑ c ∈ antidiagonal M, U c.1 * ∑ d ∈ antidiagonal c.2, (-1)^d.1 * bin t d.1 * bin E d.2 := by
  let P : ℝ → ℝ⟦X⟧ := fun r => binomialSeries ℝ r
  let N : ℝ⟦X⟧ →+* ℝ⟦X⟧ := rescale (-1 : ℝ)
  have cP : ∀ r n, coeff n (P r) = bin r n := by
    intro r n; simp only [P, binomialSeries_coeff, smul_eq_mul, mul_one, bin_eq_choose]
  have cN : ∀ f n, coeff n (N f) = (-1)^n * coeff n f := by intro f n; simp only [N, coeff_rescale]
  have NN : ∀ f, N (N f) = f := by
    intro f; ext n; rw [cN, cN, ← mul_assoc, ← mul_pow]; norm_num
  have PP : ∀ r s, P (r + s) = P r * P s := fun r s => binomialSeries_add r s
  have P0 : P 0 = 1 := binomialSeries_zero
  let U := N (P (-t)) * P (-t)
  have NU : N U = U := by simp only [U]; rw [RingHom.map_mul N, NN, mul_comm]
  refine ⟨fun a => coeff a U, fun a ha => ?_, fun E M => ?_⟩
  · have e := cN U a
    rw [NU, ha.neg_one_pow] at e
    show coeff a U = 0
    linarith
  · have e : P (E - t) = U * (N (P t) * P E) := by
      have a : N (P (-t)) * N (P t) = 1 := by rw [← RingHom.map_mul N, ← PP, neg_add_cancel, P0, RingHom.map_one N]
      calc P (E - t) = P (-t) * P E := by rw [← PP]; congr 1; ring
        _ = (N (P (-t)) * N (P t)) * (P (-t) * P E) := by rw [a, one_mul]
        _ = _ := by simp only [U]; ring
    rw [← cP, e, coeff_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    have e2 : coeff c.2 (N (P t) * P E) = ∑ d ∈ antidiagonal c.2, (-1)^d.1 * bin t d.1 * bin E d.2 := by
      rw [coeff_mul]
      exact Finset.sum_congr rfl fun d _ => by rw [cN, cP, cP]
    rw [e2]

/-- **The usual test is this test.**  `E i ≥ 0` are the powers of `z`, `t = 2 s` is twice the size of sigma. -/
theorem passes_of_derivatives {E : ι → ℝ} {t : ℝ} (hq : ∀ i, 0 ≤ q i) (hE : ∀ i, 0 ≤ E i)
    (conv : ∀ k ≤ L, Summable fun i => q i * |bin (E i) k|) (eqs : ∀ M ≤ L, Odd M → Q q E t M = 0) :
    Passes (max 1 t) 0 L q (fun i => E i - t) := by
  obtain ⟨U, U0, hU⟩ := shift t
  have sb : ∀ k ≤ L, Summable fun i => q i * bin (E i) k := by
    intro k hk
    refine Summable.of_abs ((conv k hk).congr fun i => ?_)
    rw [abs_mul, abs_of_nonneg (hq i)]
  have form : ∀ M i, q i * bin (E i - t) M
      = ∑ c ∈ antidiagonal M, U c.1 * ∑ d ∈ antidiagonal c.2, (-1)^d.1 * bin t d.1 * (q i * bin (E i) d.2) := by
    intro M i
    rw [hU, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  have s1 : ∀ M ≤ L, ∀ c ∈ antidiagonal M, ∀ d ∈ antidiagonal c.2,
      Summable fun i => (-1)^d.1 * bin t d.1 * (q i * bin (E i) d.2) := by
    intro M hM c hc d hd
    have h1 := mem_antidiagonal.1 hc
    have h2 := mem_antidiagonal.1 hd
    exact (sb d.2 (by omega)).mul_left _
  have s2 : ∀ M ≤ L, ∀ c ∈ antidiagonal M,
      Summable fun i => U c.1 * ∑ d ∈ antidiagonal c.2, (-1)^d.1 * bin t d.1 * (q i * bin (E i) d.2) :=
    fun M hM c hc => (summable_sum (s1 M hM c hc)).mul_left _
  have s3 : ∀ M ≤ L, Summable fun i => q i * bin (E i - t) M := by
    intro M hM
    simp only [form M]
    exact summable_sum (s2 M hM)
  refine ⟨hq, fun i => ?_, fun k hk => ?_, fun M hM hodd => ?_⟩
  · have := le_max_right 1 t; have := hE i; linarith
  · refine (s3 k hk).abs.congr fun i => ?_
    rw [abs_mul, abs_of_nonneg (hq i)]
  · have z : ∑' i, q i * bin (E i - t) M = 0 := by
      simp only [form M]
      rw [Summable.tsum_finsetSum (s2 M hM)]
      refine Finset.sum_eq_zero fun c hc => ?_
      rw [tsum_mul_left, Summable.tsum_finsetSum (s1 M hM c hc)]
      have h1 := mem_antidiagonal.1 hc
      rcases Nat.even_or_odd c.1 with e | e
      · have o : Odd c.2 := by
          rcases Nat.even_or_odd c.2 with e' | e'
          · exact absurd (h1 ▸ e.add e') (Nat.not_even_iff_odd.2 hodd)
          · exact e'
        have := eqs c.2 (by omega) o
        simp only [Q] at this
        simp only [tsum_mul_left]
        rw [this, mul_zero]
      · rw [U0 _ e, zero_mul]
    rw [z]; simp

end part4

/-! ## The results on the line in the usual variable -/

section part5

variable {ι : Type*} {L : ℕ}

/-! ### The results in the usual variable `z = (1+w)/2` -/

lemma to_z {z : ℝ} (h0 : 0 < z) (h1 : z < 1) (E t : ℝ) :
    (2*z*(1-z))^t * ((1/2)^E * (2*z)^(E-t)) = (1-z)^t * z^E := by
  have a : 0 < 2*z := by linarith
  have b : (0:ℝ) < (2*z)^t := Real.rpow_pos_of_pos a t
  have c : (1/2:ℝ)^E * (2*z)^E = z^E := by
    rw [← Real.mul_rpow (by norm_num) a.le]; congr 1; ring
  rw [Real.mul_rpow a.le (by linarith), Real.rpow_sub a, ← mul_div_assoc, c]
  field_simp

/-- **The finite test, on the whole line.**  `∑ p i * z^(E i)` is the four-point function on the line `z = zbar`,
`p i ≥ 0`, `E i ≥ 0`, and `t = 2 s` is twice the size of sigma.
Suppose that the derivatives of odd order up to `L` of the crossing equation vanish at the middle point `z = 1/2`.  Then
the terms with `E i ≥ 2 L + t` are weak, and without them the crossing equation holds
at every point `1/2 ≤ z < 1` up to an error of the size `z^(2 L)`. -/
theorem finite_test {p E : ι → ℝ} {t : ℝ} (hp : ∀ i, 0 ≤ p i) (hE : ∀ i, 0 ≤ E i) (hL : Odd L)
    (conv : ∀ k ≤ L, Summable fun i => p i * (1/2)^(E i) * |bin (E i) k|)
    (eqs : ∀ M ≤ L, Odd M → Q (fun i => p i * (1/2)^(E i)) E t M = 0) :
    ∑' i, (if 2*L + t ≤ E i then p i * (1/2)^(E i) else 0)
        ≤ 2*L * B (max 1 t) L / 4^L * ∑' i, p i * (1/2)^(E i) ∧
    ∀ z : ℝ, 1/2 ≤ z → z < 1 →
      |∑' i, (if E i < 2*L + t then p i * ((1-z)^t * z^(E i) - z^t * (1-z)^(E i)) else 0)|
        ≤ 2 * (2*L+1) * B (max 1 t) (L+1) * z^(2*L) * ((2*z*(1-z))^t * (2*(1-z))^(-(max 1 t)))
          * ∑' i, p i * (1/2)^(E i) := by
  have hq : ∀ i, 0 ≤ p i * (1/2:ℝ)^(E i) := fun i => mul_nonneg (hp i) (Real.rpow_nonneg (by norm_num) _)
  have h := passes_of_derivatives hq hE conv eqs
  have hτ : (1:ℝ) ≤ max 1 t := le_max_left _ _
  constructor
  · have a := h.heavy_terms hτ hL
    have e : ∀ i, (2*L:ℝ) ≤ E i - t ↔ 2*L + t ≤ E i := fun i => le_sub_iff_add_le
    simp only [e, add_zero, one_mul] at a
    exact a
  · intro z hz h1
    have h0 : 0 < z := by linarith
    have a := h.error_inside hτ le_rfl hL (w := 2*z-1) (by linarith) (by linarith)
    have e : ∀ i, E i - t < 2*L ↔ E i < 2*L + t := fun i => sub_lt_iff_lt_add
    simp only [e, add_zero, show 1 + (2*z-1) = 2*z by ring, show 1 - (2*z-1) = 2*(1-z) by ring, mul_one,
      show 2*z/2 = z by ring] at a
    have c : ∑' i, (if E i < 2*L + t then p i * ((1-z)^t * z^(E i) - z^t * (1-z)^(E i)) else 0)
        = (2*z*(1-z))^t * ∑' i, (if E i < 2*L + t then
            p i * (1/2)^(E i) * ((2*z)^(E i - t) - (2*(1-z))^(E i - t)) else 0) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun i => ?_
      split_ifs
      · have u := to_z h0 h1 (E i) t
        have v := to_z (z := 1-z) (by linarith) (by linarith) (E i) t
        rw [show 1 - (1-z) = z by ring, show 2*(1-z)*z = 2*z*(1-z) by ring] at v
        rw [← u, ← v]; ring
      · rw [mul_zero]
    have f : 0 ≤ (2*z*(1-z))^t := Real.rpow_nonneg (mul_nonneg (by linarith) (by linarith)) _
    rw [c, abs_mul, abs_of_nonneg f]
    refine (mul_le_mul_of_nonneg_left a f).trans (le_of_eq ?_)
    ring

/-- For `s ≥ 1/2`, that is `t = 2 s ≥ 1`, the bound holds uniformly up to `z = 1`. -/
theorem finite_test_uniform {p E : ι → ℝ} {t : ℝ} (ht : 1 ≤ t) (hp : ∀ i, 0 ≤ p i) (hE : ∀ i, 0 ≤ E i) (hL : Odd L)
    (conv : ∀ k ≤ L, Summable fun i => p i * (1/2)^(E i) * |bin (E i) k|)
    (eqs : ∀ M ≤ L, Odd M → Q (fun i => p i * (1/2)^(E i)) E t M = 0) {z : ℝ} (hz : 1/2 ≤ z) (h1 : z < 1) :
    |∑' i, (if E i < 2*L + t then p i * ((1-z)^t * z^(E i) - z^t * (1-z)^(E i)) else 0)|
      ≤ 2 * (2*L+1) * B t (L+1) * z^(2*L+t) * ∑' i, p i * (1/2)^(E i) := by
  have a := (finite_test hp hE hL conv eqs).2 z hz h1
  rw [max_eq_right ht] at a
  refine a.trans (le_of_eq ?_)
  have b : (2*z*(1-z))^t * (2*(1-z))^(-t) = z^t := by
    have p1 : 0 < 2*(1-z) := by linarith
    rw [show 2*z*(1-z) = z * (2*(1-z)) by ring, Real.mul_rpow (by linarith) p1.le, mul_assoc, ← Real.rpow_add p1,
      add_neg_cancel, Real.rpow_zero, mul_one]
  have c : z^(2*(L:ℝ)+t) = z^(2*L) * z^t := by
    rw [Real.rpow_add (by linarith)]; congr 1
    rw [← Real.rpow_natCast]; push_cast; rfl
  rw [b, c]; ring

/-- **The middle point is enough.**  If the derivatives of all odd orders vanish at `z = 1/2`,
then the sum converges for all `0 < z < 1` and the crossing equation holds there. -/
theorem crossing_from_the_middle {p E : ι → ℝ} {t : ℝ} (hp : ∀ i, 0 ≤ p i) (hE : ∀ i, 0 ≤ E i)
    (conv : ∀ k, Summable fun i => p i * (1/2)^(E i) * |bin (E i) k|)
    (eqs : ∀ M, Odd M → Q (fun i => p i * (1/2)^(E i)) E t M = 0) {z : ℝ} (h0 : 0 < z) (h1 : z < 1) :
    Summable (fun i => p i * z^(E i)) ∧
    (1-z)^t * ∑' i, p i * z^(E i) = z^t * ∑' i, p i * (1-z)^(E i) := by
  have hq : ∀ i, 0 ≤ p i * (1/2:ℝ)^(E i) := fun i => mul_nonneg (hp i) (Real.rpow_nonneg (by norm_num) _)
  have h : ∀ L, Passes (max 1 t) 0 L (fun i => p i * (1/2:ℝ)^(E i)) (fun i => E i - t) := fun L =>
    passes_of_derivatives hq hE (fun k _ => conv k) (fun M _ => eqs M)
  have hτ : (1:ℝ) ≤ max 1 t := le_max_left _ _
  -- first for `z ≥ 1/2`
  have key : ∀ y : ℝ, 1/2 ≤ y → y < 1 → Summable (fun i => p i * y^(E i)) ∧
      (1-y)^t * ∑' i, p i * y^(E i) = y^t * ∑' i, p i * (1-y)^(E i) := by
    intro y hy hy1
    have y0 : 0 < y := by linarith
    obtain ⟨a, -, c⟩ := all_orders hτ h (w := 2*y-1) (by linarith) (by linarith)
    simp only [show 1 + (2*y-1) = 2*y by ring, show 1 - (2*y-1) = 2*(1-y) by ring] at a c
    have f : 0 < (2*y*(1-y))^t := Real.rpow_pos_of_pos (mul_pos (by linarith) (by linarith)) _
    have u : ∀ i, (1-y)^t * (p i * y^(E i)) = (2*y*(1-y))^t * (p i * (1/2)^(E i) * (2*y)^(E i - t)) := by
      intro i
      have := to_z y0 hy1 (E i) t
      calc (1-y)^t * (p i * y^(E i)) = p i * ((1-y)^t * y^(E i)) := by ring
        _ = _ := by rw [← this]; ring
    have v : ∀ i, y^t * (p i * (1-y)^(E i)) = (2*y*(1-y))^t * (p i * (1/2)^(E i) * (2*(1-y))^(E i - t)) := by
      intro i
      have := to_z (z := 1-y) (by linarith) (by linarith) (E i) t
      rw [show 1 - (1-y) = y by ring, show 2*(1-y)*y = 2*y*(1-y) by ring] at this
      calc y^t * (p i * (1-y)^(E i)) = p i * (y^t * (1-y)^(E i)) := by ring
        _ = _ := by rw [← this]; ring
    have g : 0 < (1-y)^t := Real.rpow_pos_of_pos (by linarith) _
    refine ⟨?_, ?_⟩
    · have s := a.mul_left ((2*y*(1-y))^t)
      refine (summable_mul_left_iff g.ne').1 (s.congr fun i => ?_)
      rw [u]
    · rw [← tsum_mul_left, ← tsum_mul_left, tsum_congr u, tsum_congr v, tsum_mul_left, tsum_mul_left, c]
  rcases le_or_gt (1/2) z with c | c
  · exact key z c h1
  · obtain ⟨a, b⟩ := key (1-z) (by linarith) (by linarith)
    rw [show 1 - (1-z) = z by ring] at b
    refine ⟨Summable.of_nonneg_of_le (fun i => mul_nonneg (hp i) (Real.rpow_nonneg h0.le _)) (fun i => ?_) a, b.symm⟩
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0.le (by linarith) (hE i)) (hp i)

/-- The total weight is held by the first equation alone, if every field is heavier than `t`.
`i0` is the field 1; the equation may be wrong by `e`. -/
theorem weight_from_first_equation {q E : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (hsq : Summable q)
    (hsE : Summable fun i => q i * E i) {t D e : ℝ} (hD : t < D) (i0 : ι) (h0 : E i0 = 0) (h1 : q i0 = 1)
    (hE : ∀ i, i ≠ i0 → D ≤ E i) (heq : ∑' i, q i * E i ≤ t * ∑' i, q i + e) :
    ∑' i, q i ≤ (D + e) / (D - t) := by
  classical
  have hpos : 0 < D - t := by linarith
  have sm : Summable fun i => q i * (E i - D) := (hsE.sub (hsq.mul_left D)).congr fun i => by ring
  have a : ∑' i, q i * (E i - D) + D * ∑' i, q i = ∑' i, q i * E i := by
    rw [← tsum_mul_left, ← sm.tsum_add (hsq.mul_left D)]
    congr 1; ext i; ring
  have b : -D ≤ ∑' i, q i * (E i - D) := by
    have c : ∀ i, (if i = i0 then -D else 0) ≤ q i * (E i - D) := by
      intro i
      split_ifs with h
      · rw [h, h0, h1]; linarith
      · exact mul_nonneg (hq i) (by linarith [hE i h])
    have d := (hasSum_ite_eq i0 (-D)).summable.tsum_le_tsum c sm
    rwa [tsum_ite_eq] at d
  rw [le_div_iff₀ hpos]
  linarith

end part5

/-! ## Two variables -/

section part6

/-! ### Two variables: binomial coefficients in pairs -/

/-- the binomial coefficients of a sum (Vandermonde) -/
lemma bin_add (x y : ℝ) (k : ℕ) : bin (x+y) k = ∑ c ∈ antidiagonal k, bin x c.1 * bin y c.2 := by
  simp only [bin_eq_choose]
  exact Ring.add_choose_eq k (Commute.all x y)

/-- the products of order `k`, all with positive sign -/
noncomputable def bb (x y : ℝ) (k : ℕ) : ℝ := ∑ c ∈ antidiagonal k, |bin x c.1| * |bin y c.2|

lemma bb_nonneg (x y : ℝ) (k : ℕ) : 0 ≤ bb x y k :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)

lemma bb_comm (x y : ℝ) (k : ℕ) : bb x y k = bb y x k := by
  unfold bb
  rw [← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

lemma bin_step {e : ℝ} {m : ℕ} (h : 2*(m:ℝ) ≤ e + 1) : bin (e+1) m ≤ 2 * bin e m := by
  cases m with
  | zero => simp
  | succ m =>
    have p : bin (e+1) (m+1) = bin e m + bin e (m+1) := by
      simp only [bin_eq_choose]; exact Ring.choose_succ_succ e m
    push_cast at h
    have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have a : 0 ≤ bin e m := bin_nonneg (by linarith)
    have b : bin e m ≤ bin e (m+1) := by
      rw [bin_succ]
      have : 1 ≤ (e-m)/((m:ℝ)+1) := by rw [le_div_iff₀ (by positivity)]; linarith
      nlinarith
    linarith

lemma bin_steps {e : ℝ} {m : ℕ} (h : 2*(m:ℝ) ≤ e + 1) (c : ℕ) : bin (e+c) m ≤ 2^c * bin e m := by
  induction c with
  | zero => simp
  | succ c ih =>
    have c0 : (0:ℝ) ≤ c := Nat.cast_nonneg c
    have a := bin_step (e := e+c) (m := m) (by linarith)
    rw [show e + ((c+1 : ℕ):ℝ) = e + c + 1 by push_cast; ring, pow_succ]
    linarith

lemma bin_order_mono {e : ℝ} {m k : ℕ} (hm : m ≤ k) (h : 2*(k:ℝ) ≤ e+1) : bin e m ≤ bin e k := by
  induction k, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    push_cast at h
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have a := ih (by linarith)
    have b : 0 ≤ bin e k := bin_nonneg (by linarith)
    refine a.trans ?_
    rw [bin_succ]
    have : 1 ≤ (e-k)/((k:ℝ)+1) := by rw [le_div_iff₀ (by positivity)]; linarith
    nlinarith

variable {σ : ℝ}

/-- **Heavy terms in the square.**  Taking absolute values costs only a factor that grows like a power of `k`. -/
lemma bb_heavy (hσ : 1 ≤ σ) {c : ℕ} (hc : σ ≤ c) {x y : ℝ} (hx : -σ ≤ x) (hy : -σ ≤ y) {k : ℕ}
    (h : 2*(k:ℝ) ≤ x + y) : bb x y k ≤ (2*k+3) * 2^c * B σ k * bin (x+y) k := by
  wlog hxy : y ≤ x generalizing x y
  · rw [bb_comm, add_comm x y]
    exact this hy hx (by linarith) (le_of_not_ge hxy)
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hxk : (k:ℝ) ≤ x := by linarith
  have E0 : 0 ≤ bin (x+y) k := bin_nonneg (by linarith)
  have B1 := one_le_B hσ k
  have c1 : (1:ℝ) ≤ 2^c := one_le_pow₀ (by norm_num)
  set T := 2^c * B σ k * bin (x+y) k with hT
  have T0 : 0 ≤ T := by positivity
  have T1 : bin (x+y) k ≤ T := by
    have : 1 ≤ 2^c * B σ k := by nlinarith
    rw [hT]; nlinarith
  have each : ∀ d ∈ antidiagonal k, |bin x d.1| * |bin y d.2| ≤ bin x d.1 * bin y d.2 + 2*T := by
    intro d hd
    have hd' := mem_antidiagonal.1 hd
    have d1 : (d.1:ℝ) ≤ k := by exact_mod_cast (by omega : d.1 ≤ k)
    have a : 0 ≤ bin x d.1 := bin_nonneg (by linarith)
    rw [abs_of_nonneg a]
    rcases le_or_gt (d.2:ℝ) y with g | g
    · rw [abs_of_nonneg (bin_nonneg (by linarith))]; linarith
    · have t : bin x d.1 ≤ 2^c * bin (x+y) k := by
        calc bin x d.1 ≤ bin (x+y+c) d.1 := bin_mono (by linarith) (by linarith)
          _ ≤ 2^c * bin (x+y) d.1 := bin_steps (by linarith) c
          _ ≤ _ := mul_le_mul_of_nonneg_left (bin_order_mono (by omega) (by linarith)) (by positivity)
      have u : |bin y d.2| ≤ B σ k := (abs_bin_le hσ hy g).trans (B_mono hσ (by omega))
      have v : bin x d.1 * |bin y d.2| ≤ T := by
        calc _ ≤ (2^c * bin (x+y) k) * B σ k := mul_le_mul t u (abs_nonneg _) (by positivity)
          _ = T := by rw [hT]; ring
      have w := mul_le_mul_of_nonneg_left (neg_abs_le (bin y d.2)) a
      linarith
  calc bb x y k ≤ ∑ d ∈ antidiagonal k, (bin x d.1 * bin y d.2 + 2*T) := Finset.sum_le_sum each
    _ = bin (x+y) k + (k+1) * (2*T) := by
        rw [Finset.sum_add_distrib, ← bin_add, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
        push_cast; ring
    _ ≤ T + (k+1) * (2*T) := by linarith
    _ = _ := by rw [hT]; ring

/-- all binomial coefficients of one exponent with positive sign, added up -/
lemma sum_abs (hσ : 1 ≤ σ) {y : ℝ} (hy : -σ ≤ y) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    Summable (fun m => |bin y m| * ρ^m) ∧
    ∑' m, |bin y m| * ρ^m ≤ 2 * (1+ρ)^(y+1+σ) * (1-ρ)^(-σ) := by
  have hw : |ρ| < 1 := by rwa [abs_of_nonneg h0]
  set N := ⌈y⌉₊ with hN
  have a := (hasSum_choose N ρ hw).add (hasSum_B σ hw)
  have le : ∀ m, |bin y m| * ρ^m ≤ (N.choose m : ℝ) * ρ^m + B σ m * ρ^m := by
    intro m
    have r0 : 0 ≤ ρ^m := by positivity
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ r0
    rcases lt_or_ge y m with g | g
    · have := abs_bin_le hσ hy g
      have : (0:ℝ) ≤ (N.choose m : ℝ) := Nat.cast_nonneg _
      linarith
    · rw [abs_of_nonneg (bin_nonneg (by linarith)), ← bin_nat]
      have := bin_mono (x := y) (k := m) (by linarith) (Nat.le_ceil y)
      have := one_le_B hσ m
      linarith
  have nn : ∀ m, 0 ≤ |bin y m| * ρ^m := fun m => mul_nonneg (abs_nonneg _) (by positivity)
  have s := Summable.of_nonneg_of_le nn le a.summable
  refine ⟨s, (s.tsum_le_tsum le a.summable).trans ?_⟩
  rw [a.tsum_eq]
  have u1 : 1 ≤ (1+ρ)^N := one_le_pow₀ (by linarith)
  have v1 : 1 ≤ (1-ρ)^(-σ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) (by linarith)
  have w : (1+ρ)^N ≤ (1+ρ)^(y+1+σ) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    rcases lt_or_ge y 0 with g | g
    · rw [hN, Nat.ceil_eq_zero.2 g.le]; push_cast; linarith
    · have := Nat.ceil_lt_add_one g; linarith
  calc (1+ρ)^N + (1-ρ)^(-σ) ≤ 2 * (1+ρ)^N * (1-ρ)^(-σ) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w (by norm_num)) (by linarith)

/-- the same for the products -/
lemma sum_bb (hσ : 1 ≤ σ) {x y : ℝ} (hx : -σ ≤ x) (hy : -σ ≤ y) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    Summable (fun k => bb x y k * ρ^k) ∧
    ∑' k, bb x y k * ρ^k ≤ 4 * (1+ρ)^(2+2*σ) * (1-ρ)^(-(2*σ)) * (1+ρ)^(x+y) := by
  obtain ⟨a1, a2⟩ := sum_abs hσ hx h0 h1
  obtain ⟨b1, b2⟩ := sum_abs hσ hy h0 h1
  have e : ∀ k, ∑ c ∈ antidiagonal k, (|bin x c.1| * ρ^c.1) * (|bin y c.2| * ρ^c.2) = bb x y k * ρ^k := by
    intro k
    rw [bb, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [← mem_antidiagonal.1 hc, pow_add]; ring
  have s := (summable_norm_sum_mul_antidiagonal_of_summable_norm a1.norm b1.norm).of_norm
  have t := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm a1.norm b1.norm
  simp only [e] at s t
  refine ⟨s, ?_⟩
  rw [← t]
  have p : 0 < 1 + ρ := by linarith
  have p' : 0 < 1 - ρ := by linarith
  calc _ ≤ (2 * (1+ρ)^(x+1+σ) * (1-ρ)^(-σ)) * (2 * (1+ρ)^(y+1+σ) * (1-ρ)^(-σ)) :=
        mul_le_mul a2 b2 (tsum_nonneg fun m => mul_nonneg (abs_nonneg _) (by positivity)) (by positivity)
    _ = 4 * ((1+ρ)^(x+1+σ) * (1+ρ)^(y+1+σ)) * ((1-ρ)^(-σ) * (1-ρ)^(-σ)) := by ring
    _ = 4 * ((1+ρ)^(2+2*σ) * (1+ρ)^(x+y)) * (1-ρ)^(-(2*σ)) := by
        rw [← Real.rpow_add p, ← Real.rpow_add p, ← Real.rpow_add p']; congr 3 <;> ring_nf
    _ = _ := by ring

/-- the part of order `k` of `(1+w)^x * (1+v)^y` -/
noncomputable def be (x y w v : ℝ) (k : ℕ) : ℝ := ∑ c ∈ antidiagonal k, (bin x c.1 * w^c.1) * (bin y c.2 * v^c.2)

lemma hasSum_be (x y : ℝ) {w v : ℝ} (hw : |w| < 1) (hv : |v| < 1) :
    HasSum (be x y w v) ((1+w)^x * (1+v)^y) := by
  have a := hasSum_bin x hw
  have b := hasSum_bin y hv
  have s := (summable_norm_sum_mul_antidiagonal_of_summable_norm a.summable.norm b.summable.norm).of_norm
  have t := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm a.summable.norm b.summable.norm
  rw [a.tsum_eq, b.tsum_eq] at t
  rw [t]; exact s.hasSum

lemma be_neg (x y w v : ℝ) (k : ℕ) : be x y (-w) (-v) k = (-1)^k * be x y w v k := by
  rw [be, be, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [neg_pow w, neg_pow v, ← mem_antidiagonal.1 hc, pow_add]; ring

lemma abs_be_le (x y : ℝ) {w v r : ℝ} (hw : |w| ≤ r) (hv : |v| ≤ r) (k : ℕ) : |be x y w v k| ≤ r^k * bb x y k := by
  have r0 : 0 ≤ r := (abs_nonneg _).trans hw
  rw [be, bb, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c hc => ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, ← mem_antidiagonal.1 hc, pow_add]
  have h1 := pow_le_pow_left₀ (abs_nonneg w) hw c.1
  have h2 := pow_le_pow_left₀ (abs_nonneg v) hv c.2
  calc |bin x c.1| * |w|^c.1 * (|bin y c.2| * |v|^c.2) = (|bin x c.1| * |bin y c.2|) * (|w|^c.1 * |v|^c.2) := by ring
    _ ≤ (|bin x c.1| * |bin y c.2|) * (r^c.1 * r^c.2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring

/-- one term of the crossing equation, without its orders up to `L` -/
lemma remainder (hσ : 1 ≤ σ) {x y : ℝ} (hx : -σ ≤ x) (hy : -σ ≤ y) {w v r ρ : ℝ} (hw : |w| ≤ r) (hv : |v| ≤ r)
    (hρ : r < ρ) (h1 : ρ < 1) (L : ℕ) :
    |(1+w)^x * (1+v)^y - (1-w)^x * (1-v)^y - ∑ k ∈ range (L+1), (1-(-1)^k) * be x y w v k|
      ≤ 2 * (r/ρ)^(L+1) * (4 * (1+ρ)^(2+2*σ) * (1-ρ)^(-(2*σ)) * (1+ρ)^(x+y)) := by
  have r0 : 0 ≤ r := (abs_nonneg _).trans hw
  have ρ0 : 0 < ρ := lt_of_le_of_lt r0 hρ
  have a := hasSum_be x y (w := w) (v := v) (by linarith) (by linarith)
  have b := hasSum_be x y (w := -w) (v := -v) (by rw [abs_neg]; linarith) (by rw [abs_neg]; linarith)
  simp only [← sub_eq_add_neg] at b
  have c : HasSum (fun k => (1-(-1)^k) * be x y w v k) ((1+w)^x * (1+v)^y - (1-w)^x * (1-v)^y) := by
    refine (a.sub b).congr_fun ?_ |> fun h => h
    intro k; rw [be_neg]; ring
  have d := (hasSum_nat_add_iff' (L+1)).2 c
  obtain ⟨s, t⟩ := sum_bb hσ hx hy ρ0.le h1
  have s' := (summable_nat_add_iff (L+1)).2 s
  have t' : ∑' n, bb x y (n+(L+1)) * ρ^(n+(L+1)) ≤ ∑' k, bb x y k * ρ^k := by
    rw [← s.sum_add_tsum_nat_add (L+1)]
    have : 0 ≤ ∑ i ∈ range (L+1), bb x y i * ρ^i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (bb_nonneg _ _ _) (by positivity)
    linarith
  have q0 : 0 ≤ r/ρ := div_nonneg r0 ρ0.le
  have q1 : r/ρ ≤ 1 := by rw [div_le_one ρ0]; exact hρ.le
  have bound : ∀ n, ‖(1-(-1)^(n+(L+1))) * be x y w v (n+(L+1))‖
      ≤ 2 * (r/ρ)^(L+1) * (bb x y (n+(L+1)) * ρ^(n+(L+1))) := by
    intro n
    set k := n+(L+1) with hk
    have e1 : |1-(-1:ℝ)^k| ≤ 2 := by
      rcases Nat.even_or_odd k with g | g
      · rw [g.neg_one_pow]; norm_num
      · rw [g.neg_one_pow]; norm_num
    have e2 : r^k ≤ (r/ρ)^(L+1) * ρ^k := by
      calc r^k = (r/ρ)^k * ρ^k := by rw [← mul_pow, div_mul_cancel₀ _ ρ0.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one q0 q1 (by omega)) (by positivity)
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ 2 * (r^k * bb x y k) := mul_le_mul e1 (abs_be_le x y hw hv k) (abs_nonneg _) (by norm_num)
      _ ≤ 2 * (((r/ρ)^(L+1) * ρ^k) * bb x y k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e2 (bb_nonneg _ _ _)) (by norm_num)
      _ = _ := by ring
  have f := tsum_of_norm_bounded (s'.mul_left (2 * (r/ρ)^(L+1))).hasSum bound
  rw [d.tsum_eq, tsum_mul_left, Real.norm_eq_abs] at f
  exact f.trans (mul_le_mul_of_nonneg_left (t'.trans t) (by positivity))

end part6

/-! ## The test in the whole square -/

section part7

variable {ι : Type*} {σ τ : ℝ} {L : ℕ} {q x y : ι → ℝ}

/-- **The test in the square.**  The sum `∑ q i * (1+w)^(x i) * (1+v)^(y i)` has positive terms and exponents `x i, y i ≥ -σ`.
It passes the test of order `L` if its Taylor coefficients `w^m * v^n` with odd `m + n ≤ L` vanish. -/
structure Passes2 (σ : ℝ) (L : ℕ) (q x y : ι → ℝ) : Prop where
  pos : ∀ i, 0 ≤ q i
  lowx : ∀ i, -σ ≤ x i
  lowy : ∀ i, -σ ≤ y i
  conv : ∀ m n, m + n ≤ L → Summable fun i => q i * (|bin (x i) m| * |bin (y i) n|)
  eqs : ∀ m n, m + n ≤ L → Odd (m+n) → ∑' i, q i * (bin (x i) m * bin (y i) n) = 0

namespace Passes2

variable (h : Passes2 σ L q x y)
include h

lemma sum_prod {m n : ℕ} (hmn : m + n ≤ L) : Summable fun i => q i * (bin (x i) m * bin (y i) n) := by
  refine Summable.of_abs ((h.conv m n hmn).congr fun i => ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (h.pos i)]

lemma sum_bb' {k : ℕ} (hk : k ≤ L) : Summable fun i => q i * bb (x i) (y i) k := by
  simp only [bb, Finset.mul_sum]
  exact summable_sum fun c hc => h.conv c.1 c.2 (by rw [mem_antidiagonal.1 hc]; exact hk)

/-- on the diagonal the test of the square is the test of `Passes` -/
lemma diag (hE : ∀ i, -τ ≤ x i + y i) : Passes τ 0 L q (fun i => x i + y i) := by
  refine ⟨h.pos, hE, fun k hk => ?_, fun k hk hodd => ?_⟩
  · refine Summable.of_nonneg_of_le (fun i => mul_nonneg (h.pos i) (abs_nonneg _)) (fun i => ?_) (h.sum_bb' hk)
    refine mul_le_mul_of_nonneg_left ?_ (h.pos i)
    rw [bin_add, bb]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [abs_mul]
  · have e : ∑' i, q i * bin (x i + y i) k = 0 := by
      simp only [bin_add, Finset.mul_sum]
      rw [Summable.tsum_finsetSum fun c hc => h.sum_prod (by rw [mem_antidiagonal.1 hc]; exact hk)]
      refine Finset.sum_eq_zero fun c hc => ?_
      have g := mem_antidiagonal.1 hc
      exact h.eqs c.1 c.2 (by rw [g]; exact hk) (by rw [g]; exact hodd)
    rw [e]; simp

/-- the parts of odd order `k ≤ L`: what the light terms add is minus what the heavy terms add, and that is little -/
lemma low_orders (hσ : 1 ≤ σ) (hτ : 1 ≤ τ) (hE : ∀ i, -τ ≤ x i + y i) (hL : Odd L) {c : ℕ} (hc : σ ≤ c)
    {w v r : ℝ} (hw : |w| ≤ r) (hv : |v| ≤ r) {k : ℕ} (hk : k ≤ L) (hodd : Odd k) :
    |∑' i, (if x i + y i < 2*L then q i * be (x i) (y i) w v k else 0)|
      ≤ (2*L+3) * 2^c * B σ L * B τ L * (∑' i, q i) * (2*L/4^L) * (((2*L).choose k : ℝ) * r^k) := by
  have r0 : 0 ≤ r := (abs_nonneg _).trans hw
  have hkL : (k:ℝ) ≤ L := by exact_mod_cast hk
  have D := h.diag hE
  have S0 := D.S_nonneg
  have sb := h.sum_bb' hk
  have s0 : Summable fun i => q i * be (x i) (y i) w v k := by
    refine Summable.of_norm_bounded (sb.mul_left (r^k)) fun i => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.pos i)]
    have := mul_le_mul_of_nonneg_left (abs_be_le (x i) (y i) hw hv k) (h.pos i)
    linarith
  have z : ∑' i, q i * be (x i) (y i) w v k = 0 := by
    have e : ∀ i, q i * be (x i) (y i) w v k
        = ∑ d ∈ antidiagonal k, w^d.1 * v^d.2 * (q i * (bin (x i) d.1 * bin (y i) d.2)) := by
      intro i; rw [be, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by ring
    simp only [e]
    rw [Summable.tsum_finsetSum fun d hd => (h.sum_prod (by rw [mem_antidiagonal.1 hd]; exact hk)).mul_left _]
    refine Finset.sum_eq_zero fun d hd => ?_
    have g := mem_antidiagonal.1 hd
    rw [tsum_mul_left, h.eqs d.1 d.2 (by rw [g]; exact hk) (by rw [g]; exact hodd), mul_zero]
  have sH : Summable fun i => if (2*L:ℝ) ≤ x i + y i then q i * be (x i) (y i) w v k else 0 := by
    refine Summable.of_norm_bounded s0.norm fun i => ?_
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have e : ∑' i, (if x i + y i < 2*L then q i * be (x i) (y i) w v k else 0)
      = - ∑' i, (if (2*L:ℝ) ≤ x i + y i then q i * be (x i) (y i) w v k else 0) := by
    have : ∑' i, (if x i + y i < 2*L then q i * be (x i) (y i) w v k else 0)
        = ∑' i, q i * be (x i) (y i) w v k - ∑' i, (if (2*L:ℝ) ≤ x i + y i then q i * be (x i) (y i) w v k else 0) := by
      rw [← s0.tsum_sub sH]
      refine tsum_congr fun i => ?_
      by_cases g : x i + y i < 2*L
      · rw [if_pos g, if_neg (not_le.2 g), sub_zero]
      · rw [if_neg g, if_pos (not_lt.1 g), sub_self]
    rw [this, z, zero_sub]
  -- the heavy terms
  set A : ℝ := (2*L+3) * 2^c * B σ L with hA
  have B1 := one_le_B hσ L
  have A0 : 0 ≤ A := by positivity
  have sP := D.sum_part hk (fun i => (2*L:ℝ) ≤ x i + y i)
  have t : ‖∑' i, (if (2*L:ℝ) ≤ x i + y i then q i * be (x i) (y i) w v k else 0)‖
      ≤ ∑' i, r^k * A * (if (2*L:ℝ) ≤ x i + y i then q i * bin (x i + y i) k else 0) := by
    refine tsum_of_norm_bounded (sP.mul_left (r^k * A)).hasSum fun i => ?_
    by_cases g : (2*L:ℝ) ≤ x i + y i
    · rw [if_pos g, if_pos g, Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.pos i)]
      have a1 := abs_be_le (x i) (y i) hw hv k
      have a2 := bb_heavy hσ hc (h.lowx i) (h.lowy i) (k := k) (by linarith)
      have b0 : 0 ≤ bin (x i + y i) k := bin_nonneg (by linarith)
      have a3 : (2*(k:ℝ)+3) * 2^c * B σ k ≤ A := by
        have := B_mono hσ hk
        have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
        have := one_le_B hσ k
        rw [hA]; gcongr
      calc q i * |be (x i) (y i) w v k| ≤ q i * (r^k * (A * bin (x i + y i) k)) := by
            refine mul_le_mul_of_nonneg_left (a1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))) (h.pos i)
            exact a2.trans (mul_le_mul_of_nonneg_right a3 b0)
        _ = _ := by ring
    · rw [if_neg g, if_neg g, norm_zero, mul_zero]
  rw [tsum_mul_left] at t
  have C0 : (0:ℝ) < ((2*L).choose L : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have inv : 1/((2*L).choose L : ℝ) ≤ 2*L/4^L := by
    rw [div_le_div_iff₀ C0 (by positivity), one_mul]; exact four_pow_le hL.pos
  have Bτ := one_le_B hτ L
  have hv' : ∑' i, (if (2*L:ℝ) ≤ x i + y i then q i * bin (x i + y i) k else 0)
      ≤ B τ L * (∑' i, q i) * ((2*L).choose k : ℝ) * (2*L/4^L) := by
    have a := D.heavy_order hτ hL hk
    rw [add_zero, one_mul, ← le_div_iff₀ C0] at a
    refine a.trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left inv (by positivity)
  rw [e, abs_neg, ← Real.norm_eq_abs]
  refine t.trans ((mul_le_mul_of_nonneg_left hv' (by positivity)).trans (le_of_eq ?_))
  rw [hA]; ring

/-- **The error inside the square.**  All points with `|w|, |v| ≤ r < 1`; the number `ρ` between `r` and `1` is free. -/
theorem error_inside_square (hσ : 1 ≤ σ) (hτ : 1 ≤ τ) (hE : ∀ i, -τ ≤ x i + y i) (hL : Odd L) {c : ℕ} (hc : σ ≤ c)
    {w v r ρ : ℝ} (hw : |w| ≤ r) (hv : |v| ≤ r) (hρ : r < ρ) (h1 : ρ < 1) :
    |∑' i, (if x i + y i < 2*L then
        q i * ((1+w)^(x i) * (1+v)^(y i) - (1-w)^(x i) * (1-v)^(y i)) else 0)|
      ≤ (4*L*(2*L+3) * 2^c * B σ L * B τ L * ((1+r)/2)^(2*L)
          + 16 * (1+ρ)^(3+2*σ) * (1-ρ)^(-(2*σ+τ)) * (r/ρ)^(L+1)) * ∑' i, q i := by
  have r0 : 0 ≤ r := (abs_nonneg _).trans hw
  have ρ0 : 0 < ρ := lt_of_le_of_lt r0 hρ
  have D := h.diag hE
  set S := ∑' i, q i with hS
  have S0 : 0 ≤ S := D.S_nonneg
  have L0 : (0:ℝ) ≤ L := Nat.cast_nonneg L
  obtain ⟨l1, l2⟩ := D.light_terms hτ le_rfl hL ρ0.le h1
  -- the orders above `L`
  let R : ι → ℝ := fun i => (1+w)^(x i) * (1+v)^(y i) - (1-w)^(x i) * (1-v)^(y i)
      - ∑ k ∈ range (L+1), (1-(-1)^k) * be (x i) (y i) w v k
  set C : ℝ := 8 * (r/ρ)^(L+1) * (1+ρ)^(2+2*σ) * (1-ρ)^(-(2*σ)) with hC
  have p : 0 < 1 + ρ := by linarith
  have p' : 0 < 1 - ρ := by linarith
  have C0 : 0 ≤ C := by have : 0 ≤ r/ρ := div_nonneg r0 ρ0.le
                        positivity
  have bR : ∀ i, ‖(if x i + y i < 2*L then q i * R i else 0)‖
      ≤ C * (if x i + y i < 2*L then q i * (1+ρ)^(x i + y i) else 0) := by
    intro i
    by_cases g : x i + y i < 2*L
    · rw [if_pos g, if_pos g, Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.pos i)]
      have a := remainder hσ (h.lowx i) (h.lowy i) hw hv hρ h1 L
      calc q i * |R i| ≤ q i * (2 * (r/ρ)^(L+1) * (4 * (1+ρ)^(2+2*σ) * (1-ρ)^(-(2*σ)) * (1+ρ)^(x i + y i))) :=
            mul_le_mul_of_nonneg_left a (h.pos i)
        _ = _ := by rw [hC]; ring
    · rw [if_neg g, if_neg g, norm_zero, mul_zero]
  have sR : Summable fun i => if x i + y i < 2*L then q i * R i else 0 :=
    Summable.of_norm_bounded (l1.mul_left C) bR
  have eR : |∑' i, (if x i + y i < 2*L then q i * R i else 0)|
      ≤ 16 * (1+ρ)^(3+2*σ) * (1-ρ)^(-(2*σ+τ)) * (r/ρ)^(L+1) * S := by
    have a := tsum_of_norm_bounded (l1.mul_left C).hasSum bR
    rw [Real.norm_eq_abs, tsum_mul_left] at a
    refine a.trans ((mul_le_mul_of_nonneg_left l2 C0).trans (le_of_eq ?_))
    have e1 : (1+ρ)^(3+2*σ) = (1+ρ)^(2+2*σ) * (1+ρ) := by
      rw [show 3+2*σ = (2+2*σ)+1 by ring, Real.rpow_add p, Real.rpow_one]
    have e2 : (1-ρ)^(-(2*σ+τ)) = (1-ρ)^(-(2*σ)) * (1-ρ)^(-τ) := by
      rw [show -(2*σ+τ) = -(2*σ) + -τ by ring, Real.rpow_add p']
    rw [e1, e2, hC]; ring
  -- the orders up to `L`
  have sk : ∀ k ∈ range (L+1), Summable fun i =>
      (1-(-1)^k) * (if x i + y i < 2*L then q i * be (x i) (y i) w v k else 0) := by
    intro k hk
    refine Summable.mul_left _ ?_
    refine Summable.of_norm_bounded ((h.sum_bb' (by have := mem_range.1 hk; omega : k ≤ L)).mul_left (r^k)) fun i => ?_
    have q0 := h.pos i
    have b0 := bb_nonneg (x i) (y i) k
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg q0]
      have := mul_le_mul_of_nonneg_left (abs_be_le (x i) (y i) hw hv k) q0
      linarith
    · rw [norm_zero]; positivity
  have split : ∀ i, (if x i + y i < 2*L then
        q i * ((1+w)^(x i) * (1+v)^(y i) - (1-w)^(x i) * (1-v)^(y i)) else 0)
      = ∑ k ∈ range (L+1), (1-(-1)^k) * (if x i + y i < 2*L then q i * be (x i) (y i) w v k else 0)
        + (if x i + y i < 2*L then q i * R i else 0) := by
    intro i
    by_cases g : x i + y i < 2*L
    · simp only [if_pos g, R]
      have : ∑ k ∈ range (L+1), (1-(-1:ℝ)^k) * (q i * be (x i) (y i) w v k)
          = q i * ∑ k ∈ range (L+1), (1-(-1)^k) * be (x i) (y i) w v k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [this]; ring
    · simp only [if_neg g, mul_zero, Finset.sum_const_zero, add_zero]
  simp only [split]
  rw [(summable_sum sk).tsum_add sR, Summable.tsum_finsetSum sk]
  set K : ℝ := (2*L+3) * 2^c * B σ L * B τ L * S * (2*L/4^L) with hK
  have Bσ := one_le_B hσ L
  have Bτ := one_le_B hτ L
  have K0 : 0 ≤ K := by positivity
  have low : |∑ k ∈ range (L+1), ∑' i, (1-(-1:ℝ)^k) * (if x i + y i < 2*L then q i * be (x i) (y i) w v k else 0)|
      ≤ 4*L*(2*L+3) * 2^c * B σ L * B τ L * ((1+r)/2)^(2*L) * S := by
    have each : ∀ k ∈ range (L+1),
        |∑' i, (1-(-1:ℝ)^k) * (if x i + y i < 2*L then q i * be (x i) (y i) w v k else 0)|
          ≤ 2 * K * (((2*L).choose k : ℝ) * r^k) := by
      intro k hk
      have hk' : k ≤ L := by have := mem_range.1 hk; omega
      rw [tsum_mul_left, abs_mul]
      rcases Nat.even_or_odd k with g | g
      · rw [g.neg_one_pow, sub_self, abs_zero, zero_mul]; positivity
      · rw [g.neg_one_pow, show |(1:ℝ) - -1| = 2 by norm_num]
        have a := h.low_orders hσ hτ hE hL hc hw hv hk' g
        have := mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 2)
        rw [hK]; linarith
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum each).trans ?_)
    rw [← Finset.mul_sum]
    have b := sum_le_hasSum (range (L+1)) (fun k _ => by positivity) (hasSum_choose (2*L) r (by
      rw [abs_of_nonneg r0]; linarith))
    refine (mul_le_mul_of_nonneg_left b (by positivity)).trans (le_of_eq ?_)
    have z2 : 2*(L:ℝ)/4^L * (1+r)^(2*L) = 2*L * ((1+r)/2)^(2*L) := by
      rw [div_pow, pow_mul 2 2 L]; norm_num; ring
    calc 2 * K * (1+r)^(2*L) = 2 * ((2*L+3) * 2^c * B σ L * B τ L * S) * (2*(L:ℝ)/4^L * (1+r)^(2*L)) := by rw [hK]; ring
      _ = _ := by rw [z2]; ring
  refine (abs_add_le _ _).trans ((add_le_add low eR).trans (le_of_eq ?_))
  ring

end Passes2

end part7

/-! ## All orders in the square, and the link to the derivatives -/

section part8

variable {ι : Type*} {σ τ : ℝ} {L : ℕ} {q x y : ι → ℝ}

/-- **The middle point is enough, in the whole square.**  If the equations of all odd orders hold at the middle point,
the sum converges for all `|w|, |v| < 1`, and it does not change under `(w,v) → (-w,-v)`. -/
theorem all_orders_square (hσ : 1 ≤ σ) (hτ : 1 ≤ τ) (hE : ∀ i, -τ ≤ x i + y i) (h : ∀ L, Passes2 σ L q x y)
    {w v : ℝ} (hw : |w| < 1) (hv : |v| < 1) :
    Summable (fun i => q i * ((1+w)^(x i) * (1+v)^(y i))) ∧
    ∑' i, q i * ((1+w)^(x i) * (1+v)^(y i)) = ∑' i, q i * ((1-w)^(x i) * (1-v)^(y i)) := by
  have pos := (h 0).pos
  have D : ∀ L, Passes τ 0 L q (fun i => x i + y i) := fun L => (h L).diag hE
  set r := max |w| |v| with hr
  have r0 : 0 ≤ r := (abs_nonneg w).trans (le_max_left _ _)
  have r1 : r < 1 := max_lt hw hv
  have hwr : |w| ≤ r := le_max_left _ _
  have hvr : |v| ≤ r := le_max_right _ _
  set ρ := (1+r)/2 with hρ'
  have hρ : r < ρ := by rw [hρ']; linarith
  have h1 : ρ < 1 := by rw [hρ']; linarith
  have ρ0 : 0 < ρ := lt_of_le_of_lt r0 hρ
  obtain ⟨s1, -, -⟩ := all_orders hτ D r0 r1
  obtain ⟨s2, -, -⟩ := all_orders hτ D ρ0.le h1
  -- the sum converges
  have conv : ∀ w' v' : ℝ, |w'| ≤ r → |v'| ≤ r → Summable fun i => q i * ((1+w')^(x i) * (1+v')^(y i)) := by
    intro w' v' hw' hv'
    refine Summable.of_norm_bounded (s1.mul_left (4 * (1+r)^(2+2*σ) * (1-r)^(-(2*σ)))) fun i => ?_
    obtain ⟨a1, a2⟩ := sum_bb hσ ((h 0).lowx i) ((h 0).lowy i) r0 r1
    have a3 := hasSum_be (x i) (y i) (w := w') (v := v') (by linarith) (by linarith)
    have a4 := tsum_of_norm_bounded a1.hasSum (fun k => by
      rw [Real.norm_eq_abs, mul_comm (bb _ _ _)]; exact abs_be_le (x i) (y i) hw' hv' k)
    rw [a3.tsum_eq] at a4
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pos i)]
    calc _ ≤ q i * (4 * (1+r)^(2+2*σ) * (1-r)^(-(2*σ)) * (1+r)^(x i + y i)) :=
          mul_le_mul_of_nonneg_left (a4.trans a2) (pos i)
      _ = _ := by ring
  have c1 := conv w v hwr hvr
  have c2 := conv (-w) (-v) (by rwa [abs_neg]) (by rwa [abs_neg])
  simp only [← sub_eq_add_neg] at c2
  refine ⟨c1, ?_⟩
  -- the difference is smaller than every power of `r/ρ`
  set Z := ∑' i, q i * ((1+w)^(x i) * (1+v)^(y i)) - ∑' i, q i * ((1-w)^(x i) * (1-v)^(y i)) with hZ
  set C := 2 * (4 * (1+ρ)^(2+2*σ) * (1-ρ)^(-(2*σ)) * ∑' i, q i * (1+ρ)^(x i + y i)) with hC
  have small : ∀ L : ℕ, |Z| ≤ C * (r/ρ)^(L+1) := by
    intro L
    have pass := h L
    have sk : ∀ k ∈ range (L+1), Summable fun i => (1-(-1:ℝ)^k) * (q i * be (x i) (y i) w v k) := by
      intro k hk
      refine Summable.mul_left _ ?_
      refine Summable.of_norm_bounded ((pass.sum_bb' (by have := mem_range.1 hk; omega : k ≤ L)).mul_left (r^k)) fun i => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pos i)]
      have := mul_le_mul_of_nonneg_left (abs_be_le (x i) (y i) hwr hvr k) (pos i)
      linarith
    have zero : ∀ k ∈ range (L+1), ∑' i, (1-(-1:ℝ)^k) * (q i * be (x i) (y i) w v k) = 0 := by
      intro k hk
      have hkL : k ≤ L := by have := mem_range.1 hk; omega
      rw [tsum_mul_left]
      rcases Nat.even_or_odd k with g | g
      · rw [g.neg_one_pow, sub_self, zero_mul]
      · have e : ∀ i, q i * be (x i) (y i) w v k
            = ∑ d ∈ antidiagonal k, w^d.1 * v^d.2 * (q i * (bin (x i) d.1 * bin (y i) d.2)) := by
          intro i; rw [be, Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ => by ring
        simp only [e]
        rw [Summable.tsum_finsetSum fun d hd =>
          (pass.sum_prod (by rw [mem_antidiagonal.1 hd]; exact hkL)).mul_left _]
        rw [Finset.sum_eq_zero, mul_zero]
        intro d hd
        have g' := mem_antidiagonal.1 hd
        rw [tsum_mul_left, pass.eqs d.1 d.2 (by rw [g']; exact hkL) (by rw [g']; exact g), mul_zero]
    let R : ι → ℝ := fun i => (1+w)^(x i) * (1+v)^(y i) - (1-w)^(x i) * (1-v)^(y i)
      - ∑ k ∈ range (L+1), (1-(-1)^k) * be (x i) (y i) w v k
    have bR : ∀ i, ‖q i * R i‖ ≤ 2 * (r/ρ)^(L+1) * (4 * (1+ρ)^(2+2*σ) * (1-ρ)^(-(2*σ))) * (q i * (1+ρ)^(x i + y i)) := by
      intro i
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pos i)]
      have a := remainder hσ (pass.lowx i) (pass.lowy i) hwr hvr hρ h1 L
      calc q i * |R i| ≤ _ := mul_le_mul_of_nonneg_left a (pos i)
        _ = _ := by ring
    have sR : Summable fun i => q i * R i := Summable.of_norm_bounded (s2.mul_left _) bR
    have eZ : Z = ∑' i, q i * R i := by
      rw [hZ, ← c1.tsum_sub c2]
      have : ∀ i, q i * ((1+w)^(x i) * (1+v)^(y i)) - q i * ((1-w)^(x i) * (1-v)^(y i))
          = ∑ k ∈ range (L+1), (1-(-1:ℝ)^k) * (q i * be (x i) (y i) w v k) + q i * R i := by
        intro i
        have e : ∑ k ∈ range (L+1), (1-(-1:ℝ)^k) * (q i * be (x i) (y i) w v k)
            = q i * ∑ k ∈ range (L+1), (1-(-1)^k) * be (x i) (y i) w v k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        rw [e]; simp only [R]; ring
      simp only [this]
      rw [(summable_sum sk).tsum_add sR, Summable.tsum_finsetSum sk, Finset.sum_eq_zero zero, zero_add]
    have a := tsum_of_norm_bounded (s2.mul_left _).hasSum bR
    rw [Real.norm_eq_abs, ← eZ, tsum_mul_left] at a
    refine a.trans (le_of_eq ?_)
    rw [hC]; ring
  have q0 : 0 ≤ r/ρ := div_nonneg r0 ρ0.le
  have q1 : r/ρ < 1 := by rw [div_lt_one ρ0]; exact hρ
  have t : Filter.Tendsto (fun L : ℕ => C * (r/ρ)^(L+1)) Filter.atTop (nhds 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).comp (Filter.tendsto_add_atTop_nat 1)).const_mul C
    simpa using this
  have z := ge_of_tendsto' t small
  have : Z = 0 := abs_eq_zero.1 (le_antisymm z (abs_nonneg _))
  rw [hZ] at this
  linarith

/-! ### The equations in the usual form: derivatives in both variables -/

/-- The Taylor coefficient of `w^M * v^N` at `w = v = 0` of `((1-w)*(1-v))^s * ∑ q i * (1+w)^(a i) * (1+v)^(b i)`.
For odd `M + N` it is `1/(M! N!)` times half the derivative `∂_w^M ∂_v^N` of the crossing equation at the middle point. -/
noncomputable def Q2 (q a b : ι → ℝ) (s : ℝ) (M N : ℕ) : ℝ :=
  ∑ c ∈ antidiagonal M, ∑ d ∈ antidiagonal N,
    ((-1)^c.1 * bin s c.1) * ((-1)^d.1 * bin s d.1) * ∑' i, q i * (bin (a i) c.2 * bin (b i) d.2)

/-- **The usual test in the square is this test.** -/
theorem passes2_of_derivatives {a b : ι → ℝ} {s : ℝ} (hq : ∀ i, 0 ≤ q i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (conv : ∀ m n, m + n ≤ L → Summable fun i => q i * (|bin (a i) m| * |bin (b i) n|))
    (eqs : ∀ M N, M + N ≤ L → Odd (M+N) → Q2 q a b s M N = 0) :
    Passes2 (max 1 s) L q (fun i => a i - s) (fun i => b i - s) := by
  obtain ⟨U, U0, hU⟩ := shift s
  have sb : ∀ m n, m + n ≤ L → Summable fun i => q i * (bin (a i) m * bin (b i) n) := by
    intro m n hmn
    refine Summable.of_abs ((conv m n hmn).congr fun i => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (hq i)]
  let W : ℕ × ℕ → ℕ × ℕ → ℝ := fun c d => ((-1)^c.1 * bin s c.1) * ((-1)^d.1 * bin s d.1)
  have form : ∀ m n i, q i * (bin (a i - s) m * bin (b i - s) n)
      = ∑ c ∈ antidiagonal m, ∑ d ∈ antidiagonal n, (U c.1 * U d.1) *
          ∑ c' ∈ antidiagonal c.2, ∑ d' ∈ antidiagonal d.2, W c' d' * (q i * (bin (a i) c'.2 * bin (b i) d'.2)) := by
    intro m n i
    rw [hU, hU, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have e : (∑ c' ∈ antidiagonal c.2, (-1)^c'.1 * bin s c'.1 * bin (a i) c'.2)
        * (∑ d' ∈ antidiagonal d.2, (-1)^d'.1 * bin s d'.1 * bin (b i) d'.2)
        = ∑ c' ∈ antidiagonal c.2, ∑ d' ∈ antidiagonal d.2, W c' d' * (bin (a i) c'.2 * bin (b i) d'.2) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun d' _ => ?_
      simp only [W]; ring
    calc _ = (U c.1 * U d.1) * (q i * ((∑ c' ∈ antidiagonal c.2, (-1)^c'.1 * bin s c'.1 * bin (a i) c'.2)
        * (∑ d' ∈ antidiagonal d.2, (-1)^d'.1 * bin s d'.1 * bin (b i) d'.2))) := by ring
      _ = _ := by
        rw [e, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun c' _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d' _ => by ring
  have s1 : ∀ m n, m + n ≤ L → ∀ c ∈ antidiagonal m, ∀ d ∈ antidiagonal n, ∀ c' ∈ antidiagonal c.2,
      ∀ d' ∈ antidiagonal d.2, Summable fun i => W c' d' * (q i * (bin (a i) c'.2 * bin (b i) d'.2)) := by
    intro m n hmn c hc d hd c' hc' d' hd'
    have h1 := mem_antidiagonal.1 hc
    have h2 := mem_antidiagonal.1 hd
    have h3 := mem_antidiagonal.1 hc'
    have h4 := mem_antidiagonal.1 hd'
    exact (sb c'.2 d'.2 (by omega)).mul_left _
  have s2 : ∀ m n, m + n ≤ L → ∀ c ∈ antidiagonal m, ∀ d ∈ antidiagonal n, Summable fun i => (U c.1 * U d.1) *
      ∑ c' ∈ antidiagonal c.2, ∑ d' ∈ antidiagonal d.2, W c' d' * (q i * (bin (a i) c'.2 * bin (b i) d'.2)) :=
    fun m n hmn c hc d hd => (summable_sum fun c' hc' => summable_sum (s1 m n hmn c hc d hd c' hc')).mul_left _
  have s3 : ∀ m n, m + n ≤ L → Summable fun i => q i * (bin (a i - s) m * bin (b i - s) n) := by
    intro m n hmn
    simp only [form m n]
    exact summable_sum fun c hc => summable_sum (s2 m n hmn c hc)
  refine ⟨hq, fun i => ?_, fun i => ?_, fun m n hmn => ?_, fun m n hmn hodd => ?_⟩
  · have := le_max_right 1 s; have := ha i; linarith
  · have := le_max_right 1 s; have := hb i; linarith
  · refine (s3 m n hmn).abs.congr fun i => ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hq i)]
  · simp only [form m n]
    rw [Summable.tsum_finsetSum fun c hc => summable_sum (s2 m n hmn c hc)]
    refine Finset.sum_eq_zero fun c hc => ?_
    rw [Summable.tsum_finsetSum (s2 m n hmn c hc)]
    refine Finset.sum_eq_zero fun d hd => ?_
    have h1 := mem_antidiagonal.1 hc
    have h2 := mem_antidiagonal.1 hd
    rw [tsum_mul_left]
    rcases Nat.even_or_odd c.1 with e1 | e1
    · rcases Nat.even_or_odd d.1 with e2 | e2
      · have o : Odd (c.2 + d.2) := by
          have : c.1 + d.1 + (c.2 + d.2) = m + n := by omega
          rw [← this] at hodd
          rcases Nat.even_or_odd (c.2 + d.2) with e | e
          · exact absurd ((e1.add e2).add e) (Nat.not_even_iff_odd.2 hodd)
          · exact e
        have g := eqs c.2 d.2 (by omega) o
        simp only [Q2] at g
        rw [Summable.tsum_finsetSum fun c' hc' => summable_sum (s1 m n hmn c hc d hd c' hc')]
        have g' : ∑ c' ∈ antidiagonal c.2, ∑' i, ∑ d' ∈ antidiagonal d.2, W c' d' * (q i * (bin (a i) c'.2 * bin (b i) d'.2)) = 0 := by
          rw [← g]
          refine Finset.sum_congr rfl fun c' hc' => ?_
          rw [Summable.tsum_finsetSum (s1 m n hmn c hc d hd c' hc')]
          exact Finset.sum_congr rfl fun d' _ => by rw [tsum_mul_left]
        rw [g', mul_zero]
      · rw [U0 _ e2, mul_zero, zero_mul]
    · rw [U0 _ e1, zero_mul, zero_mul]

end part8

/-! ## The results in the square in the usual variables -/

section part9

variable {ι : Type*} {L : ℕ}

/-- both variables at once -/
lemma to_zz {y z : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hz0 : 0 < z) (hz1 : z < 1) (a b s : ℝ) :
    ((2*y*(1-y))^s * (2*z*(1-z))^s) * ((1/2)^a * (1/2)^b * ((2*y)^(a-s) * (2*z)^(b-s)))
      = ((1-y)*(1-z))^s * (y^a * z^b) := by
  have u := to_z hy0 hy1 a s
  have v := to_z hz0 hz1 b s
  rw [Real.mul_rpow (by linarith : 0 ≤ 1-y) (by linarith : 0 ≤ 1-z)]
  calc _ = ((2*y*(1-y))^s * ((1/2)^a * (2*y)^(a-s))) * ((2*z*(1-z))^s * ((1/2)^b * (2*z)^(b-s))) := by ring
    _ = _ := by rw [u, v]; ring

/-- **The finite test, in the whole square.**  `∑ p i * y^(a i) * z^(b i)` is the four-point function at the point `(y,z)`
(`z` and `zbar` in the usual names), with `p i ≥ 0`, `a i, b i ≥ 0`, and `s ≥ 0` is the size of sigma.  Suppose that the derivatives
of odd order up to `L` of the crossing equation vanish at the middle point.  Then the terms with `a i + b i < 2 L + 2 s`
obey the crossing equation at every point of the square with `|2y-1|, |2z-1| ≤ r` up to an error that is exponentially small in `L`.
The number `ρ` between `r` and `1` is free. -/
theorem finite_test_square {p a b : ι → ℝ} {s : ℝ} (hs : 0 ≤ s) (hp : ∀ i, 0 ≤ p i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hL : Odd L)
    (conv : ∀ m n, m + n ≤ L → Summable fun i => p i * ((1/2)^(a i) * (1/2)^(b i)) * (|bin (a i) m| * |bin (b i) n|))
    (eqs : ∀ M N, M + N ≤ L → Odd (M+N) → Q2 (fun i => p i * ((1/2)^(a i) * (1/2)^(b i))) a b s M N = 0)
    {c : ℕ} (hc : max 1 s ≤ c) {y z r ρ : ℝ} (hy : |2*y-1| ≤ r) (hz : |2*z-1| ≤ r) (hρ : r < ρ) (h1 : ρ < 1) :
    |∑' i, (if a i + b i < 2*L + 2*s then
        p i * (((1-y)*(1-z))^s * (y^(a i) * z^(b i)) - (y*z)^s * ((1-y)^(a i) * (1-z)^(b i))) else 0)|
      ≤ (4*L*(2*L+3) * 2^c * B (max 1 s) L * B (max 1 (2*s)) L * ((1+r)/2)^(2*L)
          + 16 * (1+ρ)^(3+2*(max 1 s)) * (1-ρ)^(-(2*(max 1 s) + max 1 (2*s))) * (r/ρ)^(L+1))
        * ∑' i, p i * ((1/2)^(a i) * (1/2)^(b i)) := by
  have hq : ∀ i, 0 ≤ p i * ((1/2:ℝ)^(a i) * (1/2)^(b i)) := fun i => by have := hp i; positivity
  have h := passes2_of_derivatives hq ha hb conv eqs
  have hE : ∀ i, -(max 1 (2*s)) ≤ (a i - s) + (b i - s) := fun i => by
    have := le_max_right 1 (2*s); have := ha i; have := hb i; linarith
  have e := h.error_inside_square (le_max_left _ _) (le_max_left _ _) hE hL hc hy hz hρ h1
  have y1 := abs_le.1 hy
  have z1 := abs_le.1 hz
  have hy0 : 0 < y := by linarith [y1.1]
  have hy1 : y < 1 := by linarith [y1.2]
  have hz0 : 0 < z := by linarith [z1.1]
  have hz1 : z < 1 := by linarith [z1.2]
  have cut : ∀ i, (a i - s) + (b i - s) < 2*L ↔ a i + b i < 2*L + 2*s := fun i => by
    constructor <;> intro g <;> linarith
  simp only [cut, show 1 + (2*y-1) = 2*y by ring, show 1 - (2*y-1) = 2*(1-y) by ring,
    show 1 + (2*z-1) = 2*z by ring, show 1 - (2*z-1) = 2*(1-z) by ring] at e
  set F := (2*y*(1-y))^s * (2*z*(1-z))^s with hF
  have F0 : 0 ≤ F := by
    have : 0 ≤ 2*y*(1-y) := mul_nonneg (by linarith) (by linarith)
    have : 0 ≤ 2*z*(1-z) := mul_nonneg (by linarith) (by linarith)
    positivity
  have F1 : F ≤ 1 := by
    have u1 : (2*y*(1-y))^s ≤ 1 :=
      Real.rpow_le_one (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg (2*y-1)]) hs
    have v1 : (2*z*(1-z))^s ≤ 1 :=
      Real.rpow_le_one (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg (2*z-1)]) hs
    have v0 : 0 ≤ (2*z*(1-z))^s := Real.rpow_nonneg (mul_nonneg (by linarith) (by linarith)) _
    calc F ≤ 1 * 1 := mul_le_mul u1 v1 v0 (by norm_num)
      _ = 1 := by norm_num
  have g : ∑' i, (if a i + b i < 2*L + 2*s then
        p i * (((1-y)*(1-z))^s * (y^(a i) * z^(b i)) - (y*z)^s * ((1-y)^(a i) * (1-z)^(b i))) else 0)
      = F * ∑' i, (if a i + b i < 2*L + 2*s then p i * ((1/2)^(a i) * (1/2)^(b i)) *
          ((2*y)^(a i - s) * (2*z)^(b i - s) - (2*(1-y))^(a i - s) * (2*(1-z))^(b i - s)) else 0) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun i => ?_
    split_ifs
    · have u := to_zz hy0 hy1 hz0 hz1 (a i) (b i) s
      have v := to_zz (y := 1-y) (z := 1-z) (by linarith) (by linarith) (by linarith) (by linarith) (a i) (b i) s
      rw [show 1 - (1-y) = y by ring, show 1 - (1-z) = z by ring, show 2*(1-y)*y = 2*y*(1-y) by ring,
        show 2*(1-z)*z = 2*z*(1-z) by ring] at v
      rw [← u, ← v, hF]; ring
    · rw [mul_zero]
  rw [g, abs_mul, abs_of_nonneg F0]
  calc _ ≤ 1 * _ := mul_le_mul F1 e (abs_nonneg _) (by norm_num)
    _ = _ := by rw [one_mul]

/-- **The middle point is enough, in the whole square.**  If all derivatives of odd order of the crossing equation vanish at the
middle point `y = z = 1/2`, then the sum converges for all `0 < y, z < 1` and the crossing equation holds there. -/
theorem crossing_in_the_square {p a b : ι → ℝ} {s : ℝ} (hp : ∀ i, 0 ≤ p i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (conv : ∀ m n, Summable fun i => p i * ((1/2)^(a i) * (1/2)^(b i)) * (|bin (a i) m| * |bin (b i) n|))
    (eqs : ∀ M N, Odd (M+N) → Q2 (fun i => p i * ((1/2)^(a i) * (1/2)^(b i))) a b s M N = 0)
    {y z : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hz0 : 0 < z) (hz1 : z < 1) :
    Summable (fun i => p i * (y^(a i) * z^(b i))) ∧
    ((1-y)*(1-z))^s * ∑' i, p i * (y^(a i) * z^(b i)) = (y*z)^s * ∑' i, p i * ((1-y)^(a i) * (1-z)^(b i)) := by
  have hq : ∀ i, 0 ≤ p i * ((1/2:ℝ)^(a i) * (1/2)^(b i)) := fun i => by have := hp i; positivity
  have h : ∀ L, Passes2 (max 1 s) L (fun i => p i * ((1/2:ℝ)^(a i) * (1/2)^(b i))) (fun i => a i - s) (fun i => b i - s) :=
    fun L => passes2_of_derivatives hq ha hb (fun m n _ => conv m n) (fun M N _ => eqs M N)
  have hE : ∀ i, -(max 1 (2*s)) ≤ (a i - s) + (b i - s) := fun i => by
    have := le_max_right 1 (2*s); have := ha i; have := hb i; linarith
  obtain ⟨c1, c2⟩ := all_orders_square (le_max_left _ _) (le_max_left _ _) hE h (w := 2*y-1) (v := 2*z-1)
    (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith)
  simp only [show 1 + (2*y-1) = 2*y by ring, show 1 - (2*y-1) = 2*(1-y) by ring,
    show 1 + (2*z-1) = 2*z by ring, show 1 - (2*z-1) = 2*(1-z) by ring] at c1 c2
  set F := (2*y*(1-y))^s * (2*z*(1-z))^s with hF
  have u : ∀ i, ((1-y)*(1-z))^s * (p i * (y^(a i) * z^(b i)))
      = F * (p i * ((1/2)^(a i) * (1/2)^(b i)) * ((2*y)^(a i - s) * (2*z)^(b i - s))) := by
    intro i
    have := to_zz hy0 hy1 hz0 hz1 (a i) (b i) s
    calc _ = p i * (((1-y)*(1-z))^s * (y^(a i) * z^(b i))) := by ring
      _ = _ := by rw [← this, hF]; ring
  have v : ∀ i, (y*z)^s * (p i * ((1-y)^(a i) * (1-z)^(b i)))
      = F * (p i * ((1/2)^(a i) * (1/2)^(b i)) * ((2*(1-y))^(a i - s) * (2*(1-z))^(b i - s))) := by
    intro i
    have v := to_zz (y := 1-y) (z := 1-z) (by linarith) (by linarith) (by linarith) (by linarith) (a i) (b i) s
    rw [show 1 - (1-y) = y by ring, show 1 - (1-z) = z by ring, show 2*(1-y)*y = 2*y*(1-y) by ring,
      show 2*(1-z)*z = 2*z*(1-z) by ring] at v
    calc _ = p i * ((y*z)^s * ((1-y)^(a i) * (1-z)^(b i))) := by ring
      _ = _ := by rw [← v, hF]; ring
  have g : 0 < ((1-y)*(1-z))^s := Real.rpow_pos_of_pos (mul_pos (by linarith) (by linarith)) _
  refine ⟨?_, ?_⟩
  · refine (summable_mul_left_iff g.ne').1 ((c1.mul_left F).congr fun i => ?_)
    rw [u]
  · rw [← tsum_mul_left, ← tsum_mul_left, tsum_congr u, tsum_congr v, tsum_mul_left, tsum_mul_left, c2]

end part9

/-! ## The square, with all numbers written out -/

section part10

variable {ι : Type*} {L : ℕ}

/-- with a good choice of `ρ` the second part of the error is a power of `L/(1-r)` times `((1+r)/2)^(2 L)` -/
lemma choose_rho {r e σ : ℝ} (hσ : 0 ≤ σ) (r0 : 0 ≤ r) (r1 : r < 1) (L : ℕ) :
    ∃ ρ, r < ρ ∧ ρ < 1 ∧
      16 * (1+ρ)^(3+2*σ) * (1-ρ)^(-e) * (r/ρ)^(L+1) ≤ 48 * 2^(3+2*σ) * ((L+2)/(1-r))^e * ((1+r)/2)^(2*L) := by
  have L0 : (0:ℝ) ≤ L := Nat.cast_nonneg L
  have d0 : 0 < (1-r)/((L:ℝ)+2) := div_pos (by linarith) (by linarith)
  have d1 : (1-r)/((L:ℝ)+2) < 1-r := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have d2 : (1-r)/((L:ℝ)+2) ≤ 1/((L:ℝ)+2) := div_le_div_of_nonneg_right (by linarith) (by linarith)
  refine ⟨1-(1-r)/((L:ℝ)+2), by linarith, by linarith, ?_⟩
  set ρ := 1-(1-r)/((L:ℝ)+2) with hρ
  have e2 : 1/((L:ℝ)+2) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have ρ0 : 0 < ρ := by linarith
  have ρ1 : ((L:ℝ)+1)/(L+2) ≤ ρ := by
    have : ((L:ℝ)+1)/(L+2) = 1 - 1/((L:ℝ)+2) := by field_simp; ring
    rw [this]; linarith
  -- the power of `1/ρ`
  have a1 : 1/ρ ≤ Real.exp (1/((L:ℝ)+1)) := by
    have h1 : 1/ρ ≤ ((L:ℝ)+2)/(L+1) := by
      rw [div_le_div_iff₀ ρ0 (by linarith)]
      have := mul_le_mul_of_nonneg_right ρ1 (by linarith : (0:ℝ) ≤ L+2)
      rw [div_mul_cancel₀ _ (by linarith : (L:ℝ)+2 ≠ 0)] at this
      linarith
    have h2 : ((L:ℝ)+2)/(L+1) = 1/((L:ℝ)+1) + 1 := by field_simp; ring
    rw [h2] at h1
    exact h1.trans (Real.add_one_le_exp _)
  have a2 : (1/ρ)^(L+1) ≤ 3 := by
    calc (1/ρ)^(L+1) ≤ (Real.exp (1/((L:ℝ)+1)))^(L+1) := pow_le_pow_left₀ (by positivity) a1 _
      _ = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast
          rw [mul_one_div_cancel (by linarith)]
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have z : r ≤ ((1+r)/2)^2 := by nlinarith [sq_nonneg (1-r)]
  have a3 : r^(L+1) ≤ ((1+r)/2)^(2*L) := by
    calc r^(L+1) = r^L * r := pow_succ _ _
      _ ≤ r^L * 1 := mul_le_mul_of_nonneg_left r1.le (by positivity)
      _ = r^L := mul_one _
      _ ≤ (((1+r)/2)^2)^L := pow_le_pow_left₀ r0 z L
      _ = _ := by rw [← pow_mul]
  have a4 : (r/ρ)^(L+1) ≤ 3 * ((1+r)/2)^(2*L) := by
    calc (r/ρ)^(L+1) = r^(L+1) * (1/ρ)^(L+1) := by rw [← mul_pow, mul_one_div]
      _ ≤ ((1+r)/2)^(2*L) * 3 := mul_le_mul a3 a2 (by positivity) (by positivity)
      _ = _ := by ring
  have b1 : (1+ρ)^(3+2*σ) ≤ 2^(3+2*σ) := Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  have b2 : (1-ρ)^(-e) = ((L+2)/(1-r))^e := by
    rw [hρ, sub_sub_cancel, Real.rpow_neg d0.le, ← Real.inv_rpow d0.le, inv_div]
  have c1 : 0 ≤ (((L:ℝ)+2)/(1-r))^e := Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
  have c2 : 0 ≤ (r/ρ)^(L+1) := pow_nonneg (div_nonneg r0 ρ0.le) _
  rw [b2]
  calc 16 * (1+ρ)^(3+2*σ) * ((L+2)/(1-r))^e * (r/ρ)^(L+1)
      ≤ 16 * 2^(3+2*σ) * ((L+2)/(1-r))^e * (r/ρ)^(L+1) := by gcongr
    _ ≤ 16 * 2^(3+2*σ) * ((L+2)/(1-r))^e * (3 * ((1+r)/2)^(2*L)) := by gcongr
    _ = _ := by ring

/-- **The finite test in the square, written out.**  For all points with `|2y-1|, |2z-1| ≤ r < 1` the error is at most a power of
`L/(1-r)` times `((1+r)/2)^(2 L)`, compared with the value in the middle.  No attempt was made to find good constants. -/
theorem finite_test_square_explicit {p a b : ι → ℝ} {s : ℝ} (hs : 0 ≤ s) (hp : ∀ i, 0 ≤ p i) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (hL : Odd L)
    (conv : ∀ m n, m + n ≤ L → Summable fun i => p i * ((1/2)^(a i) * (1/2)^(b i)) * (|bin (a i) m| * |bin (b i) n|))
    (eqs : ∀ M N, M + N ≤ L → Odd (M+N) → Q2 (fun i => p i * ((1/2)^(a i) * (1/2)^(b i))) a b s M N = 0)
    {c : ℕ} (hc : max 1 s ≤ c) {y z r : ℝ} (hy : |2*y-1| ≤ r) (hz : |2*z-1| ≤ r) (hr : r < 1) :
    |∑' i, (if a i + b i < 2*L + 2*s then
        p i * (((1-y)*(1-z))^s * (y^(a i) * z^(b i)) - (y*z)^s * ((1-y)^(a i) * (1-z)^(b i))) else 0)|
      ≤ (4*L*(2*L+3) * 2^c * B (max 1 s) L * B (max 1 (2*s)) L
          + 48 * 2^(3+2*(max 1 s)) * ((L+2)/(1-r))^(2*(max 1 s) + max 1 (2*s))) * ((1+r)/2)^(2*L)
        * ∑' i, p i * ((1/2)^(a i) * (1/2)^(b i)) := by
  have r0 : 0 ≤ r := (abs_nonneg _).trans hy
  have s1 : (1:ℝ) ≤ max 1 s := le_max_left _ _
  have t1 : (1:ℝ) ≤ max 1 (2*s) := le_max_left _ _
  obtain ⟨ρ, h1, h2, h3⟩ := choose_rho (r := r) (e := 2*(max 1 s) + max 1 (2*s)) (σ := max 1 s) (by linarith) r0 hr L
  have S0 : 0 ≤ ∑' i, p i * ((1/2:ℝ)^(a i) * (1/2)^(b i)) := tsum_nonneg fun i => by have := hp i; positivity
  refine (finite_test_square hs hp ha hb hL conv eqs hc hy hz h1 h2).trans (mul_le_mul_of_nonneg_right ?_ S0)
  rw [add_mul]
  exact add_le_add le_rfl h3

end part10

end MiddlePoint

#print axioms MiddlePoint.finite_test
#print axioms MiddlePoint.finite_test_uniform
#print axioms MiddlePoint.crossing_from_the_middle
#print axioms MiddlePoint.finite_test_square
#print axioms MiddlePoint.finite_test_square_explicit
#print axioms MiddlePoint.crossing_in_the_square
#print axioms MiddlePoint.weight_from_first_equation
