import Scaling

/-
  The plane in which the paths of a magnet run, with its fence. For Lean 4 with Mathlib (checked with version 4.33.0 of both). 28 December 2026.
  Covering.lean, Walls.lean, Windows.lean, CircleTheorem.lean and Scaling.lean have to be compiled before.

  THE SETTING. As in Scaling.lean: `Net` is a finite network of atoms and bonds, every bond e has a coupling K e ≥ 0 (divided by the temperature),
  `total N σ` is the sum of all spins of the state σ, and `mean N K F` is the mean value of F in thermal equilibrium without a field.
  `weights N K` are the numbers w ≥ 1 of the product formula ⟨exp (h S)⟩² = ∏ (1 + w sinh² h) (`Magnet.product`), one for every zero of the partition function.

  THE THEOREMS
    `Magnet.power_sums3`      The third derivative at zero of the product ∏ (1 + w x) is p₁³ - 3 p₁ p₂ + 2 p₃, with p_k the sum of the k-th powers of the numbers w.
    `Magnet.sinh_derivs6`     The fourth, fifth and sixth derivative of a polynomial in sinh² h.
    `Magnet.weights_moments6` The sum of the cubes of the weights is (30 A³ - 15 A B + 60 A² + C - 20 B + 64 A) / 120, with A = ⟨S²⟩, B = ⟨S⁴⟩, C = ⟨S⁶⟩.
    `Magnet.cauchy3`          For numbers that are not negative: p₂² ≤ p₁ p₃.
    `Magnet.pairs3`           If twice the square of every number is at most p₂, then 2 p₃² ≤ p₂³.
    `Magnet.plane_fence`      For every finite network with couplings K ≥ 0 and at least two atoms, at every temperature, with
                                 V = (4 A + 3 A² - B) / 6   and   T = (30 A³ - 15 A B + 60 A² + C - 20 B + 64 A) / 120:
                                 0 < A,   A² ≤ B,   B² ≤ A C,   V² ≤ A T,   2 T² ≤ V³,   A ≤ V.
    `Magnet.plane_fence_scaled` The same for the pair  a = V / A²,  c = T / A³:   a² ≤ c   and   2 c² ≤ a³.
                              For large magnets a tends to (3 - q) / 6 and c to (r - 15 q + 30) / 120, with q = B / A² and r = C / A³.
    `Magnet.plane_fence_plain` For these numbers themselves, a = (3 - q) / 6 and c = (r - 15 q + 30) / 120, on every finite network:
                                 1 / (3 A) ≤ a ≤ 1 / 3,   a² + 1 / (45 A²) ≤ c,   (6 a² + 9 a - 1) / 20 ≤ c.

  There is no `sorry`. The last lines print the axioms: only propext, Classical.choice and Quot.sound.
  WHAT A READER HAS TO CHECK: the definitions `Net`, `sp`, `Z` (Covering.lean), `num`, `mean` (Windows.lean), `total`, `weights` (Scaling.lean), and the statements of the theorems.
  NOT CHECKED HERE: the paths themselves (cold boxes, the complete graph, the measured path of the cube) and their directions at the ends.
  Made with Claude, an AI model by Anthropic.
-/
set_option linter.unusedSectionVars false

namespace Magnet
open Finset Polynomial

section analysis6

/-- the third derivative at zero of the product over the zeros -/
theorem power_sums3 (W : Multiset ℝ) :
    (W.map fun w => (1 + C w * X : ℝ[X])).prod.derivative.derivative.derivative.eval 0 = W.sum ^ 3 - 3 * W.sum * (W.map fun w => w ^ 2).sum + 2 * (W.map fun w => w ^ 3).sum := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons w W ih =>
    obtain ⟨a, b, c⟩ := power_sums W
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, derivative_mul, derivative_add, derivative_one, derivative_C, derivative_X, derivative_zero, eval_add, eval_mul, eval_one, eval_C, eval_X, eval_zero, a, b, c, ih]
    ring

/-- a polynomial in `sinh² h`: the fourth, the fifth and (at zero) the sixth derivative -/
theorem sinh_derivs6 (q : ℝ[X]) :
    (∀ h, HasDerivAt (fun h => q.derivative.derivative.derivative.eval (Real.sinh h ^ 2) * (2 * Real.sinh h * Real.cosh h) ^ 3 + 3 * q.derivative.derivative.eval (Real.sinh h ^ 2) * (2 * Real.sinh h * Real.cosh h) * (2 * (Real.cosh h ^ 2 + Real.sinh h ^ 2))
        + q.derivative.eval (Real.sinh h ^ 2) * (8 * Real.sinh h * Real.cosh h))
      (q.derivative.derivative.derivative.derivative.eval (Real.sinh h ^ 2) * (2 * Real.sinh h * Real.cosh h) ^ 4
        + 6 * q.derivative.derivative.derivative.eval (Real.sinh h ^ 2) * (2 * Real.sinh h * Real.cosh h) ^ 2 * (2 * (Real.cosh h ^ 2 + Real.sinh h ^ 2))
        + q.derivative.derivative.eval (Real.sinh h ^ 2) * (3 * (2 * (Real.cosh h ^ 2 + Real.sinh h ^ 2)) ^ 2 + 16 * (2 * Real.sinh h * Real.cosh h) ^ 2)
        + 4 * q.derivative.eval (Real.sinh h ^ 2) * (2 * (Real.cosh h ^ 2 + Real.sinh h ^ 2))) h) ∧
    (∀ h, HasDerivAt (fun h => q.derivative.derivative.derivative.derivative.eval (Real.sinh h ^ 2) * (2 * Real.sinh h * Real.cosh h) ^ 4
        + 6 * q.derivative.derivative.derivative.eval (Real.sinh h ^ 2) * (2 * Real.sinh h * Real.cosh h) ^ 2 * (2 * (Real.cosh h ^ 2 + Real.sinh h ^ 2))
        + q.derivative.derivative.eval (Real.sinh h ^ 2) * (3 * (2 * (Real.cosh h ^ 2 + Real.sinh h ^ 2)) ^ 2 + 16 * (2 * Real.sinh h * Real.cosh h) ^ 2)
        + 4 * q.derivative.eval (Real.sinh h ^ 2) * (2 * (Real.cosh h ^ 2 + Real.sinh h ^ 2)))
      (q.derivative.derivative.derivative.derivative.derivative.eval (Real.sinh h ^ 2) * (2 * Real.sinh h * Real.cosh h) ^ 5
        + 10 * q.derivative.derivative.derivative.derivative.eval (Real.sinh h ^ 2) * (2 * Real.sinh h * Real.cosh h) ^ 3 * (2 * (Real.cosh h ^ 2 + Real.sinh h ^ 2))
        + q.derivative.derivative.derivative.eval (Real.sinh h ^ 2) * (15 * (2 * Real.sinh h * Real.cosh h) * (2 * (Real.cosh h ^ 2 + Real.sinh h ^ 2)) ^ 2 + 40 * (2 * Real.sinh h * Real.cosh h) ^ 3)
        + 60 * q.derivative.derivative.eval (Real.sinh h ^ 2) * (2 * Real.sinh h * Real.cosh h) * (2 * (Real.cosh h ^ 2 + Real.sinh h ^ 2))
        + 16 * q.derivative.eval (Real.sinh h ^ 2) * (2 * Real.sinh h * Real.cosh h)) h) ∧
    HasDerivAt (fun h => q.derivative.derivative.derivative.derivative.derivative.eval (Real.sinh h ^ 2) * (2 * Real.sinh h * Real.cosh h) ^ 5
        + 10 * q.derivative.derivative.derivative.derivative.eval (Real.sinh h ^ 2) * (2 * Real.sinh h * Real.cosh h) ^ 3 * (2 * (Real.cosh h ^ 2 + Real.sinh h ^ 2))
        + q.derivative.derivative.derivative.eval (Real.sinh h ^ 2) * (15 * (2 * Real.sinh h * Real.cosh h) * (2 * (Real.cosh h ^ 2 + Real.sinh h ^ 2)) ^ 2 + 40 * (2 * Real.sinh h * Real.cosh h) ^ 3)
        + 60 * q.derivative.derivative.eval (Real.sinh h ^ 2) * (2 * Real.sinh h * Real.cosh h) * (2 * (Real.cosh h ^ 2 + Real.sinh h ^ 2))
        + 16 * q.derivative.eval (Real.sinh h ^ 2) * (2 * Real.sinh h * Real.cosh h))
      (120 * q.derivative.derivative.derivative.eval 0 + 240 * q.derivative.derivative.eval 0 + 32 * q.derivative.eval 0) 0 := by
  have ds : ∀ h : ℝ, HasDerivAt (fun h => Real.sinh h ^ 2) (2 * Real.sinh h * Real.cosh h) h := fun h => ((Real.hasDerivAt_sinh h).pow 2).congr_deriv (by push_cast; ring)
  have dq : ∀ (p : ℝ[X]) (h : ℝ), HasDerivAt (fun h => p.eval (Real.sinh h ^ 2)) (p.derivative.eval (Real.sinh h ^ 2) * (2 * Real.sinh h * Real.cosh h)) h :=
    fun p h => HasDerivAt.comp (h₂ := fun y => p.eval y) h (p.hasDerivAt (Real.sinh h ^ 2)) (ds h)
  have du : ∀ h : ℝ, HasDerivAt (fun h => 2 * Real.sinh h * Real.cosh h) (2 * (Real.cosh h ^ 2 + Real.sinh h ^ 2)) h := fun h =>
    (((Real.hasDerivAt_sinh h).const_mul 2).mul (Real.hasDerivAt_cosh h)).congr_deriv (by ring)
  have dz : ∀ h : ℝ, HasDerivAt (fun h => 2 * (Real.cosh h ^ 2 + Real.sinh h ^ 2)) (8 * Real.sinh h * Real.cosh h) h := fun h =>
    ((((Real.hasDerivAt_cosh h).pow 2).add ((Real.hasDerivAt_sinh h).pow 2)).const_mul 2).congr_deriv (by push_cast; ring)
  have d8 : ∀ h : ℝ, HasDerivAt (fun h => 8 * Real.sinh h * Real.cosh h) (8 * (Real.cosh h ^ 2 + Real.sinh h ^ 2)) h := fun h =>
    (((Real.hasDerivAt_sinh h).const_mul 8).mul (Real.hasDerivAt_cosh h)).congr_deriv (by ring)
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · exact ((((dq q.derivative.derivative.derivative h).mul ((du h).pow 3)).add ((((dq q.derivative.derivative h).const_mul 3).mul (du h)).mul (dz h))).add ((dq q.derivative h).mul (d8 h))).congr_deriv
      (by push_cast; simp only [Pi.pow_apply, Pi.mul_apply]; ring)
  · exact (((((dq q.derivative.derivative.derivative.derivative h).mul ((du h).pow 4)).add ((((dq q.derivative.derivative.derivative h).const_mul 6).mul ((du h).pow 2)).mul (dz h))).add
      ((dq q.derivative.derivative h).mul ((((dz h).pow 2).const_mul 3).add (((du h).pow 2).const_mul 16)))).add (((dq q.derivative h).const_mul 4).mul (dz h))).congr_deriv
      (by push_cast; simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply]; ring)
  · refine ((((((dq q.derivative.derivative.derivative.derivative.derivative 0).mul ((du 0).pow 5)).add ((((dq q.derivative.derivative.derivative.derivative 0).const_mul 10).mul ((du 0).pow 3)).mul (dz 0))).add
      ((dq q.derivative.derivative.derivative 0).mul ((((du 0).const_mul 15).mul ((dz 0).pow 2)).add (((du 0).pow 3).const_mul 40)))).add ((((dq q.derivative.derivative 0).const_mul 60).mul (du 0)).mul (dz 0))).add
      (((dq q.derivative 0).const_mul 16).mul (du 0))).congr_deriv ?_
    simp
    ring

/-- numbers that are not negative: the square of the second power sum is at most the first times the third -/
theorem cauchy3 (W : Multiset ℝ) (h0 : ∀ w ∈ W, 0 ≤ w) (h1 : 0 < W.sum) : (W.map fun w => w ^ 2).sum ^ 2 ≤ W.sum * (W.map fun w => w ^ 3).sum := by
  have key : ∀ t : ℝ, 0 ≤ (W.map fun w => w ^ 3).sum - 2 * t * (W.map fun w => w ^ 2).sum + t ^ 2 * W.sum := by
    intro t
    have e : ∀ W : Multiset ℝ, (W.map fun w => w * (w - t) ^ 2).sum = (W.map fun w => w ^ 3).sum - 2 * t * (W.map fun w => w ^ 2).sum + t ^ 2 * W.sum := by
      intro W
      induction W using Multiset.induction_on with
      | empty => simp
      | cons w W ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring
    rw [← e]
    refine Multiset.sum_nonneg fun x hx => ?_
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
    exact mul_nonneg (h0 w hw) (sq_nonneg _)
  have := key ((W.map fun w => w ^ 2).sum / W.sum)
  have e : (W.map fun w => w ^ 3).sum - 2 * ((W.map fun w => w ^ 2).sum / W.sum) * (W.map fun w => w ^ 2).sum + ((W.map fun w => w ^ 2).sum / W.sum) ^ 2 * W.sum
      = ((W.map fun w => w ^ 3).sum * W.sum - (W.map fun w => w ^ 2).sum ^ 2) / W.sum := by
    field_simp
    ring
  rw [e] at this
  have := (div_nonneg_iff.mp this).resolve_right (fun h => absurd h.2 (not_le.mpr h1))
  linarith [this.1]

/-- if twice the square of every number is at most the second power sum, then twice the square of the third power sum is at most the cube of the second -/
theorem pairs3 (W : Multiset ℝ) (h0 : ∀ w ∈ W, 0 ≤ w) (h2 : ∀ w ∈ W, 2 * w ^ 2 ≤ (W.map fun w => w ^ 2).sum) :
    2 * (W.map fun w => w ^ 3).sum ^ 2 ≤ (W.map fun w => w ^ 2).sum ^ 3 := by
  set P := (W.map fun w => w ^ 2).sum with hP
  have P0 : 0 ≤ P := Multiset.sum_nonneg fun x hx => by
    obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hx
    exact sq_nonneg w
  set m := √(P / 2) with hm
  have m0 : 0 ≤ m := Real.sqrt_nonneg _
  have msq : m ^ 2 = P / 2 := Real.sq_sqrt (by positivity)
  have wm : ∀ w ∈ W, w ≤ m := fun w hw => by
    have : w ^ 2 ≤ m ^ 2 := by rw [msq]; linarith [h2 w hw]
    exact le_of_not_gt fun hc => absurd this (not_le.mpr (by nlinarith [mul_pos (sub_pos.mpr hc) (add_pos_of_pos_of_nonneg (lt_of_le_of_lt m0 hc) m0)]))
  have T0 : 0 ≤ (W.map fun w => w ^ 3).sum := Multiset.sum_nonneg fun x hx => by
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
    exact pow_nonneg (h0 w hw) 3
  have le : (W.map fun w => w ^ 3).sum ≤ m * P := by
    have key : ∀ U : Multiset ℝ, (∀ w ∈ U, 0 ≤ w ∧ w ≤ m) → (U.map fun w => w ^ 3).sum ≤ m * (U.map fun w => w ^ 2).sum := by
      intro U
      induction U using Multiset.induction_on with
      | empty => intro _; simp
      | cons w U ih =>
        intro h
        have a := ih fun v hv => h v (Multiset.mem_cons_of_mem hv)
        obtain ⟨w0, w1⟩ := h w (Multiset.mem_cons_self w U)
        simp only [Multiset.map_cons, Multiset.sum_cons]
        have : w ^ 3 ≤ m * w ^ 2 := by nlinarith [sq_nonneg w, mul_nonneg (sub_nonneg.mpr w1) (sq_nonneg w)]
        linarith
    exact key W fun w hw => ⟨h0 w hw, wm w hw⟩
  calc 2 * (W.map fun w => w ^ 3).sum ^ 2 ≤ 2 * (m * P) ^ 2 := by nlinarith [mul_nonneg m0 P0]
    _ = P ^ 3 := by rw [mul_pow, msq]; ring

/-- numbers that are at least one: the sum of the squares is at least the sum -/
theorem sq_sum_ge (W : Multiset ℝ) (h1 : ∀ w ∈ W, 1 ≤ w) : W.sum ≤ (W.map fun w => w ^ 2).sum := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons w W ih =>
    have a := ih fun v hv => h1 v (Multiset.mem_cons_of_mem hv)
    have b := h1 w (Multiset.mem_cons_self w W)
    simp only [Multiset.map_cons, Multiset.sum_cons]
    nlinarith

end analysis6

section moments6
variable (N : Net) (K : N.E → ℝ)

/-- the sum of the cubes of the numbers, from the second, the fourth and the sixth moment of the magnetization -/
theorem weights_moments6 (hK : ∀ e, 0 ≤ K e) :
    ((weights N K).map fun w => w ^ 3).sum =
      (30 * (mom N K (fun _ => 1) 2 0 / mom N K (fun _ => 1) 0 0) ^ 3 - 15 * (mom N K (fun _ => 1) 2 0 / mom N K (fun _ => 1) 0 0) * (mom N K (fun _ => 1) 4 0 / mom N K (fun _ => 1) 0 0)
        + 60 * (mom N K (fun _ => 1) 2 0 / mom N K (fun _ => 1) 0 0) ^ 2 + mom N K (fun _ => 1) 6 0 / mom N K (fun _ => 1) 0 0 - 20 * (mom N K (fun _ => 1) 4 0 / mom N K (fun _ => 1) 0 0)
        + 64 * (mom N K (fun _ => 1) 2 0 / mom N K (fun _ => 1) 0 0)) / 120 := by
  obtain ⟨w1, w2⟩ := weights_moments N K hK
  set M := mom N K (fun _ => 1) with hM
  have hp : 0 < M 0 0 := mom_pos N K _ 0
  have hd : ∀ n h, HasDerivAt (M n) (M (n + 1) h) h := mom_deriv N K _
  have o1 : M 1 0 = 0 := mom_odd_zero N K _ 1 odd_one
  have o3 : M 3 0 = 0 := mom_odd_zero N K _ 3 (by decide)
  set q := ((weights N K).map fun w => (1 + C w * X : ℝ[X])).prod with hq
  obtain ⟨q0, q1, q2⟩ := power_sums (weights N K)
  have q3 := power_sums3 (weights N K)
  rw [← hq] at q0 q1 q2 q3
  obtain ⟨d1, d2, d3, -⟩ := sinh_derivs q
  obtain ⟨d4, d5, d6⟩ := sinh_derivs6 q
  have E0 : (fun h => M 0 h ^ 2) = fun h => M 0 0 ^ 2 * q.eval (Real.sinh h ^ 2) := by
    funext h
    rw [hq, eval_zeros]
    exact product N K hK h
  have f1 : ∀ h, HasDerivAt (fun h => M 0 h ^ 2) (2 * M 0 h * M 1 h) h := fun h => ((hd 0 h).pow 2).congr_deriv (by push_cast; ring)
  have f2 : ∀ h, HasDerivAt (fun h => 2 * M 0 h * M 1 h) (2 * M 1 h ^ 2 + 2 * M 0 h * M 2 h) h := fun h => (((hd 0 h).const_mul 2).mul (hd 1 h)).congr_deriv (by simp only [zero_add, Nat.reduceAdd]; ring)
  have f3 : ∀ h, HasDerivAt (fun h => 2 * M 1 h ^ 2 + 2 * M 0 h * M 2 h) (6 * M 1 h * M 2 h + 2 * M 0 h * M 3 h) h := fun h =>
    ((((hd 1 h).pow 2).const_mul 2).add (((hd 0 h).const_mul 2).mul (hd 2 h))).congr_deriv (by simp only [zero_add, Nat.reduceAdd]; push_cast; ring)
  have f4 : ∀ h, HasDerivAt (fun h => 6 * M 1 h * M 2 h + 2 * M 0 h * M 3 h) (6 * M 2 h ^ 2 + 8 * M 1 h * M 3 h + 2 * M 0 h * M 4 h) h := fun h =>
    ((((hd 1 h).const_mul 6).mul (hd 2 h)).add (((hd 0 h).const_mul 2).mul (hd 3 h))).congr_deriv (by simp only [zero_add, Nat.reduceAdd]; ring)
  have f5 : ∀ h, HasDerivAt (fun h => 6 * M 2 h ^ 2 + 8 * M 1 h * M 3 h + 2 * M 0 h * M 4 h) (20 * M 2 h * M 3 h + 10 * M 1 h * M 4 h + 2 * M 0 h * M 5 h) h := fun h =>
    (((((hd 2 h).pow 2).const_mul 6).add (((hd 1 h).const_mul 8).mul (hd 3 h))).add (((hd 0 h).const_mul 2).mul (hd 4 h))).congr_deriv (by simp only [zero_add, Nat.reduceAdd]; push_cast; ring)
  have f6 : ∀ h, HasDerivAt (fun h => 20 * M 2 h * M 3 h + 10 * M 1 h * M 4 h + 2 * M 0 h * M 5 h) (20 * M 3 h ^ 2 + 30 * M 2 h * M 4 h + 12 * M 1 h * M 5 h + 2 * M 0 h * M 6 h) h := fun h =>
    (((((hd 2 h).const_mul 20).mul (hd 3 h)).add (((hd 1 h).const_mul 10).mul (hd 4 h))).add (((hd 0 h).const_mul 2).mul (hd 5 h))).congr_deriv (by simp only [zero_add, Nat.reduceAdd]; ring)
  have step : ∀ {F G F' G' : ℝ → ℝ}, (F = fun h => M 0 0 ^ 2 * G h) → (∀ h, HasDerivAt F (F' h) h) → (∀ h, HasDerivAt G (G' h) h) → F' = fun h => M 0 0 ^ 2 * G' h := by
    intro F G F' G' e a b
    funext h
    have := a h
    rw [e] at this
    exact this.unique ((b h).const_mul _)
  have E1 := step E0 f1 d1
  have E2 := step E1 f2 d2
  have E3 := step E2 f3 d3
  have E4 := step E3 f4 d4
  have E5 := step E4 f5 d5
  have E6 : 20 * M 3 0 ^ 2 + 30 * M 2 0 * M 4 0 + 12 * M 1 0 * M 5 0 + 2 * M 0 0 * M 6 0
      = M 0 0 ^ 2 * (120 * q.derivative.derivative.derivative.eval 0 + 240 * q.derivative.derivative.eval 0 + 32 * q.derivative.eval 0) := by
    have := f6 0
    rw [E5] at this
    exact this.unique (d6.const_mul _)
  rw [o1, o3, q1, q2, q3, w1, w2] at E6
  have eA : M 2 0 = (M 2 0 / M 0 0) * M 0 0 := (div_mul_cancel₀ _ hp.ne').symm
  have eB : M 4 0 = (M 4 0 / M 0 0) * M 0 0 := (div_mul_cancel₀ _ hp.ne').symm
  have eC : M 6 0 = (M 6 0 / M 0 0) * M 0 0 := (div_mul_cancel₀ _ hp.ne').symm
  set A := M 2 0 / M 0 0 with hA
  set B := M 4 0 / M 0 0 with hB
  set D := M 6 0 / M 0 0 with hD
  set T := ((weights N K).map fun w => w ^ 3).sum with hT
  have key : M 0 0 ^ 2 * (30 * A * B + 2 * D) = M 0 0 ^ 2 * (120 * (A ^ 3 - 3 * A * ((4 * A + 3 * A ^ 2 - B) / 6) + 2 * T) + 240 * (A ^ 2 - (4 * A + 3 * A ^ 2 - B) / 6) + 32 * A) := by
    rw [← E6, eA, eB, eC]
    ring
  have := mul_left_cancel₀ (pow_ne_zero 2 hp.ne') key
  linear_combination (-(1 : ℝ) / 240) * this

/-- **The fence in the plane.** On every finite network with couplings `K ≥ 0` and at least two atoms, at every temperature: the second, the fourth and the sixth moment
`A`, `B`, `C` of the magnetization obey four inequalities. The first two say that no probability is negative. The last two come from the circle theorem of Lee and Yang. -/
theorem plane_fence (hK : ∀ e, 0 ≤ K e) (h2 : 2 ≤ Fintype.card N.V) :
    let A := mean N K fun σ => total N σ ^ 2
    let B := mean N K fun σ => total N σ ^ 4
    let C := mean N K fun σ => total N σ ^ 6
    let V := (4 * A + 3 * A ^ 2 - B) / 6
    let T := (30 * A ^ 3 - 15 * A * B + 60 * A ^ 2 + C - 20 * B + 64 * A) / 120
    0 < A ∧ A ^ 2 ≤ B ∧ B ^ 2 ≤ A * C ∧ V ^ 2 ≤ A * T ∧ 2 * T ^ 2 ≤ V ^ 3 ∧ A ≤ V := by
  intro A B C V T
  obtain ⟨hA, hAB, -⟩ := window N K hK h2 0
  have hA : 0 < A := hA
  have hAB : A ^ 2 ≤ B := hAB
  have hZ := Z_pos N K
  let p : (N.V → ℤˣ) → ℝ := fun σ => (∏ e, Real.exp (K e * (sp (σ (N.a e)) * sp (σ (N.b e))))) / Z N K
  have mp : ∀ F : (N.V → ℤˣ) → ℝ, mean N K F = ∑ σ, p σ * F σ := by
    intro F
    unfold mean num
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun σ _ => by simp only [p]; ring
  have p0 : ∀ σ, 0 ≤ p σ := fun σ => (div_pos (Finset.prod_pos fun _ _ => Real.exp_pos _) hZ).le
  have hBC : B ^ 2 ≤ A * C := by
    have := moments_lower p (total N) p0 (by rw [← mp]; exact hA) 2
    rw [← mp, ← mp, ← mp] at this
    have e : A * (B / A) ^ 2 = B ^ 2 / A := by field_simp
    have : B ^ 2 / A ≤ C := by rw [← e]; exact this
    rw [div_le_iff₀ hA] at this
    linarith
  have ma : mom N K (fun _ => 1) 2 0 / mom N K (fun _ => 1) 0 0 = A := by rw [mom_total, mom_Z]; rfl
  have mb : mom N K (fun _ => 1) 4 0 / mom N K (fun _ => 1) 0 0 = B := by rw [mom_total, mom_Z]; rfl
  have mc : mom N K (fun _ => 1) 6 0 / mom N K (fun _ => 1) 0 0 = C := by rw [mom_total, mom_Z]; rfl
  obtain ⟨w1, w2⟩ := weights_moments N K hK
  have w3 := weights_moments6 N K hK
  rw [ma] at w1
  rw [ma, mb] at w2
  rw [ma, mb, mc] at w3
  have h0 : ∀ w ∈ weights N K, 0 ≤ w := fun w hw => zero_le_one.trans (one_le_weights N K w hw)
  have c3 := cauchy3 (weights N K) h0 (by rw [w1]; exact hA)
  have p3 := pairs3 (weights N K) h0 (weights_pair N K hK h2)
  rw [w1, w2, w3] at c3
  rw [w2, w3] at p3
  have s2 := sq_sum_ge (weights N K) (one_le_weights N K)
  rw [w1, w2] at s2
  exact ⟨hA, hAB, hBC, c3, p3, s2⟩

/-- **The fence for the pair (a, c).** With `a = V / A²` and `c = T / A³`: `a² ≤ c` and `2 c² ≤ a³`. -/
theorem plane_fence_scaled (hK : ∀ e, 0 ≤ K e) (h2 : 2 ≤ Fintype.card N.V) :
    let A := mean N K fun σ => total N σ ^ 2
    let B := mean N K fun σ => total N σ ^ 4
    let C := mean N K fun σ => total N σ ^ 6
    let a := (4 * A + 3 * A ^ 2 - B) / 6 / A ^ 2
    let c := (30 * A ^ 3 - 15 * A * B + 60 * A ^ 2 + C - 20 * B + 64 * A) / 120 / A ^ 3
    a ^ 2 ≤ c ∧ 2 * c ^ 2 ≤ a ^ 3 := by
  intro A B C a c
  obtain ⟨hA, -, -, h1, h3, -⟩ := plane_fence N K hK h2
  have hA : 0 < A := hA
  constructor
  · show ((4 * A + 3 * A ^ 2 - B) / 6 / A ^ 2) ^ 2 ≤ (30 * A ^ 3 - 15 * A * B + 60 * A ^ 2 + C - 20 * B + 64 * A) / 120 / A ^ 3
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have : ((4 * A + 3 * A ^ 2 - B) / 6) ^ 2 * A ^ 3 ≤ A * ((30 * A ^ 3 - 15 * A * B + 60 * A ^ 2 + C - 20 * B + 64 * A) / 120) * A ^ 3 := mul_le_mul_of_nonneg_right h1 (by positivity)
    calc ((4 * A + 3 * A ^ 2 - B) / 6) ^ 2 * A ^ 3 ≤ A * ((30 * A ^ 3 - 15 * A * B + 60 * A ^ 2 + C - 20 * B + 64 * A) / 120) * A ^ 3 := this
      _ = (30 * A ^ 3 - 15 * A * B + 60 * A ^ 2 + C - 20 * B + 64 * A) / 120 * (A ^ 2) ^ 2 := by ring
  · show 2 * ((30 * A ^ 3 - 15 * A * B + 60 * A ^ 2 + C - 20 * B + 64 * A) / 120 / A ^ 3) ^ 2 ≤ ((4 * A + 3 * A ^ 2 - B) / 6 / A ^ 2) ^ 3
    have e1 : 2 * ((30 * A ^ 3 - 15 * A * B + 60 * A ^ 2 + C - 20 * B + 64 * A) / 120 / A ^ 3) ^ 2 = 2 * ((30 * A ^ 3 - 15 * A * B + 60 * A ^ 2 + C - 20 * B + 64 * A) / 120) ^ 2 * (A ^ 6)⁻¹ := by ring
    have e2 : ((4 * A + 3 * A ^ 2 - B) / 6 / A ^ 2) ^ 3 = ((4 * A + 3 * A ^ 2 - B) / 6) ^ 3 * (A ^ 6)⁻¹ := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr (pow_nonneg hA.le 6))

/-- **The fence for the numbers of the paper.** With `q = B / A²`, `r = C / A³`, `a = (3 - q) / 6` and `c = (r - 15 q + 30) / 120`, for every finite network:
`1 / (3 A) ≤ a ≤ 1 / 3`,   `a² + 1 / (45 A²) ≤ c`   and   `(6 a² + 9 a - 1) / 20 ≤ c`. -/
theorem plane_fence_plain (hK : ∀ e, 0 ≤ K e) (h2 : 2 ≤ Fintype.card N.V) :
    let A := mean N K fun σ => total N σ ^ 2
    let B := mean N K fun σ => total N σ ^ 4
    let C := mean N K fun σ => total N σ ^ 6
    let a := (3 - B / A ^ 2) / 6
    let c := (C / A ^ 3 - 15 * (B / A ^ 2) + 30) / 120
    1 / (3 * A) ≤ a ∧ a ≤ 1 / 3 ∧ a ^ 2 + 1 / (45 * A ^ 2) ≤ c ∧ (6 * a ^ 2 + 9 * a - 1) / 20 ≤ c := by
  intro A B C a c
  obtain ⟨hA, hAB, hBC, h1, -, hV⟩ := plane_fence N K hK h2
  have hA : 0 < A := hA
  have hAB : A ^ 2 ≤ B := hAB
  have hBC : B ^ 2 ≤ A * C := hBC
  have h1 : ((4 * A + 3 * A ^ 2 - B) / 6) ^ 2 ≤ A * ((30 * A ^ 3 - 15 * A * B + 60 * A ^ 2 + C - 20 * B + 64 * A) / 120) := h1
  have hV : A ≤ (4 * A + 3 * A ^ 2 - B) / 6 := hV
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 1 / (3 * A) ≤ (3 - B / A ^ 2) / 6
    have e : (3 - B / A ^ 2) / 6 - 1 / (3 * A) = (3 * A ^ 2 - B - 2 * A) / (6 * A ^ 2) := by field_simp; ring
    have : 0 ≤ (3 * A ^ 2 - B - 2 * A) / (6 * A ^ 2) := div_nonneg (by linarith) (by positivity)
    linarith
  · show (3 - B / A ^ 2) / 6 ≤ 1 / 3
    have e : 1 / 3 - (3 - B / A ^ 2) / 6 = (B - A ^ 2) / (6 * A ^ 2) := by field_simp; ring
    have : 0 ≤ (B - A ^ 2) / (6 * A ^ 2) := div_nonneg (by linarith) (by positivity)
    linarith
  · show ((3 - B / A ^ 2) / 6) ^ 2 + 1 / (45 * A ^ 2) ≤ (C / A ^ 3 - 15 * (B / A ^ 2) + 30) / 120
    have e : (C / A ^ 3 - 15 * (B / A ^ 2) + 30) / 120 - (((3 - B / A ^ 2) / 6) ^ 2 + 1 / (45 * A ^ 2)) = (3 * A * C + 15 * A ^ 2 * B - 10 * B ^ 2 - 8 * A ^ 2) / (360 * A ^ 4) := by field_simp; ring
    have n : 0 ≤ 3 * A * C + 15 * A ^ 2 * B - 10 * B ^ 2 - 8 * A ^ 2 := by nlinarith [h1, mul_nonneg hA.le (sub_nonneg.mpr hV)]
    have : 0 ≤ (3 * A * C + 15 * A ^ 2 * B - 10 * B ^ 2 - 8 * A ^ 2) / (360 * A ^ 4) := div_nonneg n (by positivity)
    linarith
  · show (6 * ((3 - B / A ^ 2) / 6) ^ 2 + 9 * ((3 - B / A ^ 2) / 6) - 1) / 20 ≤ (C / A ^ 3 - 15 * (B / A ^ 2) + 30) / 120
    have e : (C / A ^ 3 - 15 * (B / A ^ 2) + 30) / 120 - (6 * ((3 - B / A ^ 2) / 6) ^ 2 + 9 * ((3 - B / A ^ 2) / 6) - 1) / 20 = (A * C - B ^ 2) / (120 * A ^ 4) := by field_simp; ring
    have : 0 ≤ (A * C - B ^ 2) / (120 * A ^ 4) := div_nonneg (by linarith) (by positivity)
    linarith

end moments6
end Magnet

#print axioms Magnet.power_sums3
#print axioms Magnet.sinh_derivs6
#print axioms Magnet.weights_moments6
#print axioms Magnet.cauchy3
#print axioms Magnet.pairs3
#print axioms Magnet.plane_fence
#print axioms Magnet.plane_fence_scaled
#print axioms Magnet.plane_fence_plain
