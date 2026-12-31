import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A finite calculation that says yes, and a random zoom into the critical magnet
31 December 2026.  Made with Claude, an AI model by Anthropic.  Cores of the proofs in "Three missing proofs for the numbers of the critical
Ising magnet: partial results" (Dang Van Viet).

1. `one_way_stands_still`: a quantity that can only go one way under a map stands still if the law is not changed by the map (Theorem 8(c)).
2. `walker_nonneg`, `walker_bound`: the walker on the ladder with death; the solution of his equation is bounded by (source)/(death rate) (Theorem 2).
3. `source_identity`, `rates_sum`: the algebra behind the explicit bound for the rungs (Theorem 2).
4. `tent_two_scale`, `doubling`: what is seen from twice the distance varies by bounded factors (Lemma 7).
5. `yes_kills_functionals`: a strict certificate and a functional exclude each other (Theorem 5, first half).
-/

open MeasureTheory Filter Finset
open scoped Topology

namespace Zoom

/-- A one-way quantity stands still under a law that zooming does not change. -/
theorem one_way_stands_still {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {Φ : Ω → ℝ} (hΦ : Measurable Φ)
    (h : ∀ᵐ x ∂μ, Φ (T x) ≤ Φ x) : ∀ᵐ x ∂μ, Φ (T x) = Φ x := by
  have hg : Measurable fun x => Real.arctan (Φ x) := Real.continuous_arctan.measurable.comp hΦ
  have hgT : Measurable fun x => Real.arctan (Φ (T x)) := hg.comp hT.measurable
  have bd : ∀ y : ℝ, ‖Real.arctan y‖ ≤ Real.pi / 2 := fun y => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(Real.neg_pi_div_two_lt_arctan y).le, (Real.arctan_lt_pi_div_two y).le⟩
  have i1 : Integrable (fun x => Real.arctan (Φ x)) μ :=
    Integrable.of_bound hg.aestronglyMeasurable (Real.pi / 2) (Eventually.of_forall fun x => bd _)
  have i2 : Integrable (fun x => Real.arctan (Φ (T x))) μ :=
    Integrable.of_bound hgT.aestronglyMeasurable (Real.pi / 2) (Eventually.of_forall fun x => bd _)
  have e : ∫ x, Real.arctan (Φ (T x)) ∂μ = ∫ x, Real.arctan (Φ x) ∂μ := by
    have := integral_map (μ := μ) hT.measurable.aemeasurable (f := fun x => Real.arctan (Φ x))
      hg.aestronglyMeasurable
    rw [hT.map_eq] at this
    exact this.symm
  have z : ∫ x, (Real.arctan (Φ x) - Real.arctan (Φ (T x))) ∂μ = 0 := by
    rw [integral_sub i1 i2, e, sub_self]
  have nn : 0 ≤ᵐ[μ] fun x => Real.arctan (Φ x) - Real.arctan (Φ (T x)) := by
    filter_upwards [h] with x hx
    exact sub_nonneg.2 (Real.arctan_strictMono.monotone hx)
  have := (integral_eq_zero_iff_of_nonneg_ae nn (i1.sub i2)).1 z
  filter_upwards [this] with x hx
  have hx' : Real.arctan (Φ x) = Real.arctan (Φ (T x)) := sub_eq_zero.1 hx
  exact (Real.arctan_strictMono.injective hx').symm

/-- The walker on the ladder: up from `m` with rate `A m`, down with rate `C m`, death with rate `lam`.  `w` is a barrier: it tends to infinity
and the walker does not raise it faster than `lam` allows.  A function that is bounded below and that the walker with death does not raise is
nowhere negative. -/
theorem walker_nonneg (A C f w : ℕ → ℝ) (lam B : ℝ) (hl : 0 < lam) (hA : ∀ m, 0 ≤ A m) (hC : ∀ m, 0 ≤ C m)
    (hw : ∀ m, 0 ≤ w m) (hwt : Tendsto w atTop atTop)
    (hwe : ∀ m, A m * (w (m + 1) - w m) - C m * (w m - w (m - 1)) ≤ lam * w m)
    (hB : ∀ m, -B ≤ f m) (hf : ∀ m, A m * (f (m + 1) - f m) - C m * (f m - f (m - 1)) ≤ lam * f m) (m : ℕ) : 0 ≤ f m := by
  by_contra hcon
  rw [not_le] at hcon
  -- add a small multiple of the barrier; the sum is still negative at `m`
  obtain ⟨η, hη, hηm⟩ : ∃ η : ℝ, 0 < η ∧ f m + η * w m < 0 := by
    refine ⟨-f m / (2 * (w m + 1)), by have := hw m; have : 0 < -f m := by linarith
                                       positivity, ?_⟩
    have h2 := hw m
    have : -f m / (2 * (w m + 1)) * w m ≤ -f m / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  set V : ℕ → ℝ := fun k => f k + η * w k with hV
  -- far out `V` is positive, so it has a smallest value
  have far : ∀ᶠ k in atTop, 0 < V k := by
    filter_upwards [hwt.eventually_gt_atTop (B / η)] with k hk
    have h1 : B < η * w k := by rw [div_lt_iff₀ hη] at hk; linarith
    have := hB k
    simp only [hV]; linarith
  obtain ⟨K, hK⟩ := eventually_atTop.1 far
  obtain ⟨j, hj, hjmin⟩ := (range (max K (m + 1) + 1)).exists_min_image V ⟨0, by simp⟩
  have hjm : V j ≤ V m := hjmin m (by rw [mem_range]; omega)
  have hmin : ∀ k, V j ≤ V k := by
    intro k
    by_cases hk : k ∈ range (max K (m + 1) + 1)
    · exact hjmin k hk
    · have : K ≤ k := by rw [mem_range] at hk; omega
      have h1 := hK k this
      have h2 : V m < 0 := hηm
      linarith
  have hneg : V j < 0 := lt_of_le_of_lt hjm hηm
  have a1 := mul_nonneg (hA j) (sub_nonneg.2 (hmin (j + 1)))
  have a2 := mul_nonneg (hC j) (sub_nonneg.2 (hmin (j - 1)))
  have e1 := hf j
  have e2 := mul_le_mul_of_nonneg_left (hwe j) hη.le
  have key : A j * (V (j + 1) - V j) - C j * (V j - V (j - 1)) - lam * V j
      = (A j * (f (j + 1) - f j) - C j * (f j - f (j - 1)) - lam * f j)
        + (η * (A j * (w (j + 1) - w j) - C j * (w j - w (j - 1))) - η * (lam * w j)) := by
    simp only [hV]; ring
  have b4 : lam * V j < 0 := mul_neg_of_pos_of_neg hl hneg
  nlinarith

/-- A bounded solution of the walker's equation with a source of size at most `s` is at most `s / lam`. -/
theorem walker_bound (A C U w : ℕ → ℝ) (lam s B : ℝ) (hl : 0 < lam) (hA : ∀ m, 0 ≤ A m) (hC : ∀ m, 0 ≤ C m)
    (hw : ∀ m, 0 ≤ w m) (hwt : Tendsto w atTop atTop)
    (hwe : ∀ m, A m * (w (m + 1) - w m) - C m * (w m - w (m - 1)) ≤ lam * w m)
    (hUB : ∀ m, |U m| ≤ B)
    (hU : ∀ m, |A m * (U (m + 1) - U m) - C m * (U m - U (m - 1)) - lam * U m| ≤ s) (m : ℕ) : |U m| ≤ s / lam := by
  have hs : lam * (s / lam) = s := by field_simp
  rw [abs_le]
  constructor
  · have := walker_nonneg A C (fun k => s / lam + U k) w lam (B - s / lam) hl hA hC hw hwt hwe
      (fun k => by have := (abs_le.1 (hUB k)).1; linarith)
      (fun k => by
        have := (abs_le.1 (hU k)).2
        have e : lam * (s / lam + U k) = s + lam * U k := by rw [mul_add, hs]
        rw [e]; nlinarith) m
    linarith
  · have := walker_nonneg A C (fun k => s / lam - U k) w lam (B - s / lam) hl hA hC hw hwt hwe
      (fun k => by have := (abs_le.1 (hUB k)).2; linarith)
      (fun k => by
        have := (abs_le.1 (hU k)).1
        have e : lam * (s / lam - U k) = s - lam * U k := by rw [mul_sub, hs]
        rw [e]; nlinarith) m
    linarith

/-- The algebra behind the explicit bound for the rungs (`q = m + p - 1/2`, `b = (p-1)^2`). -/
theorem source_identity (q b E : ℝ) :
    (q - 1/2)^2 * ((q - 1/2)^2 - b) * ((q + 1)^2 + E) - (q + 1/2)^2 * ((q + 1/2)^2 - b) * ((q - 1)^2 + E)
      = 2 * q * (q^2 * (1/2 - b - 2 * E) - 3/8 + b/2 - E/2 + b * E) := by ring

/-- The tent `max (1 - |t|) 0` seen from twice the distance is a sum of three tents. -/
theorem tent_two_scale (t : ℝ) :
    max (1 - |t / 2|) 0 = 1 / 2 * max (1 - |t + 1|) 0 + max (1 - |t|) 0 + 1 / 2 * max (1 - |t - 1|) 0 := by
  rcases le_total t (-2) with h | h
  · rw [abs_of_nonpos (by linarith : t / 2 ≤ 0), abs_of_nonpos (by linarith : t + 1 ≤ 0), abs_of_nonpos (by linarith : t ≤ 0),
      abs_of_nonpos (by linarith : t - 1 ≤ 0), max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith)]
    ring
  rcases le_total t (-1) with h1 | h1
  · rw [abs_of_nonpos (by linarith : t / 2 ≤ 0), abs_of_nonpos (by linarith : t + 1 ≤ 0), abs_of_nonpos (by linarith : t ≤ 0),
      abs_of_nonpos (by linarith : t - 1 ≤ 0), max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith)]
    ring
  rcases le_total t 0 with h2 | h2
  · rw [abs_of_nonpos (by linarith : t / 2 ≤ 0), abs_of_nonneg (by linarith : 0 ≤ t + 1), abs_of_nonpos (by linarith : t ≤ 0),
      abs_of_nonpos (by linarith : t - 1 ≤ 0), max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_right (by linarith)]
    ring
  rcases le_total t 1 with h3 | h3
  · rw [abs_of_nonneg (by linarith : 0 ≤ t / 2), abs_of_nonneg (by linarith : 0 ≤ t + 1), abs_of_nonneg (by linarith : 0 ≤ t),
      abs_of_nonpos (by linarith : t - 1 ≤ 0), max_eq_left (by linarith), max_eq_right (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith)]
    ring
  rcases le_total t 2 with h4 | h4
  · rw [abs_of_nonneg (by linarith : 0 ≤ t / 2), abs_of_nonneg (by linarith : 0 ≤ t + 1), abs_of_nonneg (by linarith : 0 ≤ t),
      abs_of_nonneg (by linarith : 0 ≤ t - 1), max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_left (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith : 0 ≤ t / 2), abs_of_nonneg (by linarith : 0 ≤ t + 1), abs_of_nonneg (by linarith : 0 ≤ t),
      abs_of_nonneg (by linarith : 0 ≤ t - 1), max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith)]
    ring

/-- Doubling the window.  `G i j` are the covariances of the windows, all with the same variance `V` and none negative; the big window is the
sum with weights `w i`.  Then its variance lies between `(∑ w²) V` and `(∑ w)² V`. -/
theorem doubling {ι : Type*} (s : Finset ι) (G : ι → ι → ℝ) (w : ι → ℝ) (V : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hd : ∀ i ∈ s, G i i = V) (hG : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ G i j) (hc : ∀ i ∈ s, ∀ j ∈ s, G i j ≤ V) :
    (∑ i ∈ s, w i ^ 2) * V ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * G i j ∧
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * G i j ≤ (∑ i ∈ s, w i) ^ 2 * V := by
  constructor
  · rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    have h := single_le_sum (f := fun j => w i * w j * G i j) (fun j hj => mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (hG i hi j hj)) hi
    have e : w i ^ 2 * V = w i * w i * G i i := by rw [hd i hi]; ring
    rw [e]; exact h
  · have e : (∑ i ∈ s, w i) ^ 2 * V = ∑ i ∈ s, ∑ j ∈ s, w i * w j * V := by
      rw [sq, sum_mul_sum, sum_mul]
      exact sum_congr rfl fun i _ => by rw [sum_mul]
    rw [e]
    exact sum_le_sum fun i hi => sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (hc i hi j hj) (mul_nonneg (hw i hi) (hw j hj))

/-- A yes-certificate kills every functional.  `R m` is the strength on rung `m` (in units of the free strengths), zero on the forbidden
rungs `E` and at least `c > 0` on all others.  A functional `l` that is not negative on the allowed rungs, not positive on the columns of the
fields and has `∑ l + |∑ (-1)^m l| ≤ 0` vanishes on all allowed rungs. -/
theorem yes_kills_functionals {ι : Type*} [Fintype ι] (E : Finset ℕ) (l : ℕ → ℝ) (hl : Summable l) (r : ι → ℕ → ℝ) (B : ℝ)
    (hr : ∀ i m, |r i m| ≤ B) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (k : ℝ) (hk : |k| ≤ 1) (R : ℕ → ℝ)
    (hR : ∀ m, R m = 1 + k * (-1) ^ m + ∑ i, p i * r i m) (c : ℝ) (hc : 0 < c) (h0 : ∀ m ∈ E, R m = 0) (h1 : ∀ m ∉ E, c ≤ R m)
    (hpos : ∀ m ∉ E, 0 ≤ l m) (hcol : ∀ i, ∑' m, l m * r i m ≤ 0) (hid : ∑' m, l m + |∑' m, l m * (-1) ^ m| ≤ 0) :
    ∀ m ∉ E, l m = 0 := by
  have ha : Summable fun m => |l m| := hl.abs
  have s1 : Summable fun m => l m * (-1 : ℝ) ^ m := by
    refine Summable.of_abs ?_
    refine ha.congr fun m => ?_
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
  have s2 : ∀ i, Summable fun m => l m * r i m := fun i => by
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun m => abs_nonneg _) (fun m => ?_) (ha.mul_right B))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hr i m) (abs_nonneg _)
  have s3 : Summable fun m => ∑ i, p i * (l m * r i m) := summable_sum fun i _ => (s2 i).mul_left (p i)
  have e : ∀ m, l m * R m = l m + k * (l m * (-1) ^ m) + ∑ i, p i * (l m * r i m) := fun m => by
    rw [hR m, mul_add, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun i _ => by ring
  have sR : Summable fun m => l m * R m := by
    refine ((hl.add (s1.mul_left k)).add s3).congr fun m => (e m).symm
  have t : ∑' m, l m * R m = ∑' m, l m + k * ∑' m, l m * (-1) ^ m + ∑ i, p i * ∑' m, l m * r i m := by
    rw [tsum_congr e, (hl.add (s1.mul_left k)).tsum_add s3, hl.tsum_add (s1.mul_left k), tsum_mul_left,
      Summable.tsum_finsetSum fun i _ => (s2 i).mul_left (p i)]
    congr 1
    exact sum_congr rfl fun i _ => tsum_mul_left
  have b1 : ∑ i, p i * ∑' m, l m * r i m ≤ 0 := sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hp i) (hcol i)
  have b2 : k * ∑' m, l m * (-1) ^ m ≤ |∑' m, l m * (-1) ^ m| := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hk
  have nn : ∀ m, 0 ≤ l m * R m := fun m => by
    by_cases hm : m ∈ E
    · rw [h0 m hm, mul_zero]
    · exact mul_nonneg (hpos m hm) (le_trans hc.le (h1 m hm))
  have z : ∑' m, l m * R m = 0 := le_antisymm (by rw [t]; linarith) (tsum_nonneg nn)
  have hz : HasSum (fun m => l m * R m) 0 := z ▸ sR.hasSum
  intro m hm
  have := congrFun ((hasSum_zero_iff_of_nonneg nn).1 hz) m
  have hRm : R m ≠ 0 := ne_of_gt (lt_of_lt_of_le hc (h1 m hm))
  exact (mul_eq_zero.1 this).resolve_right hRm

/-- The rates of the walker add up to a square polynomial. -/
theorem rates_sum (m p : ℝ) (h : 2 * p + 2 * m - 1 ≠ 0) :
    (m + 1) * (p + m) * (2 * p + m - 1) / (2 * (2 * p + 2 * m - 1)) + m * (p + m - 1) * (2 * p + m - 2) / (2 * (2 * p + 2 * m - 1))
      = (m ^ 2 + (2 * p - 1) * m + p) / 2 := by
  rw [← add_div, div_eq_div_iff (mul_ne_zero two_ne_zero h) two_ne_zero]
  ring

end Zoom

#print axioms Zoom.one_way_stands_still
#print axioms Zoom.walker_nonneg
#print axioms Zoom.walker_bound
#print axioms Zoom.source_identity
#print axioms Zoom.tent_two_scale
#print axioms Zoom.doubling
#print axioms Zoom.yes_kills_functionals
#print axioms Zoom.rates_sum
