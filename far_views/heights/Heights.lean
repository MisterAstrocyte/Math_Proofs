import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Cores of the proofs in the section "From typical distances to all distances"
31 December 2026.  Made with Claude, an AI model by Anthropic.

1. `envelope`: a sum over the scales that is never larger than c, from every start, is dominated by a quantity that can only fall.
2. `edge_two_sided`: if moreover its mean value is not negative, then for almost every view all sums lie between -c and c.
3. `one_way_stands_still`, `one_way_up_to`: what can only fall up to a constant c moves, for almost every view, only inside a window of length c.
4. `one_or_uncountable`: a connected metric space with countably many points has at most one point.
5. `distinct_iterates` (not used in the text): if the first B+1 iterates lie in a set with B points, two of them agree.
-/

open MeasureTheory Filter Finset
open scoped Topology

namespace Heights

variable {Ω : Type*}

/-- Sum of `w` over the first `n` zooms. -/
def S (T : Ω → Ω) (w : Ω → ℝ) (n : ℕ) (x : Ω) : ℝ := ∑ j ∈ range n, w (T^[j] x)

/-- The largest sum over all later scales. -/
noncomputable def top (T : Ω → Ω) (w : Ω → ℝ) (x : Ω) : ℝ := ⨆ n, S T w n x

theorem S_succ (T : Ω → Ω) (w : Ω → ℝ) (n : ℕ) (x : Ω) : S T w (n + 1) x = w x + S T w n (T x) := by
  unfold S
  rw [Finset.sum_range_succ', add_comm]
  simp [Function.iterate_succ_apply]

theorem envelope {T : Ω → Ω} {w : Ω → ℝ} {c : ℝ} (h : ∀ n x, S T w n x ≤ c) (x : Ω) :
    0 ≤ top T w x ∧ top T w x ≤ c ∧ w x ≤ top T w x - top T w (T x) := by
  have bdd : ∀ y, BddAbove (Set.range fun n => S T w n y) := fun y => ⟨c, by rintro _ ⟨n, rfl⟩; exact h n y⟩
  refine ⟨?_, ciSup_le fun n => h n x, ?_⟩
  · have := le_ciSup (bdd x) 0
    simpa [S, top] using this
  · have : top T w (T x) ≤ top T w x - w x := by
      refine ciSup_le fun n => ?_
      have h1 := le_ciSup (bdd x) (n + 1)
      have h2 := S_succ T w n x
      have h3 : S T w (n + 1) x ≤ top T w x := h1
      linarith
    linarith

/-- At the edge the exactly one-way quantity stands still: all sums stay between `-c` and `c`. -/
theorem edge_two_sided [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) {w : Ω → ℝ} (hw : Measurable w) (iw : Integrable w μ) {c : ℝ}
    (h : ∀ n x, S T w n x ≤ c) (hmean : 0 ≤ ∫ x, w x ∂μ) :
    ∀ᵐ x ∂μ, ∀ n, -c ≤ S T w n x ∧ S T w n x ≤ c := by
  have mS : ∀ n, Measurable (S T w n) := fun n => by
    unfold S
    exact Finset.measurable_sum _ fun j _ => hw.comp (hT.measurable.iterate j)
  have mt : Measurable (top T w) := Measurable.iSup mS
  have b : ∀ x, ‖top T w x‖ ≤ c := fun x => by
    obtain ⟨h0, h1, _⟩ := envelope h x
    rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have it : Integrable (top T w) μ := Integrable.of_bound mt.aestronglyMeasurable c (Eventually.of_forall b)
  have itT : Integrable (fun x => top T w (T x)) μ :=
    Integrable.of_bound (mt.comp hT.measurable).aestronglyMeasurable c (Eventually.of_forall fun x => b _)
  have e : ∫ x, top T w (T x) ∂μ = ∫ x, top T w x ∂μ := by
    have h1 := integral_map (μ := μ) hT.measurable.aemeasurable (f := top T w)
      (by rw [hT.map_eq]; exact mt.aestronglyMeasurable)
    rw [hT.map_eq] at h1
    exact h1.symm
  have g0 : ∀ x, 0 ≤ top T w x - top T w (T x) - w x := fun x => by
    have := (envelope h x).2.2; linarith
  have i0 : Integrable (fun x => top T w x - top T w (T x)) μ := it.sub itT
  have ig : Integrable (fun x => top T w x - top T w (T x) - w x) μ := i0.sub iw
  have hz : ∫ x, (top T w x - top T w (T x) - w x) ∂μ = 0 := by
    have h2 : ∫ x, (top T w x - top T w (T x) - w x) ∂μ = - ∫ x, w x ∂μ := by
      rw [integral_sub i0 iw, integral_sub it itT, e]; ring
    have h3 : 0 ≤ ∫ x, (top T w x - top T w (T x) - w x) ∂μ := integral_nonneg g0
    linarith
  have ae0 : ∀ᵐ x ∂μ, top T w x - top T w (T x) - w x = 0 := by
    have := (integral_eq_zero_iff_of_nonneg g0 ig).1 hz
    filter_upwards [this] with x hx using hx
  have all : ∀ᵐ x ∂μ, ∀ j, top T w (T^[j] x) - top T w (T (T^[j] x)) - w (T^[j] x) = 0 :=
    ae_all_iff.2 fun j => (hT.iterate j).quasiMeasurePreserving.ae ae0
  filter_upwards [all] with x hx n
  refine ⟨?_, h n x⟩
  have tel : ∀ n, S T w n x = top T w x - top T w (T^[n] x) := by
    intro n
    induction n with
    | zero => simp [S]
    | succ n ih =>
      have h4 : S T w (n + 1) x = S T w n x + w (T^[n] x) := by
        unfold S; rw [Finset.sum_range_succ]
      have h5 := hx n
      rw [h4, ih, Function.iterate_succ_apply']
      linarith
  have h6 := (envelope h x).1
  have h7 := (envelope h (T^[n] x)).2.1
  rw [tel n]; linarith

/-- A one-way quantity stands still under a law that zooming does not change (from our file Zoom.lean). -/
theorem one_way_stands_still [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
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
    have h1 := integral_map (μ := μ) hT.measurable.aemeasurable (f := fun x => Real.arctan (Φ x))
      (by rw [hT.map_eq]; exact hg.aestronglyMeasurable)
    rw [hT.map_eq] at h1
    exact h1.symm
  have g0 : 0 ≤ᵐ[μ] fun x => Real.arctan (Φ x) - Real.arctan (Φ (T x)) := by
    filter_upwards [h] with x hx
    have := Real.arctan_strictMono.monotone hx
    simp only [Pi.zero_apply]; linarith
  have hz : ∫ x, (Real.arctan (Φ x) - Real.arctan (Φ (T x))) ∂μ = 0 := by
    rw [integral_sub i1 i2, e]; ring
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae g0 (i1.sub i2)).1 hz] with x hx
  have h2 : Real.arctan (Φ x) - Real.arctan (Φ (T x)) = 0 := hx
  exact Real.arctan_injective (by linarith)

/-- One-way up to a constant `c` means: standing still up to `c`, for almost every view.
The trick: the supremum over all later scales is exactly one-way. -/
theorem one_way_up_to [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) {Φ : Ω → ℝ} (hΦ : Measurable Φ) {c : ℝ}
    (h : ∀ n, ∀ᵐ x ∂μ, Φ (T^[n] x) ≤ Φ x + c) :
    ∀ᵐ x ∂μ, ∀ m n, Φ (T^[m] x) ≤ Φ (T^[n] x) + c := by
  let Ψ : Ω → ℝ := fun x => ⨆ n, Φ (T^[n] x)
  have mΨ : Measurable Ψ := Measurable.iSup fun n => hΦ.comp (hT.measurable.iterate n)
  have h' : ∀ᵐ x ∂μ, ∀ n k, Φ (T^[k] (T^[n] x)) ≤ Φ (T^[n] x) + c :=
    ae_all_iff.2 fun n => (hT.iterate n).quasiMeasurePreserving.ae (ae_all_iff.2 h)
  have bdd : ∀ᵐ x ∂μ, BddAbove (Set.range fun n => Φ (T^[n] x)) := by
    filter_upwards [h'] with x hx
    exact ⟨Φ x + c, by rintro _ ⟨n, rfl⟩; exact hx 0 n⟩
  have mono : ∀ᵐ x ∂μ, Ψ (T x) ≤ Ψ x := by
    filter_upwards [bdd] with x hx
    refine ciSup_le fun n => ?_
    have := le_ciSup hx (n + 1)
    simpa [Function.iterate_succ_apply] using this
  have still := one_way_stands_still hT mΨ mono
  have still' : ∀ᵐ x ∂μ, ∀ n, Ψ (T (T^[n] x)) = Ψ (T^[n] x) :=
    ae_all_iff.2 fun n => (hT.iterate n).quasiMeasurePreserving.ae still
  filter_upwards [h', still', bdd] with x hx hs hb m n
  have same : ∀ n, Ψ (T^[n] x) = Ψ x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hs n, ih]
  have h1 : Φ (T^[m] x) ≤ Ψ x := le_ciSup hb m
  have h2 : Ψ (T^[n] x) ≤ Φ (T^[n] x) + c := ciSup_le fun k => hx n k
  rw [same n] at h2
  linarith

/-- A connected metric space with countably many points has at most one point. -/
theorem one_or_uncountable {X : Type*} [MetricSpace X] [PreconnectedSpace X] [Countable X] : Subsingleton X := by
  refine ⟨fun a b => ?_⟩
  by_contra hab
  have hd : 0 < dist a b := dist_pos.2 hab
  have hc : Continuous fun x => dist a x := continuous_const.dist continuous_id
  have hsub : Set.Icc 0 (dist a b) ⊆ Set.range fun x => dist a x := by
    intro t ht
    have := intermediate_value_univ a b hc
    exact this (by simpa using ht)
  have h2 : (Set.Icc (0 : ℝ) (dist a b)).Countable := (Set.countable_range _).mono hsub
  have h3 := Cardinal.mk_Icc_real hd
  have h4 := (Cardinal.le_aleph0_iff_set_countable).2 h2
  rw [h3] at h4
  exact absurd h4 (not_le.2 Cardinal.aleph0_lt_continuum)

/-- The step behind the height gap: `B + 1` iterates in a set of `B` points are not all different. -/
theorem distinct_iterates {X : Type*} [DecidableEq X] (T : X → X) (A : Finset X) (x : X)
    (h : ∀ j ≤ A.card, T^[j] x ∈ A) : ∃ i j, i < j ∧ j ≤ A.card ∧ T^[i] x = T^[j] x := by
  obtain ⟨i, hi, j, hj, hij, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (A.card + 1)) (t := A) (f := fun j => T^[j] x) (by simp)
    (fun j hj => h j (by simpa [Nat.lt_succ_iff] using hj))
  simp only [Finset.mem_range, Nat.lt_succ_iff] at hi hj
  rcases lt_or_gt_of_ne hij with hl | hl
  · exact ⟨i, j, hl, hj, e⟩
  · exact ⟨j, i, hl, hi, e.symm⟩

end Heights

#print axioms Heights.envelope
#print axioms Heights.edge_two_sided
#print axioms Heights.one_way_up_to
#print axioms Heights.one_or_uncountable
#print axioms Heights.distinct_iterates
