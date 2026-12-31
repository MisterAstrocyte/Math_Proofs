import ManyMagnets
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.HasLawExists

/-!
# One critical behaviour for all φ⁴ magnets

Dang Van Viet, Dresden, Germany, 29 December 2026, 23:30

Dyson's hierarchical magnet in dimension three. This file continues `ManyMagnets.lean` (sections 1 to 50), which must stand next to it.
It begins with the definitions that the theorems speak about. The theorems are in the last section: `Dyson.one_critical_behaviour`, `Dyson.densities` and `Dyson.phi_four`.

The idea. An atom is called narrower than the `φ ^ 4` laws of strength `q` if the quotient of the exponential moments of the two laws
rises first and then falls, whatever the quadratic term of the `φ ^ 4` law is. Three facts together give the theorem.
* One doubling turns "narrower than strength `q`" into "narrower than strength `1.018 q`", as long as the magnet is not much colder than
  the critical one and `q ≤ 0.0185` (sections 52 to 63).
* One single magnet, with the weight `(1 + s ^ 2 / 21) ^ 16 * exp (-(1.51 s ^ 2 + 10 ^ (-50) s ^ 4))`, is wider than all `φ ^ 4` laws of strength
  0.0185, and a calculation with whole numbers shows that its critical orbit reaches the region around the limit law (sections 66 to 71).
* Every other magnet lies above the magnet with the spins 1, -1. So after finitely many doublings it is caught between two magnets that
  tend to the same limit law (sections 61, 62 and 72).
No `sorry`, no `native_decide`, no axioms besides the three usual ones.
-/

/-! ## 51. Definitions: atoms with any law. The mean values are integrals. -/

section

open Finset Filter Topology MeasureTheory
open scoped BigOperators Nat

namespace Dyson

/-- the states of `2 ^ n` real spins as a measurable space -/
instance measConf : ∀ n, MeasurableSpace (Conf ℝ n)
  | 0 => inferInstanceAs (MeasurableSpace ℝ)
  | n + 1 => @Prod.instMeasurableSpace _ _ (measConf n) (measConf n)

/-- `2 ^ n` independent spins with the law `μ` -/
noncomputable def free (μ : Measure ℝ) : ∀ n, Measure (Conf ℝ n)
  | 0 => μ
  | n + 1 => @Measure.prod _ _ (measConf n) (measConf n) (free μ n) (free μ n)

/-- the total spin of `2 ^ n` real spins -/
abbrev total (n : ℕ) : Conf ℝ n → ℝ := spin (fun s : ℝ => s) n

/-- the mean value of `f` at the inverse temperature `β` in the magnet whose atoms have the law `μ` -/
noncomputable def gibbs (κ : ℝ) (μ : Measure ℝ) (β : ℝ) (n : ℕ) (f : Conf ℝ n → ℝ) : ℝ :=
  (∫ x, Real.exp (β * bond κ (fun s : ℝ => s) n x) * f x ∂free μ n) / ∫ x, Real.exp (β * bond κ (fun s : ℝ => s) n x) ∂free μ n

/-- the possible laws of an atom: symmetric, with finite mean values of `exp (s * x ^ 2)` for every `s`, not concentrated in zero -/
structure Atom (μ : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  symm : μ.map (fun x => -x) = μ
  exp : ∀ s : ℝ, Integrable (fun x => Real.exp (s * x ^ 2)) μ
  pos : 0 < ∫ x, x ^ 2 ∂μ

/-- all mean values of the total spin in its natural scale converge, to the numbers `W l` -/
def LimitLaw (κ : ℝ) (μ : Measure ℝ) (β : ℝ) (W : ℕ → ℝ) : Prop :=
  ∀ l, Tendsto (fun n => gibbs κ μ β n fun x => (β * κ ^ n * total n x ^ 2) ^ l) atTop (𝓝 (W l))

/-- `χ` is the susceptibility -/
def Chi (κ : ℝ) (μ : Measure ℝ) (β χ : ℝ) : Prop :=
  Tendsto (fun n => gibbs κ μ β n (fun x => total n x ^ 2) / 2 ^ n) atTop (𝓝 χ)

/-- `M` is the magnetization -/
def Mag (κ : ℝ) (μ : Measure ℝ) (β M : ℝ) : Prop :=
  0 ≤ M ∧ Tendsto (fun n => gibbs κ μ β n fun x => (total n x / 2 ^ n) ^ 2) atTop (𝓝 (M ^ 2))

/-- the power laws close to `βc` -/
def Powers (κ : ℝ) (μ : Measure ℝ) (βc γ : ℝ) : Prop :=
  ∃ C₁ C₂ t₀ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < t₀ ∧ t₀ < βc ∧ ∀ t, 0 < t → t < t₀ →
    (∃ χ, Chi κ μ (βc - t) χ ∧ C₁ * t ^ (-γ) ≤ χ ∧ χ ≤ C₂ * t ^ (-γ))
    ∧ ∃ M, Mag κ μ (βc + t) M ∧ C₁ * t ^ (γ / 4) ≤ M ∧ M ≤ C₂ * t ^ (γ / 4)

/-- **A phase transition** at the inverse temperature `βc`, with the limit law `W` and the exponent `γ` -/
def PhaseTransition (κ : ℝ) (μ : Measure ℝ) (W : ℕ → ℝ) (γ βc : ℝ) : Prop :=
  (LimitLaw κ μ βc W ∧ ∀ β > 0, LimitLaw κ μ β W → β = βc)
  ∧ (∀ β, 0 < β → β < βc → (∃ χ, Chi κ μ β χ) ∧ Mag κ μ β 0)
  ∧ (Tendsto (fun n => gibbs κ μ βc n (fun x => total n x ^ 2) / 2 ^ n) atTop atTop ∧ Mag κ μ βc 0)
  ∧ (∀ β > βc, ∃ M > 0, Mag κ μ β M)
  ∧ Powers κ μ βc γ

/-- The law `μ` is narrower than the `φ ^ 4` laws of strength `q`: for every real `p` the quotient of the two functions
`t ↦ mean value of cosh (t * s)`, for `μ` and for the density `exp (-(p * s ^ 2 + q * s ^ 4))`, first rises and then falls: whenever it is
at least `C` at the points `x < z`, it is at least `C` in between. -/
def Narrower (μ : Measure ℝ) (q : ℝ) : Prop :=
  ∀ p : ℝ, ∀ ⦃x y z : ℝ⦄, 0 < x → x < y → y < z → ∀ C : ℝ,
    C * (∫ s, Real.cosh (x * s) * Real.exp (-(p * s ^ 2 + q * s ^ 4))) ≤ ∫ s, Real.cosh (x * s) ∂μ →
    C * (∫ s, Real.cosh (z * s) * Real.exp (-(p * s ^ 2 + q * s ^ 4))) ≤ ∫ s, Real.cosh (z * s) ∂μ →
    C * (∫ s, Real.cosh (y * s) * Real.exp (-(p * s ^ 2 + q * s ^ 4))) ≤ ∫ s, Real.cosh (y * s) ∂μ

/-- the atom with the density `exp (-v (s ^ 2))`, divided by its integral -/
noncomputable def densityLaw (v : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun s => ENNReal.ofReal (Real.exp (-v (s ^ 2)) / ∫ t, Real.exp (-v (t ^ 2)))

end Dyson

end

/-! ## 52. The φ⁴ laws: moments, and the order from concave exponents -/

section

/-!
-/

open MeasureTheory Filter Topology Set
open Dyson.Ord

namespace Dyson.Phi

/-- the weight of a `φ ^ 4` atom -/
noncomputable def ex (p q v : ℝ) : ℝ := Real.exp (-(p * v ^ 2 + q * v ^ 4))

theorem ex_pos (p q v : ℝ) : 0 < ex p q v := Real.exp_pos _

theorem ex_cont (p q : ℝ) : Continuous (ex p q) := by unfold ex; fun_prop

theorem ex_even (p q v : ℝ) : ex p q |v| = ex p q v := by
  unfold ex; rw [sq_abs, show |v| ^ 4 = (|v| ^ 2) ^ 2 by ring, sq_abs]; ring_nf

/-- a `φ ^ 4` weight lies below a multiple of any Gaussian weight -/
theorem ex_le {q : ℝ} (hq : 0 < q) (p r v : ℝ) : ex p q v ≤ Real.exp ((r - p) ^ 2 / (4 * q)) * Real.exp (-(r * v ^ 2)) := by
  unfold ex; rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
  have : 0 ≤ (2 * q * v ^ 2 - (r - p)) ^ 2 / (4 * q) := by positivity
  have e : (2 * q * v ^ 2 - (r - p)) ^ 2 / (4 * q) = q * v ^ 4 - (r - p) * v ^ 2 + (r - p) ^ 2 / (4 * q) := by field_simp; ring
  linarith

theorem ex_dens {q : ℝ} (hq : 0 < q) (p : ℝ) : Dens (ex p q) where
  cont := ex_cont p q
  pos := ex_pos p q
  even := ex_even p q
  int t := by
    refine Integrable.mono' ((gauss t 0).1.const_mul (Real.exp ((1 / 2 - p) ^ 2 / (4 * q))))
      ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).mul (ex_cont p q)).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    have c := (Real.cosh_pos (t * v)).le
    rw [Real.norm_of_nonneg (mul_nonneg c (ex_pos p q v).le)]
    have h := mul_le_mul_of_nonneg_left (ex_le hq p (1 / 2) v) c
    refine h.trans (le_of_eq ?_)
    rw [zero_mul, Real.cosh_zero, mul_one, show -v ^ 2 / 2 = -(1 / 2 * v ^ 2) by ring]; ring

theorem int_pow {q : ℝ} (hq : 0 < q) (p : ℝ) (j : ℕ) : Integrable fun v => v ^ (2 * j) * ex p q v := (ex_dens hq p).int_mo j

theorem mo_pos {q : ℝ} (hq : 0 < q) (p : ℝ) (j : ℕ) : 0 < mo (ex p q) j := (ex_dens hq p).mo_pos j

theorem int3 {f g h : ℝ → ℝ} (If : Integrable f) (Ig : Integrable g) (Ih : Integrable h) (a b c : ℝ) :
    Integrable (fun v => a * f v - b * g v - c * h v)
      ∧ ∫ v, (a * f v - b * g v - c * h v) = a * (∫ v, f v) - b * (∫ v, g v) - c * ∫ v, h v := by
  have i12 : Integrable fun v => a * f v - b * g v := (If.const_mul a).sub (Ig.const_mul b)
  refine ⟨i12.sub (Ih.const_mul c), ?_⟩
  rw [integral_sub i12 (Ih.const_mul c), integral_sub (If.const_mul a) (Ig.const_mul b), integral_const_mul, integral_const_mul,
    integral_const_mul]

/-- integration by parts -/
theorem parts {q : ℝ} (hq : 0 < q) (p : ℝ) (j : ℕ) :
    (2 * j + 1) * mo (ex p q) j = 2 * p * mo (ex p q) (j + 1) + 4 * q * mo (ex p q) (j + 2) := by
  have hd : ∀ v : ℝ, HasDerivAt (fun v => v ^ (2 * j + 1) * ex p q v)
      ((2 * j + 1) * (v ^ (2 * j) * ex p q v) - 2 * p * (v ^ (2 * (j + 1)) * ex p q v) - 4 * q * (v ^ (2 * (j + 2)) * ex p q v)) v := by
    intro v
    have h1 : HasDerivAt (fun v : ℝ => v ^ (2 * j + 1)) (((2 * j + 1 : ℕ) : ℝ) * v ^ (2 * j)) v := by
      simpa using hasDerivAt_pow (2 * j + 1) v
    have h2 : HasDerivAt (fun v : ℝ => -(p * v ^ 2 + q * v ^ 4)) (-(p * (2 * v) + q * (4 * v ^ 3))) v := by
      have a := (hasDerivAt_pow 2 v).const_mul p
      have b := (hasDerivAt_pow 4 v).const_mul q
      refine HasDerivAt.congr_deriv (f := fun v : ℝ => -(p * v ^ 2 + q * v ^ 4)) (a.add b).neg ?_
      push_cast; ring
    refine (h1.mul h2.exp).congr_deriv ?_
    unfold ex; push_cast; ring
  have i0 := int_pow hq p j; have i1 := int_pow hq p (j + 1); have i2 := int_pow hq p (j + 2)
  have i3 : Integrable fun v => v ^ (2 * j + 1) * ex p q v := by
    refine Integrable.mono' (i0.add i1) ((continuous_id.pow _).mul (ex_cont p q)).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    have e := (ex_pos p q v).le
    rw [norm_mul, Real.norm_of_nonneg e]
    change |v ^ (2 * j + 1)| * _ ≤ v ^ (2 * j) * ex p q v + v ^ (2 * (j + 1)) * ex p q v
    rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ e
    rw [pow_succ, abs_mul, show v ^ (2 * (j + 1)) = v ^ (2 * j) * v ^ 2 by ring, ← mul_one_add]
    have n : 0 ≤ v ^ (2 * j) := by rw [pow_mul]; positivity
    rw [abs_of_nonneg n]; refine mul_le_mul_of_nonneg_left ?_ n
    nlinarith [sq_nonneg (|v| - 1), sq_abs v, abs_nonneg v]
  have t := int3 i0 i1 i2 (2 * j + 1) (2 * p) (4 * q)
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd t.1 i3
  rw [t.2] at h
  unfold mo; linarith

/-- the inequality of Cauchy and Schwarz for the moments -/
theorem schwarz {q : ℝ} (hq : 0 < q) (p : ℝ) (j : ℕ) : mo (ex p q) (j + 1) ^ 2 ≤ mo (ex p q) j * mo (ex p q) (j + 2) := by
  set r := mo (ex p q) (j + 1) / mo (ex p q) j with hr
  have p0 := mo_pos hq p j
  have i0 := int_pow hq p j; have i1 := int_pow hq p (j + 1); have i2 := int_pow hq p (j + 2)
  have h : 0 ≤ ∫ v, (1 * (v ^ (2 * (j + 2)) * ex p q v) - 2 * r * (v ^ (2 * (j + 1)) * ex p q v) - -r ^ 2 * (v ^ (2 * j) * ex p q v)) := by
    refine integral_nonneg fun v => ?_
    have n : 0 ≤ v ^ (2 * j) := by rw [pow_mul]; positivity
    have e := (ex_pos p q v).le
    have : 0 ≤ v ^ (2 * j) * ex p q v * (v ^ 2 - r) ^ 2 := by positivity
    refine this.trans_eq ?_; ring
  rw [(int3 i2 i1 i0 1 (2 * r) (-r ^ 2)).2] at h
  change 0 ≤ 1 * mo (ex p q) (j + 2) - 2 * r * mo (ex p q) (j + 1) - -r ^ 2 * mo (ex p q) j at h
  rw [one_mul, neg_mul, sub_neg_eq_add] at h
  have e : r * mo (ex p q) j = mo (ex p q) (j + 1) := div_mul_cancel₀ _ p0.ne'
  have : 0 ≤ (mo (ex p q) (j + 2) - 2 * r * mo (ex p q) (j + 1) + r ^ 2 * mo (ex p q) j) * mo (ex p q) j := mul_nonneg h p0.le
  rw [← e] at this ⊢; nlinarith

/-- the fourth moment is at most three times the square of the second one -/
theorem gaussian_bound {q : ℝ} (hq : 0 < q) (p : ℝ) : mo (ex p q) 0 * mo (ex p q) 2 ≤ 3 * mo (ex p q) 1 ^ 2 := by
  have a := parts hq p 0; have b := parts hq p 1; have c := schwarz hq p 1
  norm_num at a b c
  have h : 3 * mo (ex p q) 1 ^ 2 - mo (ex p q) 0 * mo (ex p q) 2
      = 4 * q * (mo (ex p q) 1 * mo (ex p q) 3 - mo (ex p q) 2 ^ 2) := by
    linear_combination (mo (ex p q) 1) * b - (mo (ex p q) 2) * a
  have : 0 ≤ 4 * q * (mo (ex p q) 1 * mo (ex p q) 3 - mo (ex p q) 2 ^ 2) := by
    have : 0 ≤ mo (ex p q) 1 * mo (ex p q) 3 - mo (ex p q) 2 ^ 2 := by linarith
    positivity
  linarith

/-- the mean square -/
noncomputable def me (q p : ℝ) : ℝ := mo (ex p q) 1 / mo (ex p q) 0

theorem me_pos {q : ℝ} (hq : 0 < q) (p : ℝ) : 0 < me q p := div_pos (mo_pos hq p 1) (mo_pos hq p 0)

/-- two inequalities for the mean square -/
theorem me_up {q : ℝ} (hq : 0 < q) (p : ℝ) : 2 * p * me q p + 4 * q * me q p ^ 2 ≤ 1 := by
  have a := parts hq p 0; have c := schwarz hq p 0; have p0 := mo_pos hq p 0
  norm_num at a c
  unfold me; rw [div_pow]
  have : 2 * p * (mo (ex p q) 1 / mo (ex p q) 0) + 4 * q * (mo (ex p q) 1 ^ 2 / mo (ex p q) 0 ^ 2)
      = (2 * p * mo (ex p q) 1 + 4 * q * (mo (ex p q) 1 ^ 2 / mo (ex p q) 0)) / mo (ex p q) 0 := by field_simp
  rw [this, div_le_one p0]
  have : mo (ex p q) 1 ^ 2 / mo (ex p q) 0 ≤ mo (ex p q) 2 := by rw [div_le_iff₀ p0]; linarith
  nlinarith

theorem me_low {q : ℝ} (hq : 0 < q) (p : ℝ) : 1 ≤ 2 * p * me q p + 12 * q * me q p ^ 2 := by
  have a := parts hq p 0; have c := gaussian_bound hq p; have p0 := mo_pos hq p 0
  norm_num at a
  unfold me; rw [div_pow]
  have : 2 * p * (mo (ex p q) 1 / mo (ex p q) 0) + 12 * q * (mo (ex p q) 1 ^ 2 / mo (ex p q) 0 ^ 2)
      = (2 * p * mo (ex p q) 1 + 4 * q * (3 * mo (ex p q) 1 ^ 2 / mo (ex p q) 0)) / mo (ex p q) 0 := by field_simp; ring
  rw [this, le_div_iff₀ p0, one_mul]
  have : mo (ex p q) 2 ≤ 3 * mo (ex p q) 1 ^ 2 / mo (ex p q) 0 := by rw [le_div_iff₀ p0]; linarith
  nlinarith

/-- the derivative of a moment with respect to the mass -/
theorem mo_deriv {q : ℝ} (hq : 0 < q) (j : ℕ) (p₀ : ℝ) :
    HasDerivAt (fun p => mo (ex p q) j) (-mo (ex p₀ q) (j + 1)) p₀ := by
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := fun p v => v ^ (2 * j) * ex p q v)
    (F' := fun p v => -(v ^ (2 * (j + 1)) * ex p q v)) (bound := fun v => v ^ (2 * (j + 1)) * ex (p₀ - 1) q v)
    (x₀ := p₀) (Ioi_mem_nhds (show p₀ - 1 < p₀ by linarith))
    (Eventually.of_forall fun p => ((continuous_id.pow _).mul (ex_cont p q)).aestronglyMeasurable) (int_pow hq p₀ j)
    (((continuous_id.pow _).mul (ex_cont p₀ q)).neg.aestronglyMeasurable) (Eventually.of_forall fun v p hp => ?_)
    (int_pow hq (p₀ - 1) (j + 1)) (Eventually.of_forall fun v p _ => ?_)).2
  · refine h.congr_deriv ?_
    rw [integral_neg]; rfl
  · have n : 0 ≤ v ^ (2 * (j + 1)) := by rw [pow_mul]; positivity
    rw [norm_neg, Real.norm_of_nonneg (mul_nonneg n (ex_pos p q v).le)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) n
    have hp : p₀ - 1 < p := hp
    nlinarith [sq_nonneg v]
  · have h2 : HasDerivAt (fun p : ℝ => -(p * v ^ 2 + q * v ^ 4)) (-(v ^ 2)) p := by
      refine HasDerivAt.congr_deriv (f := fun p : ℝ => -(p * v ^ 2 + q * v ^ 4)) (((hasDerivAt_id p).mul_const (v ^ 2)).add_const (q * v ^ 4)).neg ?_
      ring
    refine (h2.exp.const_mul (v ^ (2 * j))).congr_deriv ?_
    unfold ex; ring

theorem me_deriv {q : ℝ} (hq : 0 < q) (p : ℝ) :
    HasDerivAt (me q) (-((mo (ex p q) 2 * mo (ex p q) 0 - mo (ex p q) 1 ^ 2) / mo (ex p q) 0 ^ 2)) p := by
  refine ((mo_deriv hq 1 p).div (mo_deriv hq 0 p) (mo_pos hq p 0).ne').congr_deriv ?_
  norm_num; ring

theorem me_anti {q : ℝ} (hq : 0 < q) : Antitone (me q) :=
  antitone_of_deriv_nonpos (fun p => (me_deriv hq p).differentiableAt) fun p => by
    rw [(me_deriv hq p).deriv]
    have := schwarz hq p 0; norm_num at this
    have : 0 ≤ (mo (ex p q) 2 * mo (ex p q) 0 - mo (ex p q) 1 ^ 2) / mo (ex p q) 0 ^ 2 := div_nonneg (by linarith) (by positivity)
    linarith

/-- The free energy of a `φ ^ 4` atom bends only a little. -/
theorem log_concave {q : ℝ} (hq : 0 < q) {p₀ m : ℝ} (hm : me q p₀ ≤ m) :
    ConcaveOn ℝ (Ici p₀) fun p => Real.log (mo (ex p q) 0) - m ^ 2 * (p - p₀) ^ 2 := by
  have d : ∀ p, HasDerivAt (fun p => Real.log (mo (ex p q) 0) - m ^ 2 * (p - p₀) ^ 2) (-me q p - 2 * m ^ 2 * (p - p₀)) p := by
    intro p
    have h1 := (mo_deriv hq 0 p).log (mo_pos hq p 0).ne'
    have h2 := (((hasDerivAt_id p).sub_const p₀).pow 2).const_mul (m ^ 2)
    refine (h1.sub h2).congr_deriv ?_
    unfold me; simp; ring
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici _) (fun p _ => (d p).continuousAt.continuousWithinAt)
    (fun p _ => (d p).differentiableAt.differentiableWithinAt) ?_
  rw [show deriv (fun p => Real.log (mo (ex p q) 0) - m ^ 2 * (p - p₀) ^ 2) = fun p => -me q p - 2 * m ^ 2 * (p - p₀) from
    funext fun p => (d p).deriv, interior_Ici]
  have d2 : ∀ p, HasDerivAt (fun p => -me q p - 2 * m ^ 2 * (p - p₀))
      ((mo (ex p q) 2 * mo (ex p q) 0 - mo (ex p q) 1 ^ 2) / mo (ex p q) 0 ^ 2 - 2 * m ^ 2) p := by
    intro p
    refine ((me_deriv hq p).neg.sub (((hasDerivAt_id p).sub_const p₀).const_mul (2 * m ^ 2))).congr_deriv ?_
    simp
  refine antitoneOn_of_deriv_nonpos (convex_Ioi _) (fun p _ => (d2 p).continuousAt.continuousWithinAt)
    (fun p _ => (d2 p).differentiableAt.differentiableWithinAt) fun p hp => ?_
  rw [interior_Ioi] at hp
  rw [(d2 p).deriv]
  have g := gaussian_bound hq p; have p0 := mo_pos hq p 0; have mp := me_pos hq p
  have l : me q p ≤ m := (me_anti hq (le_of_lt hp)).trans hm
  have : (mo (ex p q) 2 * mo (ex p q) 0 - mo (ex p q) 1 ^ 2) / mo (ex p q) 0 ^ 2 ≤ 2 * me q p ^ 2 := by
    unfold me; rw [div_pow, ← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ (by positivity); linarith
  nlinarith

/-! ### From concave exponents to the order -/

theorem hump_of_concave {f₁ f₂ g : ℝ → ℝ} (hg : ConcaveOn ℝ (Ici 0) g) (h2 : ∀ v, 0 < f₂ v)
    (h : ∀ v, 0 < v → f₁ v = f₂ v * Real.exp (g (v ^ 2))) : HumpOn f₁ f₂ := by
  intro x y z x0 xy yz C c1 c3
  have y0 := x0.trans xy; have z0 := y0.trans yz
  rw [h x x0, mul_comm C, mul_le_mul_iff_right₀ (h2 x)] at c1
  rw [h z z0, mul_comm C, mul_le_mul_iff_right₀ (h2 z)] at c3
  rw [h y y0, mul_comm C, mul_le_mul_iff_right₀ (h2 y)]
  have m := hg.min_le_of_mem_Icc (x := x ^ 2) (y := z ^ 2) (z := y ^ 2) (mem_Ici.2 (by positivity)) (mem_Ici.2 (by positivity))
    ⟨by nlinarith, by nlinarith⟩
  rcases min_le_iff.1 m with t | t
  · exact c1.trans (Real.exp_le_exp.2 t)
  · exact c3.trans (Real.exp_le_exp.2 t)

theorem rise_of_mono {f₁ f₂ g : ℝ → ℝ} (hg : MonotoneOn g (Ici 0)) (h2 : ∀ v, 0 < f₂ v)
    (h : ∀ v, 0 < v → f₁ v = f₂ v * Real.exp (g (v ^ 2))) : RiseOn f₁ f₂ := by
  intro x y x0 xy
  have y0 := x0.trans_le xy
  rw [h x x0, h y y0]
  have := Real.exp_le_exp.2 (hg (mem_Ici.2 (by positivity)) (mem_Ici.2 (by positivity)) (show x ^ 2 ≤ y ^ 2 by nlinarith))
  have := mul_le_mul_of_nonneg_left this (mul_pos (h2 x) (h2 y)).le
  linarith

end Dyson.Phi

end

/-! ## 53. The doubling of a φ⁴ law -/

section

open MeasureTheory Filter Topology Set
open Dyson.Ord

namespace Dyson.Phi

/-- the exponential moments of a `φ ^ 4` law -/
noncomputable def Fi (p q t : ℝ) : ℝ := ∫ v, Real.cosh (t * v) * ex p q v

theorem Fi_pos {q : ℝ} (hq : 0 < q) (p t : ℝ) : 0 < Fi p q t := (ex_dens hq p).cosh_pos t

theorem gaussI (t : ℝ) {r : ℝ} (hr : 0 < r) : Integrable fun v : ℝ => Real.cosh (t * v) * Real.exp (-(r * v ^ 2)) := by
  have s0 : 0 < Real.sqrt (2 * r) := Real.sqrt_pos.2 (by positivity)
  have h := (gauss (t / Real.sqrt (2 * r)) 0).1.comp_mul_left' s0.ne'
  refine h.congr (Eventually.of_forall fun v => ?_)
  have s2 : Real.sqrt (2 * r) ^ 2 = 2 * r := Real.sq_sqrt (by positivity)
  simp only [zero_mul, Real.cosh_zero, mul_one]
  rw [show t / Real.sqrt (2 * r) * (Real.sqrt (2 * r) * v) = t * v by field_simp, mul_pow, s2]
  congr 2; ring

theorem cosh_le_two (a b : ℝ) : Real.cosh (a + b) ≤ 2 * (Real.cosh a * Real.cosh b) := by
  rw [Real.cosh_add]
  have h1 := Real.cosh_pos a; have h2 := Real.cosh_pos b
  have h3 := (Real.sinh_lt_cosh a).le; have h4 := (Real.sinh_lt_cosh b).le
  have h5 : -Real.sinh a ≤ Real.cosh a := by rw [← Real.sinh_neg, ← Real.cosh_neg]; exact (Real.sinh_lt_cosh _).le
  have h6 : -Real.sinh b ≤ Real.cosh b := by rw [← Real.sinh_neg, ← Real.cosh_neg]; exact (Real.sinh_lt_cosh _).le
  nlinarith

/-- two atoms side by side: the law of the sum -/
noncomputable def rho0 (p q s : ℝ) : ℝ := Real.exp (-(p * s ^ 2 / 2 + q * s ^ 4 / 8)) * mo (ex (2 * p + 3 * q * s ^ 2) (2 * q)) 0

theorem mo_zero_eq (p q : ℝ) : mo (ex p q) 0 = ∫ v, ex p q v := by unfold mo; simp

theorem rho0_pos {q : ℝ} (hq : 0 < q) (p s : ℝ) : 0 < rho0 p q s := mul_pos (Real.exp_pos _) (mo_pos (by positivity) _ 0)

theorem rho0_cont {q : ℝ} (hq : 0 < q) (p : ℝ) : Continuous (rho0 p q) := by
  have c : Continuous fun p => mo (ex p (2 * q)) 0 := continuous_iff_continuousAt.2 fun p => (mo_deriv (by positivity) 0 p).continuousAt
  unfold rho0
  exact (by fun_prop : Continuous fun s : ℝ => Real.exp (-(p * s ^ 2 / 2 + q * s ^ 4 / 8))).mul
    (c.comp (by fun_prop : Continuous fun s : ℝ => 2 * p + 3 * q * s ^ 2))

theorem mo_anti {q : ℝ} (hq : 0 < q) (j : ℕ) : Antitone fun p => mo (ex p q) j :=
  antitone_of_deriv_nonpos (fun p => (mo_deriv hq j p).differentiableAt) fun p => by
    rw [(mo_deriv hq j p).deriv]; linarith [mo_pos hq p (j + 1)]

theorem rho0_le {q : ℝ} (hq : 0 < q) (p s : ℝ) : rho0 p q s ≤ mo (ex (2 * p) (2 * q)) 0 * ex (p / 2) (q / 8) s := by
  have h := mo_anti (q := 2 * q) (by positivity) 0 (show 2 * p ≤ 2 * p + 3 * q * s ^ 2 by have := sq_nonneg s; nlinarith)
  unfold rho0 ex at *
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans (le_of_eq ?_)
  congr 2; ring

/-- the square of the exponential moment belongs to the sum of two atoms -/
theorem Fi_sq {q : ℝ} (hq : 0 < q) (p u : ℝ) : Fi p q u ^ 2 = ∫ s, Real.cosh (u * s) * rho0 p q s := by
  have ic := (ex_dens hq p).int u
  have cc : Continuous fun v => Real.cosh (u * v) := by fun_prop
  have is : Integrable fun v => Real.sinh (u * v) * ex p q v := by
    refine Integrable.mono' ic (((by fun_prop : Continuous fun v => Real.sinh (u * v)).mul (ex_cont p q)).aestronglyMeasurable)
      (Eventually.of_forall fun v => ?_)
    rw [norm_mul, Real.norm_of_nonneg (ex_pos p q v).le]
    refine mul_le_mul_of_nonneg_right ?_ (ex_pos p q v).le
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, (Real.sinh_lt_cosh _).le⟩
    have := (Real.sinh_lt_cosh (-(u * v))).le
    rw [Real.sinh_neg, Real.cosh_neg] at this; linarith
  have s0 : ∫ v, Real.sinh (u * v) * ex p q v = 0 := by
    have h := integral_neg_eq_self (fun v => Real.sinh (u * v) * ex p q v) volume
    have e : ∀ v, Real.sinh (u * -v) * ex p q (-v) = -(Real.sinh (u * v) * ex p q v) := fun v => by
      rw [mul_neg, Real.sinh_neg, ← ex_even p q (-v), abs_neg, ex_even]; ring
    simp only [e, integral_neg] at h; linarith
  -- both atoms
  have h1 : Fi p q u ^ 2 = ∫ x, ∫ y, Real.cosh (u * (x + y)) * (ex p q x * ex p q y) := by
    have e : ∀ x, ∫ y, Real.cosh (u * (x + y)) * (ex p q x * ex p q y)
        = Real.cosh (u * x) * ex p q x * Fi p q u := by
      intro x
      have : ∀ y, Real.cosh (u * (x + y)) * (ex p q x * ex p q y) = Real.cosh (u * x) * ex p q x * (Real.cosh (u * y) * ex p q y)
          + Real.sinh (u * x) * ex p q x * (Real.sinh (u * y) * ex p q y) := fun y => by
        rw [mul_add, Real.cosh_add]; ring
      simp only [this]
      rw [integral_add (ic.const_mul _) (is.const_mul _), integral_const_mul, integral_const_mul, s0]; unfold Fi; ring
    simp only [e]; rw [integral_mul_const]; unfold Fi; ring
  have h2 : ∀ x, ∫ y, Real.cosh (u * (x + y)) * (ex p q x * ex p q y) = ∫ s, Real.cosh (u * s) * (ex p q x * ex p q (s - x)) := by
    intro x
    rw [← integral_sub_right_eq_self (fun y => Real.cosh (u * (x + y)) * (ex p q x * ex p q y)) x]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only []; rw [show x + (s - x) = s by ring]
  simp only [h2] at h1
  set K := Real.exp ((2 - p) ^ 2 / (4 * q)) with hK
  have K0 : 0 < K := Real.exp_pos _
  have ip : Integrable (Function.uncurry fun x s => Real.cosh (u * s) * (ex p q x * ex p q (s - x))) (volume.prod volume) := by
    have g := ((gaussI 0 (r := 1) one_pos).mul_prod (gaussI u (r := 1 / 2) (by norm_num))).const_mul (K ^ 2)
    refine Integrable.mono' g ?_ (Eventually.of_forall fun z => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have c := ex_cont p q
      exact (cc.comp continuous_snd).mul ((c.comp continuous_fst).mul (c.comp (continuous_snd.sub continuous_fst)))
    · obtain ⟨x, s⟩ := z
      have c0 := (Real.cosh_pos (u * s)).le
      have a := ex_le hq p 2 x; have b := ex_le hq p 2 (s - x)
      have pa := ex_pos p q x; have pb := ex_pos p q (s - x)
      change ‖Real.cosh (u * s) * (ex p q x * ex p q (s - x))‖ ≤ K ^ 2 * (Real.cosh (0 * x) * Real.exp (-(1 * x ^ 2)) * (Real.cosh (u * s) * Real.exp (-(1 / 2 * s ^ 2))))
      rw [Real.norm_of_nonneg (by positivity), zero_mul, Real.cosh_zero, one_mul]
      have e : Real.exp (-(2 * x ^ 2)) * Real.exp (-(2 * (s - x) ^ 2)) ≤ Real.exp (-(1 * x ^ 2)) * Real.exp (-(1 / 2 * s ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.2 ?_
        nlinarith [sq_nonneg (3 * x - 2 * s), sq_nonneg s]
      have ab : ex p q x * ex p q (s - x) ≤ K ^ 2 * (Real.exp (-(1 * x ^ 2)) * Real.exp (-(1 / 2 * s ^ 2))) := by
        refine (mul_le_mul a b pb.le (by positivity)).trans ?_
        calc _ = K ^ 2 * (Real.exp (-(2 * x ^ 2)) * Real.exp (-(2 * (s - x) ^ 2))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left e (by positivity)
      calc _ ≤ Real.cosh (u * s) * (K ^ 2 * (Real.exp (-(1 * x ^ 2)) * Real.exp (-(1 / 2 * s ^ 2)))) := mul_le_mul_of_nonneg_left ab c0
        _ = _ := by ring
  rw [h1, integral_integral_swap ip]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only []
  rw [integral_const_mul, ← integral_add_right_eq_self (fun x => ex p q x * ex p q (s - x)) (s / 2)]
  congr 1
  unfold rho0
  rw [mo_zero_eq, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  simp only []; unfold ex
  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- the function that is smoothed in one doubling -/
noncomputable def db (κ : ℝ) (P : ℝ → ℝ) (v : ℝ) : ℝ := Real.exp (-v ^ 2 / 2) * P (Real.sqrt κ * v) ^ 2

/-- one doubling of the exponential moments -/
noncomputable def Nx (κ : ℝ) (P : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ v, Real.cosh (t * v) * db κ P v) / (Real.sqrt (2 * Real.pi) * Real.exp (t ^ 2 / 2))

theorem fac_pos (t : ℝ) : 0 < Real.sqrt (2 * Real.pi) * Real.exp (t ^ 2 / 2) :=
  mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.exp_pos _)

/-- the law after one doubling -/
noncomputable def rho (κ p q s : ℝ) : ℝ := Real.exp (κ * s ^ 2 / 2) * rho0 p q s

theorem rho_le {q : ℝ} (hq : 0 < q) (κ p s : ℝ) : rho κ p q s ≤ mo (ex (2 * p) (2 * q)) 0 * ex ((p - κ) / 2) (q / 8) s := by
  unfold rho
  refine (mul_le_mul_of_nonneg_left (rho0_le hq p s) (Real.exp_pos _).le).trans (le_of_eq ?_)
  unfold ex; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

theorem rho_dens {q : ℝ} (hq : 0 < q) (κ p : ℝ) : Dens (rho κ p q) where
  cont := (by fun_prop : Continuous fun s : ℝ => Real.exp (κ * s ^ 2 / 2)).mul (rho0_cont hq p)
  pos s := mul_pos (Real.exp_pos _) (rho0_pos hq p s)
  even s := by unfold rho rho0; rw [show |s| ^ 4 = (|s| ^ 2) ^ 2 by ring, sq_abs]; ring_nf
  int t := by
    refine Integrable.mono' (((ex_dens (show 0 < q / 8 by positivity) ((p - κ) / 2)).int t).const_mul (mo (ex (2 * p) (2 * q)) 0))
      ((by fun_prop : Continuous fun v : ℝ => Real.cosh (t * v)).mul
        ((by fun_prop : Continuous fun s : ℝ => Real.exp (κ * s ^ 2 / 2)).mul (rho0_cont hq p))).aestronglyMeasurable
      (Eventually.of_forall fun s => ?_)
    have c0 := (Real.cosh_pos (t * s)).le
    have r0 : 0 < rho κ p q s := mul_pos (Real.exp_pos _) (rho0_pos hq p s)
    rw [Real.norm_of_nonneg (mul_nonneg c0 r0.le)]
    exact (mul_le_mul_of_nonneg_left (rho_le hq κ p s) c0).trans (le_of_eq (by ring))

theorem Nx_Fi {q κ : ℝ} (hq : 0 < q) (hκ : 0 < κ) (p t : ℝ) :
    Nx κ (Fi p q) t = ∫ s, Real.cosh (Real.sqrt κ * t * s) * rho κ p q s := by
  have k2 : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
  unfold Nx; rw [div_eq_iff (fac_pos t).ne']
  set M := mo (ex (2 * p) (2 * q)) 0
  have M0 : 0 < M := mo_pos (by positivity) _ 0
  have e : ∀ v, Real.cosh (t * v) * db κ (Fi p q) v
      = ∫ s, Real.cosh (t * v) * (Real.exp (-v ^ 2 / 2) * Real.cosh (Real.sqrt κ * s * v)) * rho0 p q s := by
    intro v
    unfold db; rw [Fi_sq hq, ← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only []; rw [show Real.sqrt κ * v * s = Real.sqrt κ * s * v by ring]; ring
  simp only [e]
  have ip : Integrable (Function.uncurry fun v s => Real.cosh (t * v) * (Real.exp (-v ^ 2 / 2) * Real.cosh (Real.sqrt κ * s * v)) * rho0 p q s)
      (volume.prod volume) := by
    have i2 : Integrable fun s : ℝ => M * ex (p / 2 - κ) (q / 8) s := by
      have := ((ex_dens (show 0 < q / 8 by positivity) (p / 2 - κ)).int 0).const_mul M
      simpa using this
    refine Integrable.mono' ((gaussI t (r := 1 / 4) (by norm_num)).mul_prod i2) ?_ (Eventually.of_forall fun z => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have c := (rho0_cont hq p).comp (continuous_snd (X := ℝ) (Y := ℝ))
      have c2 : Continuous fun z : ℝ × ℝ => Real.cosh (t * z.1) * (Real.exp (-z.1 ^ 2 / 2) * Real.cosh (Real.sqrt κ * z.2 * z.1)) := by fun_prop
      exact c2.mul c
    · obtain ⟨v, s⟩ := z
      have c0 := (Real.cosh_pos (t * v)).le; have r0 := (rho0_pos hq p s).le
      have c1 := (Real.cosh_pos (Real.sqrt κ * s * v)).le
      change ‖Real.cosh (t * v) * (Real.exp (-v ^ 2 / 2) * Real.cosh (Real.sqrt κ * s * v)) * rho0 p q s‖
        ≤ Real.cosh (t * v) * Real.exp (-(1 / 4 * v ^ 2)) * (M * ex (p / 2 - κ) (q / 8) s)
      rw [Real.norm_of_nonneg (by positivity)]
      have a : Real.cosh (Real.sqrt κ * s * v) ≤ Real.exp (v ^ 2 / 4 + κ * s ^ 2) := by
        have l : |Real.sqrt κ * s * v| ≤ v ^ 2 / 4 + κ * s ^ 2 := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (v / 2 + Real.sqrt κ * s), sq_nonneg (v / 2 - Real.sqrt κ * s)]
        rw [← Real.cosh_abs, Real.cosh_eq]
        have e1 := Real.exp_le_exp.2 l
        have e2 : Real.exp (-|Real.sqrt κ * s * v|) ≤ Real.exp |Real.sqrt κ * s * v| := Real.exp_le_exp.2 (by linarith [abs_nonneg (Real.sqrt κ * s * v)])
        linarith
      have b := rho0_le hq p s
      calc _ ≤ Real.cosh (t * v) * (Real.exp (-v ^ 2 / 2) * Real.exp (v ^ 2 / 4 + κ * s ^ 2)) * (M * ex (p / 2) (q / 8) s) := by
            gcongr
        _ = _ := by
            unfold ex
            rw [show Real.exp (-(1 / 4 * v ^ 2)) = Real.exp (-v ^ 2 / 2) * Real.exp (v ^ 2 / 4) by rw [← Real.exp_add]; congr 1; ring,
              show Real.exp (-((p / 2 - κ) * s ^ 2 + q / 8 * s ^ 4)) = Real.exp (κ * s ^ 2) * Real.exp (-(p / 2 * s ^ 2 + q / 8 * s ^ 4)) by
                rw [← Real.exp_add]; congr 1; ring, Real.exp_add]; ring
  rw [integral_integral_swap ip, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only []
  rw [integral_mul_const, (gauss t (Real.sqrt κ * s)).2]
  unfold rho
  rw [mul_pow, k2, show t * (Real.sqrt κ * s) = Real.sqrt κ * t * s by ring, show κ * s ^ 2 / 2 = κ * s ^ 2 / 2 from rfl]; ring

end Dyson.Phi

end

/-! ## 54. A doubled φ⁴ law is narrower than another φ⁴ law -/

section

open MeasureTheory Filter Topology Set
open Dyson.Ord

namespace Dyson.Phi

/-- the order for functions passes to the smoothed functions -/
theorem db_hump {κ : ℝ} (hκ : 0 < κ) {P R : ℝ → ℝ} (p : ∀ t, 0 < P t) (p' : ∀ t, 0 < R t) (h : HumpOn P R) :
    HumpOn (db κ P) (db κ R) := by
  have k0 : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  intro x y z x0 xy yz C c1 c3
  unfold db at c1 c3 ⊢
  have ex := Real.exp_pos (-x ^ 2 / 2); have ez := Real.exp_pos (-z ^ 2 / 2); have ey := Real.exp_pos (-y ^ 2 / 2)
  rcases le_or_gt C 0 with hC | hC
  · have t1 : 0 < Real.exp (-y ^ 2 / 2) * P (Real.sqrt κ * y) ^ 2 := mul_pos ey (pow_pos (p _) 2)
    have t2 : 0 < Real.exp (-y ^ 2 / 2) * R (Real.sqrt κ * y) ^ 2 := mul_pos ey (pow_pos (p' _) 2)
    nlinarith
  · have conv : ∀ w, C * (Real.exp (-w ^ 2 / 2) * R (Real.sqrt κ * w) ^ 2) ≤ Real.exp (-w ^ 2 / 2) * P (Real.sqrt κ * w) ^ 2
        ↔ Real.sqrt C * R (Real.sqrt κ * w) ≤ P (Real.sqrt κ * w) := by
      intro w
      have ew := Real.exp_pos (-w ^ 2 / 2)
      rw [show C * (Real.exp (-w ^ 2 / 2) * R (Real.sqrt κ * w) ^ 2) = Real.exp (-w ^ 2 / 2) * (Real.sqrt C * R (Real.sqrt κ * w)) ^ 2 by
          rw [mul_pow, Real.sq_sqrt hC.le]; ring, mul_le_mul_iff_right₀ ew,
        pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) (p' _).le) (p _).le two_ne_zero]
    rw [conv] at c1 c3 ⊢
    exact h (mul_pos k0 x0) (mul_lt_mul_of_pos_left xy k0) (mul_lt_mul_of_pos_left yz k0) _ c1 c3

/-- the order principle for one doubling, for functions -/
theorem Nx_hump {κ : ℝ} (hκ : 0 < κ) {P R : ℝ → ℝ} (p : ∀ t, 0 < P t) (p' : ∀ t, 0 < R t) (dP : Dens (db κ P)) (dR : Dens (db κ R))
    (h : HumpOn P R) : HumpOn (Nx κ P) (Nx κ R) := by
  have h2 := (db_hump hκ p p' h).smooth dP dR
  intro x y z x0 xy yz C c1 c3
  have t := h2 x0 xy yz C
  have conv : ∀ w, C * Nx κ R w ≤ Nx κ P w ↔ C * (∫ v, Real.cosh (w * v) * db κ R v) ≤ ∫ v, Real.cosh (w * v) * db κ P v := by
    intro w; unfold Nx; rw [← mul_div_assoc, div_le_div_iff_of_pos_right (fac_pos w)]
  rw [conv] at c1 c3 ⊢
  exact t c1 c3

/-- **Transitivity.** `A` lies below every member of a family `B p`, and every member lies below `C`; then `A` lies below `C`. -/
theorem trans_hump {A C : ℝ → ℝ} {B : ℝ → ℝ → ℝ} {p₁ : ℝ} (Ap : ∀ t, 0 < A t) (Am : ∀ x z, 0 < x → x < z → A x < A z)
    (Bp : ∀ p, p₁ ≤ p → ∀ t, 0 < B p t) (Bc : ∀ t, ContinuousOn (fun p => B p t) (Ici p₁))
    (Bl : ∀ x z, 0 < x → x < z → ∀ r : ℝ, 1 < r → ∃ p, p₁ ≤ p ∧ B p z ≤ r * B p x)
    (AB : ∀ p, p₁ ≤ p → HumpOn A (B p)) (rise : RiseOn (B p₁) A) (BC : ∀ p, p₁ ≤ p → HumpOn (B p) C) : HumpOn A C := by
  intro x y z x0 xy yz K c1 c3
  have xz := xy.trans yz
  obtain ⟨P, hP, hP2⟩ := Bl x z x0 xz (A z / A x) (by rw [one_lt_div (Ap x)]; exact Am x z x0 xz)
  have f1 : 0 ≤ B p₁ z * A x - A z * B p₁ x := by have := rise x0 xz.le; linarith
  have f2 : B P z * A x - A z * B P x ≤ 0 := by
    have : B P z * A x ≤ A z / A x * B P x * A x := mul_le_mul_of_nonneg_right hP2 (Ap x).le
    rw [show A z / A x * B P x * A x = A z * B P x by have := (Ap x).ne'; field_simp] at this; linarith
  have cf : ContinuousOn (fun p => B p z * A x - A z * B p x) (Icc p₁ P) :=
    ((((Bc z).mul_const _).sub ((Bc x).const_mul _)).mono Icc_subset_Ici_self)
  obtain ⟨p, hp, h0⟩ := intermediate_value_Icc' hP cf ⟨f2, f1⟩
  simp only [] at h0
  have bx := Bp p hp.1 x; have bz := Bp p hp.1 z; have b0 := Bp p hp.1 y
  set k := A x / B p x with hk
  have k0 : 0 < k := div_pos (Ap x) bx
  have e1 : k * B p x = A x := div_mul_cancel₀ _ bx.ne'
  have e3 : k * B p z = A z := by rw [hk, div_mul_eq_mul_div, div_eq_iff bx.ne']; linarith
  have a := AB p hp.1 x0 xy yz k e1.le e3.le
  have b := BC p hp.1 x0 xy yz (K / k) (by rw [div_mul_eq_mul_div, div_le_iff₀ k0]; linarith)
    (by rw [div_mul_eq_mul_div, div_le_iff₀ k0]; linarith)
  rw [div_mul_eq_mul_div, div_le_iff₀ k0] at b
  linarith

/-- If a quotient rises and falls at most once and lies below its value at zero near zero, then it falls. -/
theorem rise_gen {A B : ℝ → ℝ} (Bp : ∀ t, 0 < B t) (cA : ContinuousAt A 0) (cB : ContinuousAt B 0) (h : HumpOn A B)
    {t₀ : ℝ} (t0 : 0 < t₀) (near : ∀ t, 0 < t → t < t₀ → A t * B 0 < B t * A 0) : RiseOn B A := by
  have cr : ContinuousAt (fun t => A t / B t) 0 := cA.div cB (Bp 0).ne'
  -- the quotient is everywhere below its value at zero
  have low : ∀ x, 0 < x → A x / B x < A 0 / B 0 := by
    have l1 : ∀ x, 0 < x → x < t₀ → A x / B x < A 0 / B 0 := fun x h1 h2 => by
      rw [div_lt_div_iff₀ (Bp x) (Bp 0)]; linarith [near x h1 h2]
    intro x x0
    rcases lt_or_ge x t₀ with hx | hx
    · exact l1 x x0 hx
    · by_contra! hc
      have m0 : 0 < t₀ / 2 := by positivity
      have lm := l1 (t₀ / 2) m0 (by linarith)
      obtain ⟨e, e0, em, he⟩ : ∃ e, 0 < e ∧ e < t₀ / 2 ∧ A (t₀ / 2) / B (t₀ / 2) < A e / B e := by
        have := (cr.tendsto.eventually (lt_mem_nhds lm)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
        obtain ⟨e, h1, h2⟩ := (this.and (Ioo_mem_nhdsGT m0)).exists
        exact ⟨e, h2.1, h2.2, h1⟩
      obtain ⟨c, c1, c2⟩ := exists_between (lt_min he (lm.trans_le hc))
      have g := h e0 em (show t₀ / 2 < x by linarith) c (by rw [← le_div_iff₀ (Bp e)]; exact (c2.trans_le (min_le_left _ _)).le)
        (by rw [← le_div_iff₀ (Bp x)]; exact (c2.trans_le (min_le_right _ _)).le)
      rw [← le_div_iff₀ (Bp _)] at g; linarith
  intro x y x0 xy
  rcases eq_or_lt_of_le xy with rfl | xy
  · exact le_rfl |>.trans_eq (by ring)
  by_contra! hc
  have hr : A x / B x < A y / B y := by rw [div_lt_div_iff₀ (Bp x) (Bp y)]; linarith
  obtain ⟨e, e0, ex, he⟩ : ∃ e, 0 < e ∧ e < x ∧ A x / B x < A e / B e := by
    have := (cr.tendsto.eventually (lt_mem_nhds (low x x0))).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨e, h1, h2⟩ := (this.and (Ioo_mem_nhdsGT x0)).exists
    exact ⟨e, h2.1, h2.2, h1⟩
  obtain ⟨c, c1, c2⟩ := exists_between (lt_min he hr)
  have g := h e0 ex xy c (by rw [← le_div_iff₀ (Bp e)]; exact (c2.trans_le (min_le_left _ _)).le)
    (by rw [← le_div_iff₀ (Bp y)]; exact (c2.trans_le (min_le_right _ _)).le)
  rw [← le_div_iff₀ (Bp _)] at g; linarith

/-! ### The doubled `φ ^ 4` law lies below stronger `φ ^ 4` laws -/

/-- a stretched variable -/
theorem HumpOn.stretch {A B : ℝ → ℝ} (h : HumpOn A B) {c : ℝ} (hc : 0 < c) : HumpOn (fun t => A (c * t)) fun t => B (c * t) :=
  fun _ _ _ x0 xy yz C c1 c3 => h (mul_pos hc x0) (mul_lt_mul_of_pos_left xy hc) (mul_lt_mul_of_pos_left yz hc) C c1 c3

theorem Fi_scale {c : ℝ} (hc : 0 < c) (p q t : ℝ) : Fi (c ^ 2 * p) (c ^ 4 * q) (c * t) = c⁻¹ * Fi p q t := by
  unfold Fi
  have h := Measure.integral_comp_mul_left (fun v => Real.cosh (t * v) * ex p q v) c
  rw [abs_of_pos (inv_pos.2 hc), smul_eq_mul] at h
  rw [← h]; refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only []; unfold ex; congr 2 <;> ring

theorem rho_hump {q q' κ m p : ℝ} (hq : 0 < q) (hm : me (2 * q) (2 * p) ≤ m) (h : q' ≤ q / 8 - 9 * q ^ 2 * m ^ 2) (r : ℝ) :
    HumpOn (rho κ p q) (ex r q') := by
  have lc := log_concave (q := 2 * q) (by positivity) hm
  refine hump_of_concave (g := fun w => (Real.log (mo (ex (2 * p + 3 * q * w) (2 * q)) 0) - m ^ 2 * (2 * p + 3 * q * w - 2 * p) ^ 2)
    + ((κ / 2 - p / 2 + r) * w - (q / 8 - 9 * q ^ 2 * m ^ 2 - q') * w ^ 2)) ?_ (ex_pos r q') fun v _ => ?_
  · refine ConcaveOn.add ⟨convex_Ici 0, fun x hx y hy a b a0 b0 ab => ?_⟩ ⟨convex_Ici 0, fun x hx y hy a b a0 b0 ab => ?_⟩
    · have hx : 0 ≤ x := hx
      have hy : 0 ≤ y := hy
      have := lc.2 (show 2 * p + 3 * q * x ∈ Ici (2 * p) by rw [mem_Ici]; nlinarith) (show 2 * p + 3 * q * y ∈ Ici (2 * p) by rw [mem_Ici]; nlinarith) a0 b0 ab
      simp only [smul_eq_mul] at this ⊢
      have e : a * (2 * p + 3 * q * x) + b * (2 * p + 3 * q * y) = 2 * p + 3 * q * (a * x + b * y) := by
        linear_combination (2 * p) * ab
      rw [e] at this; exact this
    · simp only [smul_eq_mul]
      have c0 : 0 ≤ q / 8 - 9 * q ^ 2 * m ^ 2 - q' := by linarith
      have b1 : b = 1 - a := by linarith
      have : a * ((κ / 2 - p / 2 + r) * x - (q / 8 - 9 * q ^ 2 * m ^ 2 - q') * x ^ 2)
          + b * ((κ / 2 - p / 2 + r) * y - (q / 8 - 9 * q ^ 2 * m ^ 2 - q') * y ^ 2)
          = (κ / 2 - p / 2 + r) * (a * x + b * y) - (q / 8 - 9 * q ^ 2 * m ^ 2 - q') * (a * x + b * y) ^ 2
            - (q / 8 - 9 * q ^ 2 * m ^ 2 - q') * (a * b * (x - y) ^ 2) := by rw [b1]; ring
      rw [this]
      have : 0 ≤ (q / 8 - 9 * q ^ 2 * m ^ 2 - q') * (a * b * (x - y) ^ 2) := by positivity
      linarith
  · have p0 := mo_pos (q := 2 * q) (by positivity) (2 * p + 3 * q * v ^ 2) 0
    unfold rho rho0
    nth_rewrite 1 [← Real.exp_log p0]
    unfold ex at p0 ⊢
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem Nx_Fi_hump {q q' κ m p : ℝ} (hq : 0 < q) (hq' : 0 < q') (hκ : 0 < κ) (hm : me (2 * q) (2 * p) ≤ m)
    (h : κ ^ 2 * q' ≤ q / 8 - 9 * q ^ 2 * m ^ 2) (p' : ℝ) : HumpOn (Nx κ (Fi p q)) (Fi p' q') := by
  have s0 : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  have s2 : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
  have s4 : Real.sqrt κ ^ 4 = κ ^ 2 := by rw [show Real.sqrt κ ^ 4 = (Real.sqrt κ ^ 2) ^ 2 by ring, s2]
  have h1 := (rho_hump (κ := κ) hq hm h (κ * p')).smooth (rho_dens hq κ p) (ex_dens (by positivity) _)
  have h2 := HumpOn.stretch h1 s0
  intro x y z x0 xy yz C c1 c3
  have e : ∀ t, Nx κ (Fi p q) t = ∫ v, Real.cosh (Real.sqrt κ * t * v) * rho κ p q v := Nx_Fi hq hκ p
  have e2 : ∀ t, (∫ v, Real.cosh (Real.sqrt κ * t * v) * ex (κ * p') (κ ^ 2 * q') v) = (Real.sqrt κ)⁻¹ * Fi p' q' t := by
    intro t; have := Fi_scale s0 p' q' t; rw [s2, s4] at this; exact this
  have t := h2 x0 xy yz (C * Real.sqrt κ)
  simp only [e2, ← e] at t
  have f : ∀ u, C * Real.sqrt κ * ((Real.sqrt κ)⁻¹ * u) = C * u := fun u => by field_simp
  rw [f, f, f] at t
  exact t c1 c3

end Dyson.Phi

end

/-! ## 55. The strength grows -/

section

open MeasureTheory Filter Topology Set
open Dyson.Ord

namespace Dyson.Phi

theorem gaussV {r : ℝ} (hr : 0 < r) : ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, ∫ v : ℝ, Real.cosh (t * v) * Real.exp (-(r * v ^ 2)) = c * Real.exp (t ^ 2 / (4 * r)) := by
  have s0 : 0 < Real.sqrt (2 * r) := Real.sqrt_pos.2 (by positivity)
  have s2 : Real.sqrt (2 * r) ^ 2 = 2 * r := Real.sq_sqrt (by positivity)
  refine ⟨(Real.sqrt (2 * r))⁻¹ * Real.sqrt (2 * Real.pi), by positivity, fun t => ?_⟩
  have h := Measure.integral_comp_mul_left (fun v : ℝ => Real.cosh (t / Real.sqrt (2 * r) * v) * (Real.exp (-v ^ 2 / 2) * Real.cosh (0 * v))) (Real.sqrt (2 * r))
  rw [(gauss (t / Real.sqrt (2 * r)) 0).2, abs_of_pos (inv_pos.2 s0), smul_eq_mul] at h
  have e : (fun v : ℝ => Real.cosh (t * v) * Real.exp (-(r * v ^ 2)))
      = fun v => Real.cosh (t / Real.sqrt (2 * r) * (Real.sqrt (2 * r) * v)) * (Real.exp (-(Real.sqrt (2 * r) * v) ^ 2 / 2) * Real.cosh (0 * (Real.sqrt (2 * r) * v))) := by
    funext v
    rw [show t / Real.sqrt (2 * r) * (Real.sqrt (2 * r) * v) = t * v by field_simp, mul_pow, s2, zero_mul, Real.cosh_zero, mul_one]
    congr 2; ring
  rw [e, h]
  have : (t / Real.sqrt (2 * r)) ^ 2 / 2 = t ^ 2 / (4 * r) := by rw [div_pow, s2]; field_simp; ring
  rw [this, mul_zero, Real.cosh_zero]; norm_num; ring

theorem gauss_dens {r : ℝ} (hr : 0 < r) : Dens fun v : ℝ => Real.exp (-(r * v ^ 2)) where
  cont := by fun_prop
  pos _ := Real.exp_pos _
  even v := by simp only [sq_abs]
  int t := gaussI t hr

/-- a law that is narrower than a Gaussian law: its exponential moments grow slowly -/
theorem slow {A : ℝ → ℝ} (dA : Dens A) {r : ℝ} (hr : 0 < r) (h : RiseOn (fun v => Real.exp (-(r * v ^ 2))) A) {x z : ℝ} (x0 : 0 < x)
    (xz : x ≤ z) : (∫ v, Real.cosh (z * v) * A v) ≤ Real.exp (z ^ 2 / (4 * r)) * ∫ v, Real.cosh (x * v) * A v := by
  have s := h.smooth (gauss_dens hr) dA x0 xz
  obtain ⟨c, c0, hc⟩ := gaussV hr
  simp only [hc] at s
  have pz := dA.cosh_pos z; have px := dA.cosh_pos x
  have e1 : 1 ≤ Real.exp (x ^ 2 / (4 * r)) := Real.one_le_exp (by positivity)
  have : c * (∫ v, Real.cosh (z * v) * A v) ≤ c * (Real.exp (z ^ 2 / (4 * r)) * ∫ v, Real.cosh (x * v) * A v) := by
    calc _ ≤ c * Real.exp (x ^ 2 / (4 * r)) * ∫ v, Real.cosh (z * v) * A v := by
          rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ c0.le; nlinarith
      _ ≤ _ := s
      _ = _ := by ring
  exact le_of_mul_le_mul_left this c0

theorem cosh_low (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have h := sum_le_hasSum (Finset.range 2) (fun l _ => by rw [pow_mul]; positivity) (Real.hasSum_cosh x)
  simp [Finset.sum_range_succ, Nat.factorial] at h; linarith

/-- exponential moments are continuous -/
theorem cont_tr {A : ℝ → ℝ} (dA : Dens A) : Continuous fun t => ∫ v, Real.cosh (t * v) * A v := by
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  refine continuousAt_of_dominated (bound := fun v => Real.cosh ((|t₀| + 1) * v) * A v)
    (Eventually.of_forall fun t => ((by fun_prop : Continuous fun v : ℝ => Real.cosh (t * v)).mul dA.cont).aestronglyMeasurable)
    ?_ (dA.int _) (Eventually.of_forall fun v => by fun_prop)
  filter_upwards [Metric.ball_mem_nhds t₀ one_pos] with t ht
  refine Eventually.of_forall fun v => ?_
  rw [Metric.mem_ball, Real.dist_eq] at ht
  have c := (Real.cosh_pos (t * v)).le
  rw [Real.norm_of_nonneg (mul_nonneg c (dA.pos v).le)]
  refine mul_le_mul_of_nonneg_right (Real.cosh_le_cosh.2 ?_) (dA.pos v).le
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ |t₀| + 1)]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg v)
  have := abs_sub_abs_le_abs_sub t t₀; linarith

theorem Nx_cont {κ : ℝ} {P : ℝ → ℝ} (dP : Dens (db κ P)) : Continuous (Nx κ P) := by
  unfold Nx
  exact (cont_tr dP).div (by fun_prop) fun t => (fac_pos t).ne'

theorem small_exp (z : ℝ) {r : ℝ} (hr : 1 < r) (p₁ : ℝ) : ∃ p, p₁ ≤ p ∧ 0 < p ∧ Real.exp (z ^ 2 / (4 * p)) ≤ r := by
  have l : 0 < Real.log r := Real.log_pos hr
  refine ⟨max (max p₁ 1) (z ^ 2 / (4 * Real.log r)), (le_max_left _ _).trans (le_max_left _ _),
    lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_left _ _)), ?_⟩
  set p := max (max p₁ 1) (z ^ 2 / (4 * Real.log r))
  have p0 : 0 < p := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_left _ _))
  rw [← Real.le_log_iff_exp_le (by linarith), div_le_iff₀ (by positivity)]
  have : z ^ 2 / (4 * Real.log r) ≤ p := le_max_right _ _
  rw [div_le_iff₀ (by positivity)] at this; linarith

section family
variable {q : ℝ} (hq : 0 < q)
include hq

theorem Fi_slow (p₁ x z : ℝ) (x0 : 0 < x) (xz : x < z) (r : ℝ) (hr : 1 < r) : ∃ p, p₁ ≤ p ∧ Fi p q z ≤ r * Fi p q x := by
  obtain ⟨p, h1, p0, h2⟩ := small_exp z hr p₁
  refine ⟨p, h1, ?_⟩
  have := slow (ex_dens hq p) p0 (rise_of_mono (g := fun w => q * w ^ 2) ?_ (ex_pos p q) fun v _ => ?_) x0 xz.le
  · exact this.trans (mul_le_mul_of_nonneg_right h2 (Fi_pos hq p x).le)
  · intro a ha b _ ab
    have ha : 0 ≤ a := ha
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha ab 2) hq.le
  · unfold ex; rw [← Real.exp_add]; congr 1; ring

theorem Fi_contp (t p₁ : ℝ) : ContinuousOn (fun p => Fi p q t) (Ici p₁) := by
  refine continuousOn_of_dominated (bound := fun v => Real.cosh (t * v) * ex p₁ q v)
    (fun p _ => ((by fun_prop : Continuous fun v : ℝ => Real.cosh (t * v)).mul (ex_cont p q)).aestronglyMeasurable)
    (fun p hp => Eventually.of_forall fun v => ?_) ((ex_dens hq p₁).int t) (Eventually.of_forall fun v => ?_)
  · have c := (Real.cosh_pos (t * v)).le
    rw [Real.norm_of_nonneg (mul_nonneg c (ex_pos p q v).le)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) c
    have hp : p₁ ≤ p := hp
    nlinarith [sq_nonneg v]
  · unfold ex; fun_prop

theorem Fi_le (p : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ t, Fi p q t ≤ C * Real.exp (t ^ 2 / 4) := by
  obtain ⟨c, c0, hc⟩ := gaussV one_pos
  refine ⟨Real.exp ((1 - p) ^ 2 / (4 * q)) * c, by positivity, fun t => ?_⟩
  have := hc t; rw [mul_one] at this
  rw [mul_assoc, ← this, ← integral_const_mul]
  refine integral_mono ((ex_dens hq p).int t) ((gaussI t one_pos).const_mul _) fun v => ?_
  have c1 := (Real.cosh_pos (t * v)).le
  calc _ ≤ Real.cosh (t * v) * (Real.exp ((1 - p) ^ 2 / (4 * q)) * Real.exp (-(1 * v ^ 2))) := mul_le_mul_of_nonneg_left (ex_le hq p 1 v) c1
    _ = _ := by ring

theorem Fi_cont (p : ℝ) : Continuous (Fi p q) := cont_tr (ex_dens hq p)

omit hq in
theorem Fi_even (p t : ℝ) : Fi p q |t| = Fi p q t := by
  unfold Fi; congr 1; funext v
  rw [← Real.cosh_abs, abs_mul, abs_abs, ← abs_mul, Real.cosh_abs]

theorem db_Fi_dens {κ : ℝ} (hκ : 0 < κ) (hκ3 : κ ≤ 1 / 2) (p : ℝ) : Dens (db κ (Fi p q)) where
  cont := by unfold db; have := Fi_cont hq p; fun_prop
  pos v := mul_pos (Real.exp_pos _) (pow_pos (Fi_pos hq p _) 2)
  even v := by
    unfold db; rw [sq_abs, ← Fi_even p (Real.sqrt κ * |v|), ← Fi_even p (Real.sqrt κ * v), abs_mul, abs_mul, abs_abs]
  int t := by
    obtain ⟨C, C0, hC⟩ := Fi_le hq p
    have c1 : Continuous (db κ (Fi p q)) := by unfold db; have := Fi_cont hq p; fun_prop
    refine Integrable.mono' ((gaussI t (r := 1 / 4) (by norm_num)).const_mul (C ^ 2))
      ((by fun_prop : Continuous fun v : ℝ => Real.cosh (t * v)).mul c1).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    have c := (Real.cosh_pos (t * v)).le
    have d : 0 ≤ db κ (Fi p q) v := (mul_pos (Real.exp_pos _) (pow_pos (Fi_pos hq p _) 2)).le
    rw [Real.norm_of_nonneg (mul_nonneg c d)]
    have h : db κ (Fi p q) v ≤ C ^ 2 * Real.exp (-(1 / 4 * v ^ 2)) := by
      unfold db
      calc _ ≤ Real.exp (-v ^ 2 / 2) * (C * Real.exp ((Real.sqrt κ * v) ^ 2 / 4)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Fi_pos hq p _).le (hC _) 2) (Real.exp_pos _).le
        _ = C ^ 2 * (Real.exp (-v ^ 2 / 2) * Real.exp (κ * v ^ 2 / 2)) := by
            rw [mul_pow, ← Real.exp_nat_mul, mul_pow, Real.sq_sqrt hκ.le,
              show ((2 : ℕ) : ℝ) * (κ * v ^ 2 / 4) = κ * v ^ 2 / 2 by push_cast; ring]; ring
        _ ≤ _ := by
            rw [← Real.exp_add]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
            nlinarith [sq_nonneg v]
    calc _ ≤ Real.cosh (t * v) * (C ^ 2 * Real.exp (-(1 / 4 * v ^ 2))) := mul_le_mul_of_nonneg_left h c
      _ = _ := by ring

/-! the same for the doubled law -/

theorem Nx_Fi_pos {κ : ℝ} (hκ : 0 < κ) (p t : ℝ) : 0 < Nx κ (Fi p q) t := by
  rw [Nx_Fi hq hκ]; exact (rho_dens hq κ p).cosh_pos _

theorem mo0_mono_log {p m : ℝ} (hm : me (2 * q) (2 * p) ≤ m) :
    MonotoneOn (fun w => 3 * q * m * w + Real.log (mo (ex (2 * p + 3 * q * w) (2 * q)) 0)) (Ici 0) := by
  have q2 : 0 < 2 * q := by positivity
  have d : ∀ w, HasDerivAt (fun w => 3 * q * m * w + Real.log (mo (ex (2 * p + 3 * q * w) (2 * q)) 0))
      (3 * q * m - 3 * q * me (2 * q) (2 * p + 3 * q * w)) w := by
    intro w
    have h1 : HasDerivAt (fun w : ℝ => 2 * p + 3 * q * w) (3 * q) w := by
      refine HasDerivAt.congr_deriv (((hasDerivAt_id w).const_mul (3 * q)).const_add (2 * p)) (by ring)
    have h2 := ((mo_deriv q2 0 (2 * p + 3 * q * w)).log (mo_pos q2 _ 0).ne').comp w h1
    refine HasDerivAt.congr_deriv (((hasDerivAt_id w).const_mul (3 * q * m)).add h2) ?_
    unfold me; simp; ring
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun w _ => (d w).continuousAt.continuousWithinAt)
    (fun w _ => (d w).differentiableAt.differentiableWithinAt) fun w hw => ?_
  rw [interior_Ici] at hw
  have hw : 0 < w := hw
  rw [(d w).deriv]
  have := (me_anti q2 (show 2 * p ≤ 2 * p + 3 * q * w by have := mul_pos hq hw; linarith)).trans hm
  nlinarith

/-- a lower bound for the mean square of the doubled law -/
theorem rho_mean {κ p m Y : ℝ} (hm : me (2 * q) (2 * p) ≤ m) (Y0 : 0 < Y)
    (h : (p - κ + 6 * q * m) * Y + 3 / 2 * q * Y ^ 2 < 1) : Y * mo (rho κ p q) 0 < mo (rho κ p q) 1 := by
  have q8 : 0 < q / 8 := by positivity
  have r := RiseOn.moments (rho_dens hq κ p) (ex_dens q8 ((p - κ) / 2 + 3 * q * m))
    (rise_of_mono (mo0_mono_log hq hm) (ex_pos _ _) fun v _ => by
      have p0 := mo_pos (q := 2 * q) (by positivity) (2 * p + 3 * q * v ^ 2) 0
      unfold rho rho0
      nth_rewrite 1 [← Real.exp_log p0]
      unfold ex at p0 ⊢
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring) (zero_le_one)
  have e0 := mo_pos q8 ((p - κ) / 2 + 3 * q * m) 0
  have r0 := (rho_dens hq κ p).mo_pos 0
  set y := me (q / 8) ((p - κ) / 2 + 3 * q * m) with hy
  have y0 : 0 < y := me_pos q8 _
  have l := me_low q8 ((p - κ) / 2 + 3 * q * m)
  rw [← hy] at l
  have Yy : Y < y := by
    by_contra! hc
    have : y * ((p - κ + 6 * q * m) + 3 / 2 * q * y) ≤ (p - κ + 6 * q * m) * Y + 3 / 2 * q * Y ^ 2 ∨ y * ((p - κ + 6 * q * m) + 3 / 2 * q * y) ≤ 0 := by
      rcases le_or_gt ((p - κ + 6 * q * m) + 3 / 2 * q * y) 0 with g | g
      · right; nlinarith
      · left
        have g2 : (p - κ + 6 * q * m) + 3 / 2 * q * y ≤ (p - κ + 6 * q * m) + 3 / 2 * q * Y := by nlinarith
        nlinarith [mul_le_mul hc g2 g.le Y0.le]
    rcases this with t | t <;> nlinarith
  have : mo (rho κ p q) 0 * y ≤ mo (rho κ p q) 1 := by
    rw [hy]; unfold me; rw [← mul_div_assoc, div_le_iff₀ e0]; exact r
  nlinarith

theorem Nx_slow {κ : ℝ} (hκ : 0 < κ) (p₁ x z : ℝ) (x0 : 0 < x) (xz : x < z) (r : ℝ) (hr : 1 < r) :
    ∃ p, p₁ ≤ p ∧ Nx κ (Fi p q) z ≤ r * Nx κ (Fi p q) x := by
  obtain ⟨c, h1, c0, h2⟩ := small_exp (Real.sqrt κ * z) hr ((p₁ - κ) / 2)
  have s0 : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  refine ⟨2 * c + κ, by linarith, ?_⟩
  rw [Nx_Fi hq hκ, Nx_Fi hq hκ]
  have q2 : 0 < 2 * q := by positivity
  have := slow (rho_dens hq κ (2 * c + κ)) c0 ?_ (mul_pos s0 x0) (mul_le_mul_of_nonneg_left xz.le s0.le)
  · exact this.trans (mul_le_mul_of_nonneg_right h2 ((rho_dens hq κ _).cosh_pos _).le)
  · intro a b a0 ab
    have b0 := a0.trans_le ab
    have m := mo_anti q2 0 (show 2 * (2 * c + κ) + 3 * q * a ^ 2 ≤ 2 * (2 * c + κ) + 3 * q * b ^ 2 by
      have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ a0.le ab 2
      nlinarith)
    have m1 := (mo_pos q2 (2 * (2 * c + κ) + 3 * q * a ^ 2) 0).le
    have m2 := (mo_pos q2 (2 * (2 * c + κ) + 3 * q * b ^ 2) 0).le
    unfold rho rho0
    have ab4 : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ a0.le ab 4
    have e1 : Real.exp (-(c * a ^ 2)) * (Real.exp (κ * b ^ 2 / 2) * Real.exp (-((2 * c + κ) * b ^ 2 / 2 + q * b ^ 4 / 8)))
        ≤ Real.exp (-(c * b ^ 2)) * (Real.exp (κ * a ^ 2 / 2) * Real.exp (-((2 * c + κ) * a ^ 2 / 2 + q * a ^ 4 / 8))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.2 ?_; nlinarith
    calc _ = Real.exp (-(c * a ^ 2)) * (Real.exp (κ * b ^ 2 / 2) * Real.exp (-((2 * c + κ) * b ^ 2 / 2 + q * b ^ 4 / 8)))
          * mo (ex (2 * (2 * c + κ) + 3 * q * b ^ 2) (2 * q)) 0 := by ring
      _ ≤ Real.exp (-(c * b ^ 2)) * (Real.exp (κ * a ^ 2 / 2) * Real.exp (-((2 * c + κ) * a ^ 2 / 2 + q * a ^ 4 / 8)))
          * mo (ex (2 * (2 * c + κ) + 3 * q * a ^ 2) (2 * q)) 0 := mul_le_mul e1 m m2 (by positivity)
      _ = _ := by ring

theorem Nx_contp {κ : ℝ} (hκ : 0 < κ) (t p₁ : ℝ) : ContinuousOn (fun p => Nx κ (Fi p q) t) (Ici p₁) := by
  have q2 : 0 < 2 * q := by positivity
  have cm : Continuous fun p => mo (ex p (2 * q)) 0 := continuous_iff_continuousAt.2 fun p => (mo_deriv q2 0 p).continuousAt
  simp only [Nx_Fi hq hκ]
  refine continuousOn_of_dominated (bound := fun s => Real.cosh (Real.sqrt κ * t * s) * rho κ p₁ q s)
    (fun p _ => ((by fun_prop : Continuous fun v : ℝ => Real.cosh (Real.sqrt κ * t * v)).mul (rho_dens hq κ p).cont).aestronglyMeasurable)
    (fun p hp => Eventually.of_forall fun s => ?_) ((rho_dens hq κ p₁).int _) (Eventually.of_forall fun s => ?_)
  · have c := (Real.cosh_pos (Real.sqrt κ * t * s)).le
    rw [Real.norm_of_nonneg (mul_nonneg c ((rho_dens hq κ p).pos s).le)]
    refine mul_le_mul_of_nonneg_left ?_ c
    have hp : p₁ ≤ p := hp
    unfold rho rho0
    refine mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.2 ?_) (mo_anti q2 0 (by linarith)) (mo_pos q2 _ 0).le (Real.exp_pos _).le) (Real.exp_pos _).le
    nlinarith [sq_nonneg s]
  · unfold rho rho0
    have := cm.comp (by fun_prop : Continuous fun p : ℝ => 2 * p + 3 * q * s ^ 2)
    exact (((by fun_prop : Continuous fun p : ℝ => Real.exp (κ * s ^ 2 / 2)).mul
      ((by fun_prop : Continuous fun p : ℝ => Real.exp (-(p * s ^ 2 / 2 + q * s ^ 4 / 8))).mul this)).const_mul _).continuousOn

end family

/-- **The strength grows.** If a magnet is narrower than all `φ ^ 4` laws of strength `q`, and its mean square after the next doubling
is at most `V`, then after this doubling it is narrower than all `φ ^ 4` laws of strength `q'`. -/
theorem grow {κ q q' V m p₁ : ℝ} (hκ : 0 < κ) (hκ3 : κ ≤ 1 / 2) (hq : 0 < q) (hq' : 0 < q') (V0 : 0 < V) (m0 : 0 < m) (hp : 0 < p₁)
    (n1 : 1 ≤ 4 * p₁ * m + 8 * q * m ^ 2) (n2 : (p₁ - κ + 6 * q * m) * (V / κ) + 3 / 2 * q * (V / κ) ^ 2 < 1)
    (n3 : κ ^ 2 * q' ≤ q / 8 - 9 * q ^ 2 * m ^ 2) {P : ℝ → ℝ} (P0 : ∀ t, 0 < P t) (dP : Dens (db κ P)) (hP : ∀ p, HumpOn P (Fi p q))
    (mono : ∀ x z, 0 < x → x < z → Nx κ P x < Nx κ P z)
    (near : ∃ K, 0 ≤ K ∧ ∀ t, t ^ 2 ≤ 1 → Nx κ P t ≤ Nx κ P 0 * (1 + V / 2 * t ^ 2) + K * t ^ 4) (p' : ℝ) :
    HumpOn (Nx κ P) (Fi p' q') := by
  have q2 : 0 < 2 * q := by positivity
  have NP : ∀ t, 0 < Nx κ P t := fun t => div_pos (dP.cosh_pos t) (fac_pos t)
  have hm : me (2 * q) (2 * p₁) ≤ m := by
    by_contra! hc
    have u := me_up q2 (2 * p₁)
    have : m ^ 2 < me (2 * q) (2 * p₁) ^ 2 := pow_lt_pow_left₀ hc m0.le two_ne_zero
    nlinarith
  have step : ∀ p, HumpOn (Nx κ P) (Nx κ (Fi p q)) := fun p => Nx_hump hκ P0 (Fi_pos hq p) dP (db_Fi_dens hq hκ hκ3 p) (hP p)
  refine trans_hump (B := fun p => Nx κ (Fi p q)) (p₁ := p₁) NP mono (fun p _ t => Nx_Fi_pos hq hκ p t) (fun t => Nx_contp hq hκ t p₁)
    (Nx_slow hq hκ p₁) (fun p _ => step p) ?_ fun p h => Nx_Fi_hump hq hq' hκ ((me_anti q2 (by linarith)).trans hm) n3 p'
  -- the mean square decides which one is colder
  obtain ⟨K, K0, hK⟩ := near
  have dr := rho_dens hq κ p₁
  have mean := rho_mean hq hm (div_pos V0 hκ) n2
  have r0 := dr.mo_pos 0; have r1 := dr.mo_pos 1
  have B0 : Nx κ (Fi p₁ q) 0 = mo (rho κ p₁ q) 0 := by rw [Nx_Fi hq hκ]; unfold mo; simp
  have Bl : ∀ t, mo (rho κ p₁ q) 0 + κ * t ^ 2 / 2 * mo (rho κ p₁ q) 1 ≤ Nx κ (Fi p₁ q) t := by
    intro t
    rw [Nx_Fi hq hκ]; unfold mo
    rw [← integral_const_mul, ← integral_add (dr.int_mo 0) ((dr.int_mo 1).const_mul _)]
    refine integral_mono ((dr.int_mo 0).add ((dr.int_mo 1).const_mul _)) (dr.int _) fun s => ?_
    have c := cosh_low (Real.sqrt κ * t * s)
    have : (Real.sqrt κ * t * s) ^ 2 = κ * t ^ 2 * s ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hκ.le]
    rw [this] at c
    have := mul_le_mul_of_nonneg_right c (dr.pos s).le
    simp only [mul_zero, pow_zero, one_mul, mul_one]
    refine le_trans (le_of_eq ?_) this; ring
  have cB : ContinuousAt (Nx κ (Fi p₁ q)) 0 := (Nx_cont (db_Fi_dens hq hκ hκ3 p₁)).continuousAt
  set D := κ * mo (rho κ p₁ q) 1 - V * mo (rho κ p₁ q) 0 with hD
  have D0 : 0 < D := by
    have := mul_lt_mul_of_pos_left mean hκ
    rw [← mul_assoc, mul_div_cancel₀ _ hκ.ne'] at this; linarith
  have N0 := NP 0
  set K' := K * mo (rho κ p₁ q) 0 with hK'
  have K0' : 0 ≤ K' := mul_nonneg K0 r0.le
  have e0 : 0 < Nx κ P 0 * D / (2 * (K' + 1)) := by positivity
  refine rise_gen (Nx_Fi_pos hq hκ p₁) (Nx_cont dP).continuousAt cB (step p₁) (t₀ := min 1 (Real.sqrt (Nx κ P 0 * D / (2 * (K' + 1)))))
    (lt_min one_pos (Real.sqrt_pos.2 e0)) fun t t0 ht => ?_
  have t1 : t ^ 2 ≤ 1 := by have := (ht.trans_le (min_le_left _ _)).le; nlinarith
  have t2 : t ^ 2 < Nx κ P 0 * D / (2 * (K' + 1)) := by
    rw [← Real.lt_sqrt t0.le]; exact ht.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at t2
  have a := hK t t1; have b := Bl t
  rw [B0]
  have tp : 0 < t ^ 2 := by positivity
  calc Nx κ P t * mo (rho κ p₁ q) 0 ≤ (Nx κ P 0 * (1 + V / 2 * t ^ 2) + K * t ^ 4) * mo (rho κ p₁ q) 0 := mul_le_mul_of_nonneg_right a r0.le
    _ < (mo (rho κ p₁ q) 0 + κ * t ^ 2 / 2 * mo (rho κ p₁ q) 1) * Nx κ P 0 := by
        have : (mo (rho κ p₁ q) 0 + κ * t ^ 2 / 2 * mo (rho κ p₁ q) 1) * Nx κ P 0 - (Nx κ P 0 * (1 + V / 2 * t ^ 2) + K * t ^ 4) * mo (rho κ p₁ q) 0
            = t ^ 2 / 2 * (Nx κ P 0 * D - 2 * K' * t ^ 2) := by rw [hD, hK']; ring
        have h3 : 0 < Nx κ P 0 * D - 2 * K' * t ^ 2 := by nlinarith
        have : 0 < t ^ 2 / 2 * (Nx κ P 0 * D - 2 * K' * t ^ 2) := by positivity
        linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right b N0.le

end Dyson.Phi

end

/-! ## 56. General atoms as limits of finite lists -/

section

/-!

An atom is described by its even moments `m l`. It must be a limit of finite symmetric lists of real numbers, with all exponential
moments of the square bounded. All laws with a density `exp (-v (s ^ 2))`, for example the `φ ^ 4` atoms, and all bounded laws are of
this kind. This file transfers the facts about finite lists to all such atoms.
-/

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson.G
open Num (σ hσ κ_le)

/-- An atom: a limit of finite symmetric lists. -/
structure Law where
  k : ℕ → ℕ
  kp : ∀ R, 0 < k R
  a : ∀ R, Fin (k R) → ℝ
  τ : ∀ R, Fin (k R) ≃ Fin (k R)
  sym : ∀ R i, a R (τ R i) = -a R i
  m : ℕ → ℝ
  lim : ∀ l, Tendsto (fun R => (∑ i, (a R i ^ 2) ^ l) / k R) atTop (𝓝 (m l))
  bd : ∀ s : ℝ, ∃ B, ∀ R, (∑ i, Real.exp (s * a R i ^ 2)) / k R ≤ B
  m1 : 0 < m 1

variable (a : Law)

/-- the sequence of one atom at the inverse temperature `β ≥ 0` -/
noncomputable def hz (β : ℝ) (l : ℕ) : ℝ := (|β| / 2) ^ l * a.m l / l !

/-- the sequence after `n` doublings -/
noncomputable def hh (κ : ℝ) (a : Law) (β : ℝ) : ℕ → ℕ → ℝ
  | 0 => hz a β
  | n + 1 => step κ (hh κ a β n)

theorem Law.m0 : a.m 0 = 1 := by
  refine tendsto_nhds_unique (a.lim 0) ((tendsto_const_nhds (x := (1 : ℝ))).congr fun R => ?_)
  have := a.kp R
  have h : (a.k R : ℝ) ≠ 0 := by positivity
  simp [h]

theorem Law.nonneg (l : ℕ) : 0 ≤ a.m l :=
  ge_of_tendsto' (a.lim l) fun R => div_nonneg (sum_nonneg fun i _ => by positivity) (Nat.cast_nonneg _)

/-- the finite list with the number `R` -/
noncomputable abbrev ap (κ : ℝ) (a : Law) (R : ℕ) (β : ℝ) (n : ℕ) : ℕ → ℝ := Dyson.hh κ (a.a R) |β| n

instance (R : ℕ) : Nonempty (Fin (a.k R)) := ⟨⟨0, a.kp R⟩⟩

theorem ap_start (κ : ℝ) (R : ℕ) (β : ℝ) (l : ℕ) :
    ap κ a R β 0 l = (|β| / 2) ^ l * ((∑ i, (a.a R i ^ 2) ^ l) / a.k R) / l ! := by
  have m : ∀ l, mom κ (a.a R) |β| 0 l = (|β| / 2) ^ l / l ! * ∑ i, (a.a R i ^ 2) ^ l := by
    intro l
    rw [mom_eq]
    change (|β| * κ ^ 0 / 2) ^ l / l ! * ∑ x : Fin (a.k R), Real.exp (|β| * 0) * a.a R x ^ (2 * l) = _
    simp only [pow_zero, mul_one, mul_zero, Real.exp_zero, one_mul, pow_mul]
  change 1 / mom κ (a.a R) |β| 0 0 * mom κ (a.a R) |β| 0 l = _
  rw [m, m]
  have := a.kp R
  have h : (a.k R : ℝ) ≠ 0 := by positivity
  simp; field_simp

/-! ### The doubling and limits -/

theorem step_apply {κ : ℝ} (f : ℕ → ℝ) (m : ℕ) : step κ f m = Q κ f f m / Q κ f f 0 := by
  change 1 / Q κ f f 0 * Q κ f f m = _; ring

theorem step_nonneg {κ : ℝ} (hκ : 0 < κ) {f : ℕ → ℝ} (fp : ∀ l, 0 ≤ f l) (m : ℕ) : 0 ≤ step κ f m := by
  have q : ∀ m, 0 ≤ Q κ f f m := fun m => tsum_nonneg fun z => mul_nonneg (S_nonneg hκ.le _ _ _) (mul_nonneg (fp _) (fp _))
  rw [step_apply]; exact div_nonneg (q _) (q _)

theorem pw0 {s : ℝ} (hs : 0 < s) (l : ℕ) : 0 < pw s l := by unfold pw; positivity

/-- a coordinatewise limit of sequences of bounded size has at most this size -/
theorem lim_good {s : ℝ} (hs : 0 < s) {F : ℕ → ℕ → ℝ} {f : ℕ → ℝ} {B : ℝ} (gF : ∀ R, Gd (pw s) (F R)) (hB : ∀ R, nr (pw s) (F R) ≤ B)
    (hf : ∀ l, Tendsto (fun R => F R l) atTop (𝓝 (f l))) : Gd (pw s) f ∧ nr (pw s) f ≤ B := by
  have h : ∀ t : Finset ℕ, ∑ l ∈ t, pw s l * |f l| ≤ B := fun t => by
    refine le_of_tendsto' (tendsto_finsetSum t fun l _ => ((hf l).abs.const_mul (pw s l))) fun R => ?_
    exact ((gF R).sum_le_tsum t fun l _ => mul_nonneg (pw0 hs l).le (abs_nonneg _)).trans (hB R)
  have n : ∀ l, 0 ≤ pw s l * |f l| := fun l => mul_nonneg (pw0 hs l).le (abs_nonneg _)
  exact ⟨summable_of_sum_le n h, Real.tsum_le_of_sum_le n h⟩

/-- sizes converge, if a larger size stays bounded -/
theorem lim_size {s s' : ℝ} (hs : 0 < s) (hss : s < s') {F : ℕ → ℕ → ℝ} {f : ℕ → ℝ} {B : ℝ} (gF : ∀ R, Gd (pw s') (F R))
    (hB : ∀ R, nr (pw s') (F R) ≤ B) (hf : ∀ l, Tendsto (fun R => F R l) atTop (𝓝 (f l))) :
    Tendsto (fun R => nr (pw s) (F R)) atTop (𝓝 (nr (pw s) f)) := by
  have hs' := hs.trans hss
  refine tendsto_tsum_of_dominated_convergence (bound := fun l => B * (s / s') ^ l)
    ((summable_geometric_of_lt_one (by positivity) (by rw [div_lt_one hs']; exact hss)).mul_left B)
    (fun l => (hf l).abs.const_mul _) (Eventually.of_forall fun R l => ?_)
  have c := (coord (pw0 hs') (gF R) l).trans (hB R)
  rw [Real.norm_of_nonneg (mul_nonneg (pw0 hs l).le (abs_nonneg _))]
  unfold pw at c ⊢
  rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
  have : 0 ≤ s ^ l := by positivity
  nlinarith

section
variable {κ : ℝ} [kf : Fact (0 < κ ∧ κ ^ 3 = 1 / 32)]

theorem k0 : 0 < κ := kf.out.1
theorem k3 : κ ≤ 0.315 := by have := κ_le kf.out.1 kf.out.2; linarith

theorem hs2 {s : ℝ} (h : 1.71 ≤ s) : 1 ≤ s ∧ 2 * (κ * (s + 1)) ≤ s := by
  have h3 := k3 (κ := κ); have h0 := k0 (κ := κ)
  exact ⟨by linarith, by nlinarith⟩

theorem Q0_ge {s : ℝ} (h : 1.71 ≤ s) {f : ℕ → ℝ} (f0 : f 0 = 1) (fp : ∀ l, 0 ≤ f l) (gf : Gd (pw s) f) : 1 ≤ Q κ f f 0 := by
  have h := ((Q_main (k0 (κ := κ)) (hs2 (κ := κ) h).1 (hs2 h).2 gf gf).1 0).le_tsum (0, 0) fun z _ =>
    mul_nonneg (S_nonneg k0.le _ _ _) (mul_nonneg (fp _) (fp _))
  refine le_trans (le_of_eq ?_) h
  simp [S_zero, A_zero, f0]

theorem step_size {s : ℝ} (h : 1.71 ≤ s) {f : ℕ → ℝ} (f0 : f 0 = 1) (fp : ∀ l, 0 ≤ f l) (gf : Gd (pw s) f) :
    Gd (pw s) (step κ f) ∧ nr (pw s) (step κ f) ≤ nr (pw s) f ^ 2 := by
  have q := Q_main (k0 (κ := κ)) (hs2 (κ := κ) h).1 (hs2 h).2 gf gf
  have q0 := Q0_ge (κ := κ) h f0 fp gf
  refine ⟨q.2.1.smul _, ?_⟩
  change nr (pw s) ((1 / Q κ f f 0) • Q κ f f) ≤ _
  rw [nr_smul, abs_of_nonneg (by positivity), sq]
  have n0 : 0 ≤ nr (pw s) (Q κ f f) := nr_nonneg (pw0 (by linarith))
  have : 1 / Q κ f f 0 ≤ 1 := by rw [div_le_one (by linarith)]; exact q0
  exact (mul_le_of_le_one_left n0 this).trans q.2.2

/-- the doubling is continuous for coordinatewise limits, if the size for the weight `2 ^ l` stays bounded -/
theorem Q_lim {F : ℕ → ℕ → ℝ} {f : ℕ → ℝ} {B : ℝ} (F0 : ∀ R l, 0 ≤ F R l)
    (gF : ∀ R, Gd (pw 2) (F R)) (hB : ∀ R, nr (pw 2) (F R) ≤ B) (hf : ∀ l, Tendsto (fun R => F R l) atTop (𝓝 (f l))) (m : ℕ) :
    Tendsto (fun R => Q κ (F R) (F R) m) atTop (𝓝 (Q κ f f m)) := by
  have hσ : (1 : ℝ) ≤ 1.72 := by norm_num
  have hs := (hs2 (κ := κ) (s := 1.72) (by norm_num)).2
  have p2 := fun l => pw0 (s := 2) two_pos l
  have B0 : 0 ≤ B := (nr_nonneg p2).trans (hB 0)
  have cF : ∀ R l, F R l ≤ B / 2 ^ l := fun R l => by
    have := (coord p2 (gF R) l).trans (hB R)
    rw [abs_of_nonneg (F0 R l)] at this
    rw [le_div_iff₀ (by positivity)]; unfold pw at this; linarith
  have g : Summable fun l : ℕ => (1.72 / 2 : ℝ) ^ l := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine tendsto_tsum_of_dominated_convergence (bound := fun z : ℕ × ℕ => B ^ 2 * ((1.72 / 2 : ℝ) ^ z.1 * (1.72 / 2 : ℝ) ^ z.2))
    ((g.mul_of_nonneg g (fun l => by positivity) (fun l => by positivity)).mul_left _) (fun z => ?_)
    (Eventually.of_forall fun R z => ?_)
  · exact ((hf z.1).mul (hf z.2)).const_mul _
  · have c := S_col (k0 (κ := κ)) hσ hs z.1 z.2 {m}
    rw [sum_singleton] at c
    have s0 := S_nonneg (k0 (κ := κ)).le m z.1 z.2
    have pm : 1 ≤ pw 1.72 m := one_le_pow₀ hσ
    have c' : S κ m z.1 z.2 ≤ 1.72 ^ z.1 * 1.72 ^ z.2 := by nlinarith
    rw [Real.norm_of_nonneg (mul_nonneg s0 (mul_nonneg (F0 _ _) (F0 _ _)))]
    calc _ ≤ (1.72 ^ z.1 * 1.72 ^ z.2) * ((B / 2 ^ z.1) * (B / 2 ^ z.2)) := by
          refine mul_le_mul c' (mul_le_mul (cF _ _) (cF _ _) (F0 _ _) (by positivity)) (mul_nonneg (F0 _ _) (F0 _ _)) (by positivity)
      _ = _ := by rw [div_pow, div_pow]; ring

/-- the start has a finite size for all weights, uniformly for the finite lists -/
theorem start_bound {s : ℝ} (hs : 0 ≤ s) (β : ℝ) : ∃ B, ∀ R, Gd (pw s) (ap κ a R β 0) ∧ nr (pw s) (ap κ a R β 0) ≤ B := by
  obtain ⟨B, hB⟩ := a.bd (s * |β| / 2)
  refine ⟨B, fun R => ?_⟩
  have kp : (0 : ℝ) < a.k R := by exact_mod_cast a.kp R
  have e : ∀ l, pw s l * |ap κ a R β 0 l| = (∑ i, (s * |β| / 2 * a.a R i ^ 2) ^ l / l !) / a.k R := by
    intro l
    have p : 0 ≤ ∑ i, (a.a R i ^ 2) ^ l := sum_nonneg fun i _ => by positivity
    rw [ap_start, abs_of_nonneg (by positivity)]
    unfold pw
    rw [show s ^ l * ((|β| / 2) ^ l * ((∑ i, (a.a R i ^ 2) ^ l) / a.k R) / l !)
      = (s ^ l * (|β| / 2) ^ l / l ! * ∑ i, (a.a R i ^ 2) ^ l) / a.k R by ring, mul_sum]
    congr 1; refine sum_congr rfl fun i _ => ?_
    rw [mul_pow, show s * |β| / 2 = s * (|β| / 2) by ring, mul_pow]; ring
  have H : HasSum (fun l => pw s l * |ap κ a R β 0 l|) ((∑ i, Real.exp (s * |β| / 2 * a.a R i ^ 2)) / a.k R) := by
    have := (hasSum_sum (s := (univ : Finset (Fin (a.k R)))) fun i _ => hasSum_exp (s * |β| / 2 * a.a R i ^ 2)).div_const (a.k R : ℝ)
    simp only [e]; exact this
  exact ⟨H.summable, H.tsum_eq.trans_le (hB R)⟩

theorem ap_nonneg (R : ℕ) (β : ℝ) (n l : ℕ) : 0 ≤ ap κ a R β n l := by
  change 0 ≤ 1 / mom κ (a.a R) |β| n 0 * mom κ (a.a R) |β| n l
  have := mom_zero_pos κ (a.a R) |β| n; have := mom_nonneg (k0 (κ := κ)).le (a.a R) (abs_nonneg β) n l; positivity

theorem ap_zero (R : ℕ) (β : ℝ) (n : ℕ) : ap κ a R β n 0 = 1 := by
  change 1 / mom κ (a.a R) |β| n 0 * mom κ (a.a R) |β| n 0 = 1
  have := mom_zero_pos κ (a.a R) |β| n; field_simp

theorem ap_succ (R : ℕ) (β : ℝ) (n : ℕ) : ap κ a R β (n + 1) = step κ (ap κ a R β n) :=
  Dyson.hh_succ k0 hσ (Num.hs kf.out.1 kf.out.2) (a.a R) (a.τ R) (a.sym R) (abs_nonneg β) n

/-- all sizes stay bounded -/
theorem ap_bound {s : ℝ} (h : 1.71 ≤ s) (β : ℝ) : ∀ n, ∃ B, ∀ R, Gd (pw s) (ap κ a R β n) ∧ nr (pw s) (ap κ a R β n) ≤ B
  | 0 => start_bound a (by linarith) β
  | n + 1 => by
      obtain ⟨B, hB⟩ := ap_bound h β n
      refine ⟨B ^ 2, fun R => ?_⟩
      have := step_size (κ := κ) h (ap_zero a R β n) (ap_nonneg a R β n) (hB R).1
      rw [ap_succ]
      exact ⟨this.1, this.2.trans (pow_le_pow_left₀ (nr_nonneg (pw0 (by linarith))) (hB R).2 2)⟩

/-- **The finite lists converge**, after any number of doublings. -/
theorem ap_lim (β : ℝ) : ∀ n l, Tendsto (fun R => ap κ a R β n l) atTop (𝓝 (hh κ a β n l))
  | 0, l => by
      simp only [ap_start]
      exact ((a.lim l).const_mul _).div_const _
  | n + 1, l => by
      obtain ⟨B, hB⟩ := ap_bound (κ := κ) a (s := 2) (by norm_num) β n
      have q := fun m => Q_lim (κ := κ) (ap_nonneg a · β n) (fun R => (hB R).1) (fun R => (hB R).2) (ap_lim β n) m
      have q1 : 1 ≤ Q κ (hh κ a β n) (hh κ a β n) 0 := ge_of_tendsto' (q 0) fun R =>
        Q0_ge (s := 2) (by norm_num) (ap_zero a R β n) (ap_nonneg a R β n) (hB R).1
      simp only [ap_succ, step_apply]
      change Tendsto _ _ (𝓝 (step κ (hh κ a β n) l))
      rw [step_apply]
      exact (q l).div (q 0) (by linarith)

theorem hh_nonneg (β : ℝ) (n l : ℕ) : 0 ≤ hh κ a β n l := ge_of_tendsto' (ap_lim a β n l) fun R => ap_nonneg a R β n l

theorem hh_zero (β : ℝ) (n : ℕ) : hh κ a β n 0 = 1 :=
  tendsto_nhds_unique (ap_lim a β n 0) (by simp only [ap_zero]; exact tendsto_const_nhds)

theorem hh_good {s : ℝ} (h : 1.71 ≤ s) (β : ℝ) (n : ℕ) : Gd (pw s) (hh κ a β n) := by
  obtain ⟨B, hB⟩ := ap_bound (κ := κ) a h β n
  exact (lim_good (by linarith) (fun R => (hB R).1) (fun R => (hB R).2) (ap_lim a β n)).1

theorem hh_succ (β : ℝ) (n : ℕ) : hh κ a β (n + 1) = step κ (hh κ a β n) := rfl

/-- colder magnets have larger moments -/
theorem hh_mono {β β' : ℝ} (hβ : 0 ≤ β) (hb : β ≤ β') (n l : ℕ) : hh κ a β n l ≤ hh κ a β' n l :=
  le_of_tendsto_of_tendsto' (ap_lim a β n l) (ap_lim a β' n l) fun R => by
    unfold ap; rw [abs_of_nonneg hβ, abs_of_nonneg (hβ.trans hb)]
    exact Num.hh_mono k0 (a.a R) (a.τ R) (a.sym R) hβ hb n l

theorem hh_ratio {lo hi : ℝ} (h1 : 0 < lo) (h2 : lo ≤ hi) (n : ℕ) : hi * hh κ a lo n 1 ≤ lo * hh κ a hi n 1 :=
  le_of_tendsto_of_tendsto' ((ap_lim a lo n 1).const_mul hi) ((ap_lim a hi n 1).const_mul lo) fun R => by
    unfold ap; rw [abs_of_pos h1, abs_of_pos (h1.trans_le h2)]
    exact Dyson.hh_ratio (a.a R) (a.τ R) (a.sym R) k0 h1 h2 n

/-- the mean square of the total spin -/
noncomputable def ms (κ : ℝ) (a : Law) (β : ℝ) (n : ℕ) : ℝ := 2 * hh κ a β n 1 / (β * κ ^ n)

theorem hh_one {β : ℝ} (hβ : 0 < β) (n : ℕ) : 2 * hh κ a β n 1 = β * κ ^ n * ms κ a β n := by
  have := k0 (κ := κ); unfold ms; field_simp

theorem ms_double {β : ℝ} (hβ : 0 < β) (n : ℕ) : 2 * ms κ a β n ≤ ms κ a β (n + 1) := by
  have k := k0 (κ := κ)
  have h : 2 * κ * hh κ a β n 1 ≤ hh κ a β (n + 1) 1 :=
    le_of_tendsto_of_tendsto' ((ap_lim a β n 1).const_mul (2 * κ)) (ap_lim a β (n + 1) 1) fun R => by
      have m := mean_sq_double (a.a R) k.le (abs_nonneg β) n (κ := κ) (β := |β|)
      have e1 := Dyson.hh_one κ (a.a R) |β| n; have e2 := Dyson.hh_one κ (a.a R) |β| (n + 1)
      have p : 0 ≤ |β| * κ ^ (n + 1) := by positivity
      have := mul_le_mul_of_nonneg_left m p
      rw [← e2] at this
      have e3 : |β| * κ ^ (n + 1) * (2 * mean κ (a.a R) |β| n fun x => spin (a.a R) n x ^ 2)
          = 2 * κ * (|β| * κ ^ n * mean κ (a.a R) |β| n fun x => spin (a.a R) n x ^ 2) := by ring
      rw [e3, ← e1] at this
      unfold ap; linarith
  unfold ms; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have p : 0 < β * κ ^ n := by positivity
  rw [pow_succ]; nlinarith

theorem hh_pow (β : ℝ) (n j : ℕ) :
    2 * hh κ a β n 1 * (2 ^ j * j ! * hh κ a β n j) ≤ 2 ^ (j + 1) * (j + 1)! * hh κ a β n (j + 1) :=
  le_of_tendsto_of_tendsto' (((ap_lim a β n 1).const_mul 2).mul ((ap_lim a β n j).const_mul _)) ((ap_lim a β n (j + 1)).const_mul _)
    fun R => by
      have t := mean_pow (a.a R) (κ := κ) (β := |β|) n j (c := |β| * κ ^ n) (by have := k0 (κ := κ); positivity)
      rw [mean_eq, mean_eq, mean_eq] at t
      simpa using t

theorem hh_upper {β : ℝ} (hβ : 0 < β) (n i : ℕ) :
    (σ / 2 - κ / (1 - 2 * κ)) * (β * κ ^ n) * ms κ a β (n + i) ≤ 4 ^ i * nr (pw σ) (hh κ a β n) := by
  have k := k0 (κ := κ); have k' := k3 (κ := κ)
  have s1 : 0 < 1 - 2 * κ := by linarith
  have s2 : κ / (1 - 2 * κ) < σ / 2 := by rw [div_lt_iff₀ s1]; norm_num; linarith
  obtain ⟨B, hB⟩ := ap_bound (κ := κ) a (s := 2) (by norm_num) β n
  have l1 := lim_size (s := σ) (s' := 2) (by norm_num) (by norm_num) (fun R => (hB R).1) (fun R => (hB R).2) (ap_lim a β n)
  unfold ms
  refine le_of_tendsto_of_tendsto' ((((ap_lim a β (n + i) 1).const_mul 2).div_const _).const_mul _) (l1.const_mul _) fun R => ?_
  have t := upper (a.a R) k (by linarith) hβ s2 n i
  rw [← size_eq (a.a R) k σ hβ.le n] at t
  have e := Dyson.hh_one κ (a.a R) β (n + i)
  unfold ap; rw [abs_of_pos hβ, e, mul_div_cancel_left₀ _ (by positivity)]; exact t

end
end Dyson.G

end

/-! ## 57. General atoms: smooth dependence on the temperature, exponential moments -/

section

open Finset Filter Topology MeasureTheory
open scoped BigOperators Nat

namespace Dyson.G
open Num (σ hσ κ_le)
open Dyson.Ord Dyson.Phi

variable (a : Law) {κ : ℝ} [kf : Fact (0 < κ ∧ κ ^ 3 = 1 / 32)]

theorem hz_eq (β : ℝ) : hh κ a β 0 = hz a β := rfl

/-- one doubling enlarges a small difference at most by a fixed factor -/
theorem step_lip {s : ℝ} (h : 1.71 ≤ s) {f g : ℕ → ℝ} {B : ℝ} (f0 : f 0 = 1) (g0 : g 0 = 1) (fp : ∀ l, 0 ≤ f l) (gp : ∀ l, 0 ≤ g l)
    (gf : Gd (pw s) f) (gg : Gd (pw s) g) (hf : nr (pw s) f ≤ B) (hg : nr (pw s) g ≤ B) :
    nr (pw s) (step κ g - step κ f) ≤ 2 * B * (1 + B ^ 2) * nr (pw s) (g - f) := by
  have k := k0 (κ := κ)
  have h12 := hs2 (κ := κ) h
  have v := fun l => pw0 (s := s) (by linarith) l
  have gd := gg.sub v gf
  have d0 : 0 ≤ nr (pw s) (g - f) := nr_nonneg v
  have B0 : 0 ≤ B := (nr_nonneg v).trans hf
  have qf := Q0_ge (κ := κ) h f0 fp gf; have qg := Q0_ge (κ := κ) h g0 gp gg
  have Mf := Q_main k h12.1 h12.2 gf gf; have Mg := Q_main k h12.1 h12.2 gg gg
  have M1 := Q_main k h12.1 h12.2 gd gg; have M2 := Q_main k h12.1 h12.2 gf gd
  have split : Q κ g g - Q κ f f = Q κ (g - f) g + Q κ f (g - f) := by
    have e1 := Q_add_left k h12.1 h12.2 gd gf gg
    have e2 := Q_add_right k h12.1 h12.2 gf gd gf
    rw [sub_add_cancel] at e1 e2; rw [e1, e2]; abel
  have D : nr (pw s) (Q κ g g - Q κ f f) ≤ 2 * B * nr (pw s) (g - f) := by
    rw [split]; refine (nr_add_le v M1.2.1 M2.2.1).trans ?_
    have a1 := M1.2.2.trans (mul_le_mul_of_nonneg_left hg d0)
    have a2 := M2.2.2.trans (mul_le_mul_of_nonneg_right hf d0)
    linarith
  have gD := Mg.2.1.sub v Mf.2.1
  have c0 : |Q κ g g 0 - Q κ f f 0| ≤ 2 * B * nr (pw s) (g - f) := by
    have := coord v gD 0; unfold pw at this; rw [pow_zero, one_mul] at this; exact this.trans D
  have e : step κ g - step κ f = (1 / Q κ g g 0) • (Q κ g g - Q κ f f) + ((Q κ f f 0 - Q κ g g 0) / (Q κ g g 0 * Q κ f f 0)) • Q κ f f := by
    funext l
    change step κ g l - step κ f l = 1 / Q κ g g 0 * (Q κ g g l - Q κ f f l) + (Q κ f f 0 - Q κ g g 0) / (Q κ g g 0 * Q κ f f 0) * Q κ f f l
    rw [step_apply, step_apply]
    have : Q κ f f 0 ≠ 0 := by linarith
    have : Q κ g g 0 ≠ 0 := by linarith
    field_simp; ring
  rw [e]
  refine (nr_add_le v (gD.smul _) (Mf.2.1.smul _)).trans ?_
  rw [nr_smul, nr_smul, abs_of_nonneg (by positivity : 0 ≤ 1 / Q κ g g 0)]
  have n1 : 1 / Q κ g g 0 ≤ 1 := by rw [div_le_one (by linarith)]; exact qg
  have n2 : |(Q κ f f 0 - Q κ g g 0) / (Q κ g g 0 * Q κ f f 0)| ≤ 2 * B * nr (pw s) (g - f) := by
    rw [abs_div, abs_sub_comm, abs_of_pos (by positivity : 0 < Q κ g g 0 * Q κ f f 0)]
    refine (div_le_self (abs_nonneg _) (by nlinarith)).trans c0
  have n3 : nr (pw s) (Q κ f f) ≤ B ^ 2 := Mf.2.2.trans (by have := nr_nonneg (f := f) v; nlinarith)
  have p1 : 0 ≤ nr (pw s) (Q κ g g - Q κ f f) := nr_nonneg v
  have p2 : 0 ≤ nr (pw s) (Q κ f f) := nr_nonneg v
  calc _ ≤ 1 * nr (pw s) (Q κ g g - Q κ f f) + 2 * B * nr (pw s) (g - f) * B ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right n1 p1) (mul_le_mul n2 n3 p2 (by positivity))
    _ ≤ _ := by nlinarith

theorem size_mono {β β' : ℝ} (hβ : 0 ≤ β) (hb : β ≤ β') (n : ℕ) {s : ℝ} (h : 1.71 ≤ s) :
    nr (pw s) (hh κ a β n) ≤ nr (pw s) (hh κ a β' n) := by
  refine Summable.tsum_le_tsum (fun l => ?_) (hh_good a h β n) (hh_good a h β' n)
  rw [abs_of_nonneg (hh_nonneg a β n l), abs_of_nonneg (hh_nonneg a β' n l)]
  exact mul_le_mul_of_nonneg_left (hh_mono a hβ hb n l) (pw0 (by linarith) l).le

/-- at a fixed size the difference is at most proportional to the difference of the temperatures -/
theorem diff_bound {s : ℝ} (h : 1.71 ≤ s) (B : ℝ) : ∀ n, ∃ C, 0 ≤ C ∧ ∀ lo hi, 0 ≤ lo → lo ≤ hi → hi ≤ B →
    nr (pw s) (hh κ a hi n - hh κ a lo n) ≤ C * (hi - lo)
  | 0 => by
      set B' := max B 1
      have B1 : 1 ≤ B' := le_max_right _ _
      have v := fun l => pw0 (s := s) (by linarith) l
      have G := hh_good (κ := κ) a h (2 * B') 0
      refine ⟨nr (pw s) (hh κ a (2 * B') 0), nr_nonneg v, fun lo hi h0 h1 h2 => ?_⟩
      have d : 0 ≤ hi - lo := by linarith
      have le : ∀ l, pw s l * |(hh κ a hi 0 - hh κ a lo 0) l| ≤ (hi - lo) * (pw s l * |hh κ a (2 * B') 0 l|) := by
        intro l
        have m0 := a.nonneg l
        change pw s l * |hz a hi l - hz a lo l| ≤ (hi - lo) * (pw s l * |hz a (2 * B') l|)
        have p : 0 ≤ hz a (2 * B') l := by unfold hz; positivity
        rw [abs_of_nonneg p]
        unfold hz
        rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1), abs_of_nonneg (by linarith : 0 ≤ 2 * B')]
        have e : ((hi / 2) ^ l * a.m l / l !) - ((lo / 2) ^ l * a.m l / l !) = (hi ^ l - lo ^ l) * (a.m l / (2 ^ l * l !)) := by
          rw [div_pow, div_pow]; field_simp
        have pp : lo ^ l ≤ hi ^ l := pow_le_pow_left₀ h0 h1 l
        have q0 : 0 ≤ a.m l / (2 ^ l * l !) := by positivity
        rw [e, abs_of_nonneg (mul_nonneg (by linarith) q0)]
        have key : hi ^ l - lo ^ l ≤ (hi - lo) * (2 * B') ^ l := by
          clear e pp
          induction l with
          | zero => simp; exact h1
          | succ l ih =>
            have ih := ih (a.nonneg l) (by unfold hz; have := a.nonneg l; positivity) (by have := a.nonneg l; positivity)
            have x1 : hi ^ l ≤ (2 * B') ^ l := pow_le_pow_left₀ (h0.trans h1) (by have := le_max_left B 1; linarith) l
            have x2 : lo ≤ B' := (h1.trans h2).trans (le_max_left _ _)
            have x3 : 0 ≤ hi ^ l := pow_nonneg (h0.trans h1) l
            have x4 : 0 ≤ (2 * B') ^ l := by positivity
            have : hi ^ (l + 1) - lo ^ (l + 1) = (hi - lo) * hi ^ l + lo * (hi ^ l - lo ^ l) := by ring
            rw [this, pow_succ]
            have y1 := mul_le_mul_of_nonneg_left x1 d
            have y2 : lo * (hi ^ l - lo ^ l) ≤ B' * ((hi - lo) * (2 * B') ^ l) :=
              (mul_le_mul_of_nonneg_left ih h0).trans (mul_le_mul_of_nonneg_right x2 (mul_nonneg d x4))
            nlinarith [mul_nonneg d x4]
        have e2 : (2 * B' / 2) ^ l * a.m l / l ! = (2 * B') ^ l * (a.m l / (2 ^ l * l !)) := by rw [div_pow]; field_simp
        rw [e2]
        calc _ ≤ pw s l * ((hi - lo) * (2 * B') ^ l * (a.m l / (2 ^ l * l !))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right key q0) (v l).le
          _ = _ := by ring
      calc _ ≤ ∑' l, (hi - lo) * (pw s l * |hh κ a (2 * B') 0 l|) :=
            Summable.tsum_le_tsum le ((hh_good a h hi 0).sub v (hh_good a h lo 0)) (G.mul_left _)
        _ = _ := by rw [tsum_mul_left]; unfold nr; ring
  | n + 1 => by
      obtain ⟨C, C0, hC⟩ := diff_bound h B n
      set N := nr (pw s) (hh κ a B n)
      have N0 : 0 ≤ N := nr_nonneg fun l => pw0 (by linarith) l
      refine ⟨2 * N * (1 + N ^ 2) * C, by positivity, fun lo hi h0 h1 h2 => ?_⟩
      have := step_lip (κ := κ) (f := hh κ a lo n) (g := hh κ a hi n) h (hh_zero a lo n) (hh_zero a hi n) (hh_nonneg a lo n) (hh_nonneg a hi n) (hh_good a h lo n) (hh_good a h hi n)
        (size_mono a h0 (h1.trans h2) n h) (size_mono a (h0.trans h1) h2 n h)
      rw [hh_succ, hh_succ]
      refine this.trans ?_
      calc _ ≤ 2 * N * (1 + N ^ 2) * (C * (hi - lo)) := mul_le_mul_of_nonneg_left (hC lo hi h0 h1 h2) (by positivity)
        _ = _ := by ring

theorem smooth {s : ℝ} (h : 1.71 ≤ s) (n : ℕ) (B : ℝ) : ∃ C, 0 ≤ C ∧ ∀ lo hi, 0 ≤ lo → lo ≤ hi → hi ≤ B →
    nr (pw s) (hh κ a hi n - hh κ a lo n) ≤ C * (hi - lo) := diff_bound a h B n

theorem hh_abs (β : ℝ) : ∀ n, hh κ a |β| n = hh κ a β n
  | 0 => by funext l; change hz a |β| l = hz a β l; unfold hz; rw [abs_abs]
  | n + 1 => by rw [hh_succ, hh_succ, hh_abs β n]

theorem hh_continuous (n l : ℕ) : Continuous fun β => hh κ a β n l := by
  have on : ContinuousOn (fun β => hh κ a β n l) (Set.Ici 0) := by
    intro b hb
    have hb : 0 ≤ b := hb
    obtain ⟨C, C0, hC⟩ := smooth (κ := κ) a (s := 2) (by norm_num) n (b + 1)
    have v := fun l => pw0 (s := 2) two_pos l
    have co : ∀ lo hi, 0 ≤ lo → lo ≤ hi → hi ≤ b + 1 → |hh κ a hi n l - hh κ a lo n l| ≤ C * (hi - lo) := by
      intro lo hi h0 h1 h2
      have c := coord v ((hh_good (κ := κ) a (s := 2) (by norm_num) hi n).sub v (hh_good (κ := κ) a (s := 2) (by norm_num) lo n)) l
      have p : 1 ≤ pw 2 l := one_le_pow₀ (by norm_num)
      have := (hC lo hi h0 h1 h2)
      have a0 := abs_nonneg ((hh κ a hi n - hh κ a lo n) l)
      change |(hh κ a hi n - hh κ a lo n) l| ≤ _
      nlinarith
    rw [Metric.continuousWithinAt_iff]
    intro ε e0
    refine ⟨min 1 (ε / (C + 1)), by positivity, fun {x} hx hd => ?_⟩
    have hx : 0 ≤ x := hx
    rw [Real.dist_eq] at hd ⊢
    have d1 := hd.trans_le (min_le_left _ _); have d2 := hd.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at d2
    have a0 := abs_nonneg (x - b)
    rcases le_total b x with g | g
    · rw [abs_of_nonneg (by linarith)] at d1 d2
      have := co b x hb g (by linarith); nlinarith
    · rw [abs_sub_comm] at d1 d2 ⊢; rw [abs_of_nonneg (by linarith)] at d1 d2
      have := co x b hx g (by linarith); nlinarith
  have := on.comp_continuous continuous_abs fun β => abs_nonneg β
  refine this.congr fun β => ?_
  change hh κ a |β| n l = _; rw [hh_abs]

/-! ### The exponential moments -/

/-- the weights `2 ^ l l! / (2 l)!` -/
noncomputable def cw (l : ℕ) : ℝ := 2 ^ l * l ! / (2 * l)!

theorem cw_pos (l : ℕ) : 0 < cw l := by unfold cw; positivity
theorem cw_le (l : ℕ) : cw l ≤ 1 := by
  unfold cw; rw [div_le_one (by positivity)]
  have : (2 : ℕ) ^ l * l ! ≤ (2 * l)! := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [show 2 * (l + 1) = 2 * l + 1 + 1 by ring, Nat.factorial_succ (2 * l + 1), Nat.factorial_succ (2 * l), Nat.factorial_succ l, pow_succ]
      calc 2 ^ l * 2 * ((l + 1) * l !) = (2 * l + 1 + 1) * (2 ^ l * l !) := by ring
        _ ≤ (2 * l + 1 + 1) * ((2 * l + 1) * (2 * l)!) := Nat.mul_le_mul_left _ (ih.trans (Nat.le_mul_of_pos_left _ (by omega)))
  exact_mod_cast this

/-- the exponential moments of the total spin in its natural scale, normalised -/
noncomputable def Pn (κ : ℝ) (a : Law) (β : ℝ) (n : ℕ) (t : ℝ) : ℝ := ∑' l, cw l * t ^ (2 * l) * hh κ a β n l

/-- the same for the finite lists -/
noncomputable def Pr (κ : ℝ) (a : Law) (R : ℕ) (β : ℝ) (n : ℕ) (t : ℝ) : ℝ := Ps κ (a.a R) |β| n t / mom κ (a.a R) |β| n 0

omit kf in
theorem Pr_series (hκ : 0 ≤ κ) (R : ℕ) (β : ℝ) (n : ℕ) (t : ℝ) : HasSum (fun l => cw l * t ^ (2 * l) * ap κ a R β n l) (Pr κ a R β n t) := by
  have m0 := mom_zero_pos κ (a.a R) |β| n
  have h := (hasSum_sum (s := (univ : Finset (Conf (Fin (a.k R)) n))) fun x _ =>
    (Real.hasSum_cosh (t * (sc κ |β| n * spin (a.a R) n x))).mul_left (Real.exp (|β| * bond κ (a.a R) n x))).div_const (mom κ (a.a R) |β| n 0)
  refine h.congr_fun fun l => ?_
  change cw l * t ^ (2 * l) * (1 / mom κ (a.a R) |β| n 0 * mom κ (a.a R) |β| n l) = _
  rw [mom_eq κ (a.a R) |β| n l]
  have e : ∀ x : Conf (Fin (a.k R)) n, (t * (sc κ |β| n * spin (a.a R) n x)) ^ (2 * l) = t ^ (2 * l) * (|β| * κ ^ n) ^ l * spin (a.a R) n x ^ (2 * l) := by
    intro x
    have s2 : sc κ |β| n ^ 2 = |β| * κ ^ n := Real.sq_sqrt (by positivity)
    rw [mul_pow, mul_pow, pow_mul (sc κ |β| n), s2]; ring
  simp only [e]
  have e2 : ∑ x : Conf (Fin (a.k R)) n, Real.exp (|β| * bond κ (a.a R) n x) * (t ^ (2 * l) * (|β| * κ ^ n) ^ l * spin (a.a R) n x ^ (2 * l) / (2 * l)!)
      = t ^ (2 * l) * (|β| * κ ^ n) ^ l / (2 * l)! * ∑ x : Conf (Fin (a.k R)) n, Real.exp (|β| * bond κ (a.a R) n x) * spin (a.a R) n x ^ (2 * l) := by
    rw [mul_sum]; refine sum_congr rfl fun x _ => ?_; ring
  rw [e2]; unfold cw; rw [div_pow]; field_simp

theorem Pn_term {f : ℕ → ℝ} {B : ℝ} (f0 : ∀ l, 0 ≤ f l) (t : ℝ) (gf : Gd (pw (2 * t ^ 2 + 2)) f) (hB : nr (pw (2 * t ^ 2 + 2)) f ≤ B) (l : ℕ) :
    0 ≤ cw l * t ^ (2 * l) * f l ∧ cw l * t ^ (2 * l) * f l ≤ B * (1 / 2) ^ l := by
  have s0 : 0 < 2 * t ^ 2 + 2 := by positivity
  have c := (coord (pw0 s0) gf l).trans hB
  rw [abs_of_nonneg (f0 l)] at c
  have p : 0 ≤ t ^ (2 * l) := by rw [pow_mul]; positivity
  have c0 := cw_pos l; have c1 := cw_le l; have fl := f0 l
  refine ⟨by positivity, ?_⟩
  have e : t ^ (2 * l) ≤ pw (2 * t ^ 2 + 2) l * (1 / 2) ^ l := by
    unfold pw; rw [← mul_pow, pow_mul]; exact pow_le_pow_left₀ (by positivity) (by linarith) l
  calc _ ≤ 1 * t ^ (2 * l) * f l := by gcongr
    _ ≤ pw (2 * t ^ 2 + 2) l * (1 / 2) ^ l * f l := by rw [one_mul]; exact mul_le_mul_of_nonneg_right e fl
    _ = pw (2 * t ^ 2 + 2) l * f l * (1 / 2) ^ l := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right c (by positivity)

theorem geo : Summable fun l : ℕ => (1 / 2 : ℝ) ^ l := summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem Pn_series (β : ℝ) (n : ℕ) (t : ℝ) : HasSum (fun l => cw l * t ^ (2 * l) * hh κ a β n l) (Pn κ a β n t) := by
  have T := Pn_term (hh_nonneg a β n (κ := κ)) t (hh_good a (by nlinarith [sq_nonneg t]) β n) le_rfl
  exact (Summable.of_nonneg_of_le (fun l => (T l).1) (fun l => (T l).2) (geo.mul_left _)).hasSum

theorem Pr_lim (β : ℝ) (n : ℕ) (t : ℝ) : Tendsto (fun R => Pr κ a R β n t) atTop (𝓝 (Pn κ a β n t)) := by
  have k := k0 (κ := κ)
  obtain ⟨B, hB⟩ := ap_bound (κ := κ) a (s := 2 * t ^ 2 + 2) (by nlinarith [sq_nonneg t]) β n
  have e : (fun R => Pr κ a R β n t) = fun R => ∑' l, cw l * t ^ (2 * l) * ap κ a R β n l := funext fun R => (Pr_series a k.le R β n t).tsum_eq.symm
  rw [e]
  refine tendsto_tsum_of_dominated_convergence (bound := fun l => B * (1 / 2) ^ l) (geo.mul_left _) (fun l => (ap_lim a β n l).const_mul _)
    (Eventually.of_forall fun R l => ?_)
  have T := Pn_term (ap_nonneg a R β n (κ := κ)) t (hB R).1 (hB R).2 l
  rw [Real.norm_of_nonneg T.1]; exact T.2

end Dyson.G

end

/-! ## 58. General atoms: the order principle -/

section

open Finset Filter Topology MeasureTheory
open scoped BigOperators Nat

namespace Dyson.G
open Num (σ hσ κ_le)
open Dyson.Ord Dyson.Phi

variable (a : Law) {κ : ℝ} [kf : Fact (0 < κ ∧ κ ^ 3 = 1 / 32)]

theorem Pn_ge (β : ℝ) (n : ℕ) (t : ℝ) : 1 ≤ Pn κ a β n t := by
  have h := le_hasSum (Pn_series a β n t) 0 fun l _ => (Pn_term (hh_nonneg a β n (κ := κ)) t (hh_good a (by nlinarith [sq_nonneg t]) β n) le_rfl l).1
  simpa [hh_zero, cw] using h

theorem Pn_pos (β : ℝ) (n : ℕ) (t : ℝ) : 0 < Pn κ a β n t := lt_of_lt_of_le one_pos (Pn_ge a β n t)

theorem Pn_zero (β : ℝ) (n : ℕ) : Pn κ a β n 0 = 1 := by
  unfold Pn; rw [tsum_eq_single 0 fun l hl => by simp [hl]]; simp [hh_zero, cw]

omit kf in
theorem Pn_even (β : ℝ) (n : ℕ) (t : ℝ) : Pn κ a β n |t| = Pn κ a β n t := by
  unfold Pn; simp only [pow_mul, sq_abs]

theorem Pn_cont (β : ℝ) (n : ℕ) : Continuous (Pn κ a β n) := by
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  have on : ContinuousOn (Pn κ a β n) (Metric.ball t₀ 1) := by
    refine continuousOn_tsum (u := fun l => cw l * (|t₀| + 1) ^ (2 * l) * hh κ a β n l) (fun l => by fun_prop) (Pn_series a β n _).summable
      fun l t ht => ?_
    have T := (Pn_term (hh_nonneg a β n (κ := κ)) t (hh_good a (by nlinarith [sq_nonneg t]) β n) le_rfl l).1
    rw [Real.norm_of_nonneg T]
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have := abs_sub_abs_le_abs_sub t t₀
    have c := (cw_pos l).le; have f := hh_nonneg a β n l (κ := κ)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ c) f
    rw [pow_mul, pow_mul, ← sq_abs t]
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2) l
  exact on.continuousAt (Metric.ball_mem_nhds t₀ one_pos)

omit kf in
/-- a bound for the finite lists -/
theorem Pr_le (hκ : 0 < κ) (R : ℕ) (β : ℝ) (n : ℕ) (t : ℝ) : 0 ≤ Pr κ a R β n t ∧ Pr κ a R β n t ≤ Real.exp (t ^ 2 / 4) * nr (pw 2) (ap κ a R β n) := by
  have m0 := mom_zero_pos κ (a.a R) |β| n
  refine ⟨(div_pos (Ps_pos _ _ _) m0).le, ?_⟩
  unfold ap; rw [size_eq (a.a R) hκ 2 (abs_nonneg β) n]
  unfold Pr Gf mean Ps
  rw [mom_zero, mul_div_assoc', mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by rw [← mom_zero]; exact m0.le)
  rw [mul_left_comm (Real.exp (t ^ 2 / 4))]; refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  simp only []; rw [← Real.exp_add]
  set f := sc κ |β| n * spin (a.a R) n x with hf
  have f2 : f ^ 2 = |β| * κ ^ n * spin (a.a R) n x ^ 2 := by rw [hf, mul_pow, sc, Real.sq_sqrt (by positivity)]
  have l : |t * f| ≤ t ^ 2 / 4 + f ^ 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (t / 2 + f), sq_nonneg (t / 2 - f)]
  rw [← Real.cosh_abs, Real.cosh_eq]
  have e1 := Real.exp_le_exp.2 l
  have e2 : Real.exp (-|t * f|) ≤ Real.exp |t * f| := Real.exp_le_exp.2 (by linarith [abs_nonneg (t * f)])
  have e3 : t ^ 2 / 4 + |β| * κ ^ n * (2 / 2) * spin (a.a R) n x ^ 2 = t ^ 2 / 4 + f ^ 2 := by rw [f2]; ring
  rw [e3]; linarith

theorem Pn_le (β : ℝ) (n : ℕ) : ∃ B, 0 < B ∧ (∀ R t, Pr κ a R β n t ≤ B * Real.exp (t ^ 2 / 4)) ∧ ∀ t, Pn κ a β n t ≤ B * Real.exp (t ^ 2 / 4) := by
  obtain ⟨B, hB⟩ := ap_bound (κ := κ) a (s := 2) (by norm_num) β n
  have h : ∀ R t, Pr κ a R β n t ≤ (|B| + 1) * Real.exp (t ^ 2 / 4) := fun R t => by
    refine (Pr_le a k0 R β n t).2.trans ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right ((hB R).2.trans (by have := le_abs_self B; linarith)) (Real.exp_pos _).le
  exact ⟨|B| + 1, by positivity, h, fun t => le_of_tendsto' (Pr_lim a β n t) fun R => h R t⟩

theorem db_le {B : ℝ} {P : ℝ → ℝ} (P0 : ∀ t, 0 ≤ P t) (h : ∀ t, P t ≤ B * Real.exp (t ^ 2 / 4)) (v : ℝ) :
    0 ≤ db κ P v ∧ db κ P v ≤ B ^ 2 * Real.exp (-(1 / 4 * v ^ 2)) := by
  have k := k0 (κ := κ); have k' := k3 (κ := κ)
  unfold db
  refine ⟨mul_nonneg (Real.exp_pos _).le (sq_nonneg _), ?_⟩
  calc _ ≤ Real.exp (-v ^ 2 / 2) * (B * Real.exp ((Real.sqrt κ * v) ^ 2 / 4)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (P0 _) (h _) 2) (Real.exp_pos _).le
    _ = B ^ 2 * (Real.exp (-v ^ 2 / 2) * Real.exp (κ * v ^ 2 / 2)) := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_pow, Real.sq_sqrt k.le,
          show ((2 : ℕ) : ℝ) * (κ * v ^ 2 / 4) = κ * v ^ 2 / 2 by push_cast; ring]; ring
    _ ≤ _ := by
        rw [← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        nlinarith [sq_nonneg v]

theorem db_dens (β : ℝ) (n : ℕ) : Dens (db κ (Pn κ a β n)) where
  cont := by unfold db; have := Pn_cont (κ := κ) a β n; fun_prop
  pos v := mul_pos (Real.exp_pos _) (pow_pos (Pn_pos a β n _) 2)
  even v := by
    unfold db; rw [sq_abs, ← Pn_even a β n (Real.sqrt κ * |v|), ← Pn_even a β n (Real.sqrt κ * v), abs_mul, abs_mul, abs_abs]
  int t := by
    obtain ⟨B, B0, -, hB⟩ := Pn_le (κ := κ) a β n
    have c1 : Continuous (db κ (Pn κ a β n)) := by unfold db; have := Pn_cont (κ := κ) a β n; fun_prop
    refine Integrable.mono' ((gaussI t (r := 1 / 4) (by norm_num)).const_mul (B ^ 2))
      ((by fun_prop : Continuous fun v : ℝ => Real.cosh (t * v)).mul c1).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    have c := (Real.cosh_pos (t * v)).le
    have d := db_le (κ := κ) (fun t => (Pn_pos a β n t).le) hB v
    rw [Real.norm_of_nonneg (mul_nonneg c d.1)]
    calc _ ≤ Real.cosh (t * v) * (B ^ 2 * Real.exp (-(1 / 4 * v ^ 2))) := mul_le_mul_of_nonneg_left d.2 c
      _ = _ := by ring

/-- the weight of one doubling -/
noncomputable def zn (κ : ℝ) (a : Law) (β : ℝ) (n : ℕ) : ℝ := Q κ (hh κ a β n) (hh κ a β n) 0

theorem zn_pos (β : ℝ) (n : ℕ) : 0 < zn κ a β n :=
  lt_of_lt_of_le one_pos (Q0_ge (s := 2) (by norm_num) (hh_zero a β n) (hh_nonneg a β n) (hh_good a (by norm_num) β n))

/-- **One doubling** of a general magnet is a Gaussian integral of the square. -/
theorem Nx_Pn (β : ℝ) (n : ℕ) (t : ℝ) : Nx κ (Pn κ a β n) t = zn κ a β n * Pn κ a β (n + 1) t := by
  have k := k0 (κ := κ)
  obtain ⟨B, B0, hR, hB⟩ := Pn_le (κ := κ) a β n
  obtain ⟨B', hB'⟩ := ap_bound (κ := κ) a (s := 2) (by norm_num) β n
  -- the finite lists
  have fin : ∀ R, Nx κ (Pr κ a R β n) t = Q κ (ap κ a R β n) (ap κ a R β n) 0 * Pr κ a R β (n + 1) t := by
    intro R
    have m0 := mom_zero_pos κ (a.a R) |β| n; have m1 := mom_zero_pos κ (a.a R) |β| (n + 1)
    have h := Ps_succ (κ := κ) (β := |β|) (a.a R) (a.τ R) (a.sym R) k.le (abs_nonneg β) n t
    have e : ∀ v, Real.cosh (t * v) * db κ (Pr κ a R β n) v = (mom κ (a.a R) |β| n 0 ^ 2)⁻¹ * (Real.cosh (t * v) * dn κ (a.a R) |β| n v) := by
      intro v; unfold db dn Pr; rw [div_pow]; field_simp
    unfold Nx; simp only [e]; rw [integral_const_mul, h]
    have r : mom κ (a.a R) |β| (n + 1) 0 = mom κ (a.a R) |β| n 0 ^ 2 * Q κ (ap κ a R β n) (ap κ a R β n) 0 := by
      rw [mom_rec k hσ (Num.hs kf.out.1 kf.out.2) (a.a R) (a.τ R) (a.sym R) (abs_nonneg β) n]
      unfold ap Dyson.hh; rw [Q_smul_left, Q_smul_right]
      change _ = _ * (1 / mom κ (a.a R) |β| n 0 * (1 / mom κ (a.a R) |β| n 0 * _)); field_simp
    have f := fac_pos t
    unfold Pr
    have q : Q κ (ap κ a R β n) (ap κ a R β n) 0 = mom κ (a.a R) |β| (n + 1) 0 / mom κ (a.a R) |β| n 0 ^ 2 := by rw [r]; field_simp
    rw [q]; field_simp
  -- the limit
  have l1 : Tendsto (fun R => Nx κ (Pr κ a R β n) t) atTop (𝓝 (Nx κ (Pn κ a β n) t)) := by
    unfold Nx; refine Tendsto.div_const ?_ _
    refine tendsto_integral_of_dominated_convergence (fun v => B ^ 2 * (Real.cosh (t * v) * Real.exp (-(1 / 4 * v ^ 2)))) (fun R => ?_)
      ((gaussI t (r := 1 / 4) (by norm_num)).const_mul (B ^ 2)) (fun R => Eventually.of_forall fun v => ?_) (Eventually.of_forall fun v => ?_)
    · have c : Continuous (Pr κ a R β n) := (Ps_continuous _ _).div_const _
      refine Continuous.aestronglyMeasurable ?_
      unfold db; fun_prop
    · have c := (Real.cosh_pos (t * v)).le
      have d := db_le (κ := κ) (fun t => (Pr_le a k R β n t).1) (hR R) v
      rw [Real.norm_of_nonneg (mul_nonneg c d.1)]
      calc _ ≤ Real.cosh (t * v) * (B ^ 2 * Real.exp (-(1 / 4 * v ^ 2))) := mul_le_mul_of_nonneg_left d.2 c
        _ = _ := by ring
    · unfold db; exact (((Pr_lim a β n _).pow 2).const_mul _).const_mul _
  have l2 := (Q_lim (κ := κ) (ap_nonneg a · β n) (fun R => (hB' R).1) (fun R => (hB' R).2) (ap_lim a β n) 0).mul (Pr_lim (κ := κ) a β (n + 1) t)
  exact tendsto_nhds_unique l1 (by simp only [fin]; exact l2)

theorem HumpOn_scale {A B : ℝ → ℝ} {c d : ℝ} (hc : 0 < c) (hd : 0 < d) : HumpOn (fun t => c * A t) (fun t => d * B t) ↔ HumpOn A B := by
  have key : ∀ {A B : ℝ → ℝ} {c d : ℝ}, 0 < c → 0 < d → HumpOn A B → HumpOn (fun t => c * A t) (fun t => d * B t) := by
    intro A B c d hc hd h x y z x0 xy yz C c1 c3
    have t := h x0 xy yz (C * d / c) (by rw [div_mul_eq_mul_div, div_le_iff₀ hc]; simp only [] at c1; linarith)
      (by rw [div_mul_eq_mul_div, div_le_iff₀ hc]; simp only [] at c3; linarith)
    rw [div_mul_eq_mul_div, div_le_iff₀ hc] at t; simp only []; linarith
  refine ⟨fun h => ?_, key hc hd⟩
  have := key (inv_pos.2 hc) (inv_pos.2 hd) h
  simpa [← mul_assoc, inv_mul_cancel₀ hc.ne', inv_mul_cancel₀ hd.ne'] using this

/-- **The order principle.** -/
theorem hump_succ (a' : Law) {β β' : ℝ} {n n' : ℕ} (h : HumpOn (Pn κ a β n) (Pn κ a' β' n')) :
    HumpOn (Pn κ a β (n + 1)) (Pn κ a' β' (n' + 1)) := by
  have t := Nx_hump k0 (Pn_pos a β n) (Pn_pos a' β' n') (db_dens a β n) (db_dens a' β' n') h
  rw [show Nx κ (Pn κ a β n) = fun t => zn κ a β n * Pn κ a β (n + 1) t from funext (Nx_Pn a β n),
    show Nx κ (Pn κ a' β' n') = fun t => zn κ a' β' n' * Pn κ a' β' (n' + 1) t from funext (Nx_Pn a' β' n')] at t
  exact (HumpOn_scale (zn_pos a β n) (zn_pos a' β' n')).1 t

theorem hump_all (a' : Law) {β β' : ℝ} {n n' : ℕ} (h : HumpOn (Pn κ a β n) (Pn κ a' β' n')) :
    ∀ m, HumpOn (Pn κ a β (n + m)) (Pn κ a' β' (n' + m))
  | 0 => h
  | m + 1 => hump_succ a a' (hump_all a' h m)

theorem rise_succ (a' : Law) {β β' : ℝ} {n n' : ℕ} (h : RiseOn (Pn κ a β n) (Pn κ a' β' n')) :
    RiseOn (Pn κ a β (n + 1)) (Pn κ a' β' (n' + 1)) := by
  have sk : 0 < Real.sqrt κ := Real.sqrt_pos.2 k0
  have h1 : RiseOn (db κ (Pn κ a β n)) (db κ (Pn κ a' β' n')) := by
    intro x y x0 xy
    unfold db
    have t := h (mul_pos sk x0) (mul_le_mul_of_nonneg_left xy sk.le)
    have t2 := pow_le_pow_left₀ (mul_pos (Pn_pos a β n _) (Pn_pos a' β' n' _)).le t 2
    have e : 0 ≤ Real.exp (-x ^ 2 / 2) * Real.exp (-y ^ 2 / 2) := by positivity
    have := mul_le_mul_of_nonneg_left t2 e
    rw [mul_pow, mul_pow] at this
    calc _ = Real.exp (-x ^ 2 / 2) * Real.exp (-y ^ 2 / 2) * (Pn κ a β n (Real.sqrt κ * x) ^ 2 * Pn κ a' β' n' (Real.sqrt κ * y) ^ 2) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have h2 := h1.smooth (db_dens a β n) (db_dens a' β' n')
  intro x y x0 xy
  have t := h2 x0 xy
  have e : ∀ (b : Law) (γ : ℝ) (m : ℕ) (w : ℝ), (∫ v, Real.cosh (w * v) * db κ (Pn κ b γ m) v)
      = Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) * (zn κ b γ m * Pn κ b γ (m + 1) w) := by
    intro b γ m w
    have := Nx_Pn (κ := κ) b γ m w
    unfold Nx at this; rw [div_eq_iff (fac_pos w).ne'] at this; rw [this]; ring
  simp only [e] at t
  have p : 0 < Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) * (Real.sqrt (2 * Real.pi) * Real.exp (y ^ 2 / 2)) * (zn κ a β n * zn κ a' β' n') :=
    mul_pos (mul_pos (fac_pos x) (fac_pos y)) (mul_pos (zn_pos a β n) (zn_pos a' β' n'))
  refine le_of_mul_le_mul_left ?_ p
  linarith

theorem rise_all (a' : Law) {β β' : ℝ} {n n' : ℕ} (h : RiseOn (Pn κ a β n) (Pn κ a' β' n')) :
    ∀ m, RiseOn (Pn κ a β (n + m)) (Pn κ a' β' (n' + m))
  | 0 => h
  | m + 1 => rise_succ a a' (rise_all a' h m)

/-! ### Near zero -/

theorem hh_first_pos {β : ℝ} (hβ : 0 < β) : ∀ n, 0 < hh κ a β n 1
  | 0 => by change 0 < hz a β 1; unfold hz; have := a.m1; have := abs_pos.2 hβ.ne'; positivity
  | n + 1 => by
      have k := k0 (κ := κ)
      have h := ms_double (κ := κ) a hβ n; have p := hh_first_pos hβ n
      have m0 : 0 < ms κ a β n := by unfold ms; positivity
      have := hh_one (κ := κ) a hβ (n + 1)
      have : 0 < 2 * hh κ a β (n + 1) 1 := by rw [this]; have : 0 < ms κ a β (n + 1) := by linarith
                                              positivity
      linarith

theorem Pn_mono {β : ℝ} (hβ : 0 < β) (n : ℕ) {x z : ℝ} (x0 : 0 < x) (xz : x < z) : Pn κ a β n x < Pn κ a β n z := by
  refine hasSum_lt (i := 1) (fun l => ?_) ?_ (Pn_series a β n x) (Pn_series a β n z)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x0.le xz.le _) (cw_pos l).le) (hh_nonneg a β n l)
  · have := hh_first_pos (κ := κ) a hβ n
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ xz x0.le (by norm_num)) (cw_pos 1)) this

theorem Pn_low (β : ℝ) (n : ℕ) (t : ℝ) : 1 + t ^ 2 * hh κ a β n 1 ≤ Pn κ a β n t := by
  have h := sum_le_hasSum (range 2) (fun l _ => (Pn_term (hh_nonneg a β n (κ := κ)) t (hh_good a (by nlinarith [sq_nonneg t]) β n) le_rfl l).1)
    (Pn_series a β n t)
  simpa [sum_range_succ, hh_zero, cw] using h

theorem Pn_up (β : ℝ) (n : ℕ) : ∃ K, 0 ≤ K ∧ ∀ t : ℝ, t ^ 2 ≤ 1 → Pn κ a β n t ≤ 1 + t ^ 2 * hh κ a β n 1 + K * t ^ 4 := by
  have g := hh_good (κ := κ) a (s := 2) (by norm_num) β n
  have f0 := hh_nonneg (κ := κ) a β n
  have S1 : Summable (hh κ a β n) := Summable.of_nonneg_of_le f0 (fun l => by
    rw [abs_of_nonneg (f0 l)]; exact le_mul_of_one_le_left (f0 l) (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ pw 2 l)) g
  refine ⟨∑' l, hh κ a β n l, tsum_nonneg f0, fun t ht => ?_⟩
  have s := Pn_series (κ := κ) a β n t
  have h1 : HasSum (fun l => if l = 0 then (1 : ℝ) else 0) 1 := by simpa using hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  have h2 : HasSum (fun l => if l = 1 then t ^ 2 * hh κ a β n 1 else 0) (t ^ 2 * hh κ a β n 1) := by simpa using hasSum_ite_eq (1 : ℕ) (t ^ 2 * hh κ a β n 1)
  refine hasSum_le (fun l => ?_) s ((h1.add h2).add (S1.hasSum.mul_right (t ^ 4)))
  have t2 : 0 ≤ t ^ 2 := sq_nonneg t
  rcases l with _ | _ | l
  · simp [hh_zero, cw]; positivity
  · have := f0 1; simp [cw]; positivity
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, zero_add, show l + 1 + 1 ≠ 1 by omega]
    have e : t ^ (2 * (l + 1 + 1)) ≤ t ^ 4 := by
      rw [show t ^ (2 * (l + 1 + 1)) = t ^ 4 * (t ^ 2) ^ l by ring]; exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ t2 ht)
    have c := cw_le (l + 1 + 1); have c0 := (cw_pos (l + 1 + 1)).le; have f := f0 (l + 1 + 1)
    have p : 0 ≤ t ^ (2 * (l + 1 + 1)) := by rw [pow_mul]; positivity
    calc _ ≤ 1 * t ^ 4 * hh κ a β n (l + 1 + 1) := by gcongr
      _ = _ := by ring

theorem rise_of_hump (a' : Law) {β β' : ℝ} {n n' : ℕ} (h : HumpOn (Pn κ a β n) (Pn κ a' β' n')) (h1 : hh κ a β n 1 < hh κ a' β' n' 1) :
    RiseOn (Pn κ a' β' n') (Pn κ a β n) := by
  obtain ⟨K, K0, hK⟩ := Pn_up (κ := κ) a β n
  set d := hh κ a' β' n' 1 - hh κ a β n 1 with hd
  have d0 : 0 < d := by linarith
  refine rise_gen (Pn_pos a' β' n') (Pn_cont a β n).continuousAt (Pn_cont a' β' n').continuousAt h (t₀ := min 1 (Real.sqrt (d / (K + 1))))
    (lt_min one_pos (Real.sqrt_pos.2 (by positivity))) fun t t0 ht => ?_
  rw [Pn_zero, Pn_zero, mul_one, mul_one]
  have t1 : t ^ 2 ≤ 1 := by have := (ht.trans_le (min_le_left _ _)).le; nlinarith
  have t2 : t ^ 2 < d / (K + 1) := by rw [← Real.lt_sqrt t0.le]; exact ht.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at t2
  have u := hK t t1; have l := Pn_low (κ := κ) a' β' n' t
  have tp : 0 < t ^ 2 := by positivity
  have : K * t ^ 4 < t ^ 2 * d := by have : K * t ^ 2 < d := by nlinarith
                                     nlinarith
  nlinarith

theorem first_of_rise (a' : Law) {β β' : ℝ} {n n' : ℕ} (h : RiseOn (Pn κ a' β' n') (Pn κ a β n)) : hh κ a β n 1 ≤ hh κ a' β' n' 1 := by
  by_contra! hc
  -- near zero the quotient would fall
  obtain ⟨K, K0, hK⟩ := Pn_up (κ := κ) a' β' n'
  set d := hh κ a β n 1 - hh κ a' β' n' 1 with hd
  have d0 : 0 < d := by linarith
  have cr : Tendsto (fun x => Pn κ a' β' n' x / Pn κ a β n x) (𝓝[>] 0) (𝓝 1) := by
    have := ((Pn_cont (κ := κ) a' β' n').div (Pn_cont (κ := κ) a β n) fun t => (Pn_pos (κ := κ) a β n t).ne').tendsto 0
    change Tendsto _ _ (𝓝 (Pn κ a' β' n' 0 / Pn κ a β n 0)) at this
    rw [Pn_zero, Pn_zero, div_one] at this; exact this.mono_left nhdsWithin_le_nhds
  set t := min 1 (Real.sqrt (d / (2 * (K + 1)))) with ht
  have t0 : 0 < t := lt_min one_pos (Real.sqrt_pos.2 (by positivity))
  have t1 : t ^ 2 ≤ 1 := by have := min_le_left 1 (Real.sqrt (d / (2 * (K + 1)))); rw [← ht] at this; nlinarith
  have t2 : t ^ 2 ≤ d / (2 * (K + 1)) := by
    have := min_le_right 1 (Real.sqrt (d / (2 * (K + 1)))); rw [← ht] at this
    calc t ^ 2 ≤ Real.sqrt (d / (2 * (K + 1))) ^ 2 := pow_le_pow_left₀ t0.le this 2
      _ = _ := Real.sq_sqrt (by positivity)
  rw [le_div_iff₀ (by positivity)] at t2
  have lt : Pn κ a' β' n' t < Pn κ a β n t := by
    have u := hK t t1; have l := Pn_low (κ := κ) a β n t
    have tp : 0 < t ^ 2 := by positivity
    nlinarith
  have ge : 1 ≤ Pn κ a' β' n' t / Pn κ a β n t := by
    refine le_of_tendsto cr ?_
    filter_upwards [Ioo_mem_nhdsGT t0] with x hx
    have := h hx.1 hx.2.le
    rw [div_le_div_iff₀ (Pn_pos a β n x) (Pn_pos a β n t)]; exact this
  rw [one_le_div (Pn_pos a β n t)] at ge; linarith

theorem value_of_rise (a' : Law) {β β' : ℝ} {n n' : ℕ} (h : RiseOn (Pn κ a' β' n') (Pn κ a β n)) (t : ℝ) : Pn κ a β n t ≤ Pn κ a' β' n' t := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [Pn_zero, Pn_zero]
  have t0 := abs_pos.2 ht
  have cr : Tendsto (fun x => Pn κ a' β' n' x / Pn κ a β n x) (𝓝[>] 0) (𝓝 1) := by
    have := ((Pn_cont (κ := κ) a' β' n').div (Pn_cont (κ := κ) a β n) fun t => (Pn_pos (κ := κ) a β n t).ne').tendsto 0
    change Tendsto _ _ (𝓝 (Pn κ a' β' n' 0 / Pn κ a β n 0)) at this
    rw [Pn_zero, Pn_zero, div_one] at this; exact this.mono_left nhdsWithin_le_nhds
  have ge : 1 ≤ Pn κ a' β' n' |t| / Pn κ a β n |t| := by
    refine le_of_tendsto cr ?_
    filter_upwards [Ioo_mem_nhdsGT t0] with x hx
    have := h hx.1 hx.2.le
    rw [div_le_div_iff₀ (Pn_pos a β n x) (Pn_pos a β n _)]; exact this
  rw [one_le_div (Pn_pos a β n _), Pn_even, Pn_even] at ge; exact ge

end Dyson.G

end

/-! ## 59. General atoms: the critical point and the power laws (as in number 8) -/

section

/-!

This is the text of the sections 26, 27, 32, 35, 36, 47, 48 and 49 of `ManyMagnets.lean`, carried over from finite lists to general atoms.
-/

open Finset Filter Topology MeasureTheory
open scoped BigOperators Nat

namespace Dyson.GT
export Dyson.G (Law hh ms Pn)
open Dyson.Num Dyson.Ord
open Dyson.G (HumpOn_scale)

/-! ### The properties, with the names used before -/

variable {κ : ℝ} [kf : Fact (0 < κ ∧ κ ^ 3 = 1 / 32)]

theorem hh_nonneg (_ : 0 < κ) (a : Law) {β : ℝ} (_ : 0 ≤ β) (n l : ℕ) : 0 ≤ hh κ a β n l := G.hh_nonneg a β n l
theorem hh_zero (a : Law) (β : ℝ) (n : ℕ) : hh κ a β n 0 = 1 := G.hh_zero a β n
theorem hh_good (_ : 0 < κ) (a : Law) {β : ℝ} (_ : 0 ≤ β) (n : ℕ) : Gd (pw σ) (hh κ a β n) := G.hh_good a (by norm_num) β n
theorem hh_mono (_ : 0 < κ) (a : Law) {β β' : ℝ} (hβ : 0 ≤ β) (hb : β ≤ β') (n l : ℕ) : hh κ a β n l ≤ hh κ a β' n l := G.hh_mono a hβ hb n l
theorem hh_succ {s : ℝ} (_ : 0 < κ) (_ : 1 ≤ s) (_ : 2 * (κ * (s + 1)) ≤ s) (a : Law) {β : ℝ} (_ : 0 ≤ β) (n : ℕ) :
    hh κ a β (n + 1) = step κ (hh κ a β n) := rfl
theorem hh_step (a : Law) (_ : Frame κ) {β : ℝ} (_ : 0 ≤ β) (n : ℕ) : hh κ a β (n + 1) = step κ (hh κ a β n) := rfl
theorem hh_continuous (κ : ℝ) [Fact (0 < κ ∧ κ ^ 3 = 1 / 32)] (a : Law) (n l : ℕ) : Continuous fun β => hh κ a β n l := G.hh_continuous a n l
theorem hh_ratio (a : Law) (_ : 0 < κ) {lo hi : ℝ} (h1 : 0 < lo) (h2 : lo ≤ hi) (n : ℕ) : hi * hh κ a lo n 1 ≤ lo * hh κ a hi n 1 :=
  G.hh_ratio a h1 h2 n

theorem weight_le {s s' : ℝ} (h0 : 0 ≤ s) (h : s ≤ s') {f : ℕ → ℝ} (gf : Gd (pw s') f) : Gd (pw s) f ∧ nr (pw s) f ≤ nr (pw s') f := by
  have le : ∀ l, pw s l * |f l| ≤ pw s' l * |f l| := fun l => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h l) (abs_nonneg _)
  have g : Gd (pw s) f := Summable.of_nonneg_of_le (fun l => mul_nonneg (pow_nonneg h0 l) (abs_nonneg _)) le gf
  exact ⟨g, Summable.tsum_le_tsum le g gf⟩

theorem hh_good' {F : Frame κ} (a : Law) {β : ℝ} (_ : 0 ≤ β) (n : ℕ) : Gd (pw F.σ) (hh κ a β n) :=
  (weight_le (by linarith [F.hσ]) (le_max_left F.σ 2) (G.hh_good a (s := max F.σ 2) (by have := le_max_right F.σ 2; linarith) β n)).1

theorem diff_up {F : Frame κ} (a : Law) (n : ℕ) (B : ℝ) : ∃ C, 0 ≤ C ∧ ∀ lo hi, 0 ≤ lo → lo ≤ hi → hi ≤ B →
    nr (pw F.σ) (hh κ a hi n - hh κ a lo n) ≤ C * (hi - lo) := by
  have h2 : 1.71 ≤ max F.σ 2 := by have := le_max_right F.σ 2; linarith
  obtain ⟨C, C0, hC⟩ := G.smooth (κ := κ) a h2 n B
  refine ⟨C, C0, fun lo hi h0 h1 h3 => ?_⟩
  exact ((weight_le (by linarith [F.hσ]) (le_max_left F.σ 2) ((G.hh_good a h2 hi n).sub (fun l => G.pw0 (by linarith) l) (G.hh_good a h2 lo n))).2).trans
    (hC lo hi h0 h1 h3)

/-- the mean value of `(β κ ^ n S ^ 2) ^ l` -/
noncomputable def av (κ : ℝ) (a : Law) (β : ℝ) (n l : ℕ) : ℝ := 2 ^ l * l ! * hh κ a β n l

/-- all mean values of the total spin in its natural scale converge -/
def HasLimit (κ : ℝ) (a : Law) (β : ℝ) (W : ℕ → ℝ) : Prop := ∀ l, Tendsto (fun n => av κ a β n l) atTop (𝓝 (W l))
/-- the susceptibility -/
def Susceptibility (κ : ℝ) (a : Law) (β χ : ℝ) : Prop := Tendsto (fun n => ms κ a β n / 2 ^ n) atTop (𝓝 χ)
/-- the magnetization -/
def Magnetization (κ : ℝ) (a : Law) (β M : ℝ) : Prop := 0 ≤ M ∧ Tendsto (fun n => ms κ a β n / 4 ^ n) atTop (𝓝 (M ^ 2))
/-- the power laws -/
def PowerLaws (κ : ℝ) (a : Law) (βc γ : ℝ) : Prop :=
  ∃ C₁ C₂ t₀ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < t₀ ∧ t₀ < βc ∧ ∀ t, 0 < t → t < t₀ →
    (∃ χ, Susceptibility κ a (βc - t) χ ∧ C₁ * t ^ (-γ) ≤ χ ∧ χ ≤ C₂ * t ^ (-γ))
    ∧ ∃ M, Magnetization κ a (βc + t) M ∧ C₁ * t ^ (γ / 4) ≤ M ∧ M ≤ C₂ * t ^ (γ / 4)
/-- a phase transition -/
def Transition (κ : ℝ) (a : Law) (W : ℕ → ℝ) (γ βc : ℝ) : Prop :=
  (HasLimit κ a βc W ∧ ∀ β > 0, HasLimit κ a β W → β = βc)
  ∧ (∀ β, 0 < β → β < βc → (∃ χ, Susceptibility κ a β χ) ∧ Magnetization κ a β 0)
  ∧ (Tendsto (fun n => ms κ a βc n / 2 ^ n) atTop atTop ∧ Magnetization κ a βc 0)
  ∧ (∀ β > βc, ∃ M > 0, Magnetization κ a β M)
  ∧ PowerLaws κ a βc γ

theorem ms_nonneg (a : Law) {β : ℝ} (hβ : 0 < β) (n : ℕ) : 0 ≤ ms κ a β n := by
  have := G.k0 (κ := κ); have := G.hh_nonneg (κ := κ) a β n 1; unfold G.ms; positivity


/-! ### Susceptibility and magnetization -/

section
variable (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) (a : Law) {β : ℝ} (hβ : 0 < β)
include h0 h hβ in
/-- **The susceptibility.** If the moments are small at the level `m`, the mean square of the spin per atom has a limit. -/
theorem warm_volume {m : ℕ} (hm : excess σ (hh κ a β m) ≤ 0.36) : ∃ χ : ℝ,
    Tendsto (fun n => ms κ a β n / 2 ^ n) atTop (𝓝 χ)
      ∧ χ ≤ Kw κ / β * (1 / (2 * κ)) ^ m ∧ ∀ n, ms κ a β n / 2 ^ n ≤ χ := by
  set u : ℕ → ℝ := fun n => ms κ a β n / 2 ^ n with hu
  have mono : Monotone u := monotone_nat_of_le_succ fun n => by
    have := G.ms_double a hβ n (κ := κ)
    simp only [hu]; rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
    have p : (0 : ℝ) < 2 ^ n := by positivity
    nlinarith
  have κu := κ_le h0 h
  have good : ∀ n, Gd (pw σ) (hh κ a β n) := hh_good h0 a hβ.le
  have bound : ∀ n, u n ≤ Kw κ / β * (1 / (2 * κ)) ^ m := by
    intro n
    refine (mono (Nat.le_add_left n m)).trans ?_
    have it := warm_iter (N := fun i => excess σ (hh κ a β (m + i))) (k := 2 * κ) (θ := 0.36) (η := 0.01) (by positivity)
      (fun i => nr_nonneg (pw_pos hσ)) (fun i => by
        have := warm_step h0 hσ (hs h0 h) (hh_zero a β (m + i)) (hh_nonneg h0 a hβ.le (m + i)) (good (m + i))
        rw [← hh_succ h0 hσ (hs h0 h) a hβ.le (m + i)] at this
        exact this) hm (by norm_num) (by norm_num; linarith) n
    have c := coord (pw_pos hσ) ((good (m + n)).sub (pw_pos hσ) (ez_good _)) 1
    have e1 : (hh κ a β (m + n) - ez) 1 = hh κ a β (m + n) 1 := by
      change _ - ez 1 = _; rw [ez_pos one_ne_zero, sub_zero]
    have p1 : pw σ 1 = σ := by unfold pw; rw [pow_one]
    rw [e1, p1, abs_of_nonneg (hh_nonneg h0 a hβ.le (m + n) 1)] at c
    have f := G.hh_one (κ := κ) a hβ (m + n)
    set W := 0.36 * Real.exp (0.36 / (2 * κ * 0.01)) with hW
    have s0 : (0 : ℝ) < σ := by norm_num
    have t1 : σ * hh κ a β (m + n) 1 ≤ (2 * κ) ^ n * W := c.trans it
    have t2 : ms κ a β (m + n) = 2 * hh κ a β (m + n) 1 / (β * κ ^ (m + n)) := by
      rw [f]; field_simp
    simp only [hu]
    rw [t2, div_div, div_le_iff₀ (by positivity)]
    unfold Kw; rw [← hW]
    have e3 : 2 * W / σ / β * (1 / (2 * κ)) ^ m * (β * κ ^ (m + n) * 2 ^ (m + n)) = 2 * ((2 * κ) ^ n * W) / σ := by
      rw [one_div, inv_pow, mul_pow, mul_pow, pow_add, pow_add]; field_simp
    rw [e3, le_div_iff₀ s0]; linarith
  have bdd : BddAbove (Set.range u) := ⟨_, by rintro _ ⟨n, rfl⟩; exact bound n⟩
  exact ⟨⨆ n, u n, tendsto_atTop_ciSup mono bdd, ciSup_le bound, fun n => le_ciSup bdd n⟩

include h0 h hβ in
/-- **The magnetization.** The mean square of the spin per atom has a limit at every temperature. It is positive if the first
moment is large at some level `m`, and it is small if the moments are not large at a late level `m'`. -/
theorem cold_volume {m' : ℕ} {B : ℝ} (hB : nr (pw σ) (hh κ a β m') ≤ B) : ∃ M2 : ℝ,
    0 ≤ M2 ∧ Tendsto (fun n => ms κ a β n / 4 ^ n) atTop (𝓝 M2)
      ∧ (∀ m, (2 * hh κ a β m 1 - 2.57) / β * (1 / (4 * κ)) ^ m ≤ M2) ∧ M2 ≤ Kc κ B / β * (1 / (4 * κ)) ^ m' := by
  have κu := κ_le h0 h
  have κl := κ_ge h0 h
  have k1 : 1 < 4 * κ := by linarith
  have k0 : 0 < 4 * κ := by linarith
  have k2 : 0 < 4 * κ - 1 := by linarith
  set A := 2 / 3 / (4 * κ - 1) with hA
  have A1 : A ≤ 2.57 := by rw [hA, div_le_iff₀ k2]; norm_num; linarith
  let v : ℕ → ℝ := fun n => 2 * hh κ a β n 1
  let w : ℕ → ℝ := fun n => ms κ a β n / 4 ^ n
  have wS : ∀ n, w n = ms κ a β n / 4 ^ n := fun n => rfl
  have wv : ∀ n, w n = v n / (β * (4 * κ) ^ n) := by
    intro n; rw [wS]; simp only [v]; rw [G.hh_one a hβ, mul_pow]; field_simp
  -- the growth of the first moment
  have grow : ∀ n, 4 * κ * v n - 2 / 3 ≤ v (n + 1) := by
    intro n
    have := cold_step h0 hσ (hs h0 h) (hh_zero a β n) (hh_nonneg h0 a hβ.le n) (hh_good h0 a hβ.le n) fun j => G.hh_pow a β n j
    rw [← hh_succ h0 hσ (hs h0 h) a hβ.le n] at this; exact this
  let s : ℕ → ℝ := fun n => (v n - A) / (4 * κ) ^ n
  have mono : Monotone s := monotone_nat_of_le_succ fun n => by
    simp only [s]
    have p : 0 < (4 * κ) ^ n := by positivity
    rw [div_le_div_iff₀ p (by positivity), pow_succ]
    have e : (4 * κ - 1) * A = 2 / 3 := by rw [hA]; field_simp
    have := grow n
    have : (v n - A) * (4 * κ) ≤ v (n + 1) - A := by linarith
    nlinarith
  -- the upper bound
  have s1 : 0 < 1 - 2 * κ := by linarith
  have s2 : κ / (1 - 2 * κ) < σ / 2 := by rw [div_lt_iff₀ s1]; norm_num; linarith
  have up : ∀ i, w (m' + i) ≤ Kc κ B / β * (1 / (4 * κ)) ^ m' := by
    intro i
    have t := G.hh_upper (κ := κ) a hβ m' i
    have p4 : (0 : ℝ) < 4 ^ i := by positivity
    have t2 := t.trans (mul_le_mul_of_nonneg_left hB p4.le)
    have d : 0 < σ / 2 - κ / (1 - 2 * κ) := by linarith
    rw [wS, div_le_iff₀ (by positivity)]
    unfold Kc
    have e : B / (σ / 2 - κ / (1 - 2 * κ)) / β * (1 / (4 * κ)) ^ m' * 4 ^ (m' + i)
        = 4 ^ i * B / ((σ / 2 - κ / (1 - 2 * κ)) * (β * κ ^ m')) := by
      rw [one_div, inv_pow, mul_pow, pow_add]; field_simp
    rw [e, le_div_iff₀ (by positivity)]; linarith
  set U := Kc κ B / β * (1 / (4 * κ)) ^ m' with hU
  have A0 : 0 ≤ A := by rw [hA]; positivity
  have sw : ∀ n, s n = β * w n - A * (1 / (4 * κ)) ^ n := by
    intro n; simp only [s]; rw [wv, one_div, inv_pow]; field_simp
  have bs : ∀ n, s n ≤ β * U := by
    intro n
    refine (mono (Nat.le_add_left n m')).trans ?_
    rw [sw]
    have h1 := mul_le_mul_of_nonneg_left (up n) hβ.le
    have h2 : 0 ≤ A * (1 / (4 * κ)) ^ (m' + n) := by positivity
    linarith
  have bdd : BddAbove (Set.range s) := ⟨_, by rintro _ ⟨n, rfl⟩; exact bs n⟩
  have lim := tendsto_atTop_ciSup mono bdd
  set L := ⨆ n, s n with hL
  have small : Tendsto (fun n : ℕ => A * (1 / (4 * κ)) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / (4 * κ)) (by positivity)
      (by rw [div_lt_one k0]; exact k1)).const_mul A
  have tw : Tendsto w atTop (𝓝 (L / β)) := by
    have t := (lim.add small).div_const β
    rw [add_zero] at t
    refine t.congr fun n => ?_
    rw [sw]; field_simp; ring
  refine ⟨L / β, ge_of_tendsto' tw fun n => ?_, tw, fun m => ?_, ?_⟩
  · exact div_nonneg (ms_nonneg a hβ n) (by positivity)
  · have t := le_ciSup bdd m
    rw [le_div_iff₀ hβ]
    refine le_trans ?_ t
    simp only [s, v]
    rw [one_div, inv_pow, mul_right_comm, div_mul_cancel₀ _ hβ.ne', ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · rw [div_le_iff₀ hβ, mul_comm]; exact ciSup_le bs

end

/-! ### Magnets close to the critical temperature -/

section
variable {F : Frame κ} (R : Rates F) {g : ℕ → ℝ} (S : Setting F g) (a : Law)

include S in
/-- lower bound for the difference of two magnets -/
theorem diff_low {lo hi : ℝ} (h1 : 0 < lo) (h2 : lo ≤ hi) (n : ℕ) (hi' : F.In (hh κ a lo n)) :
    S.c * S.c / lo * (hi - lo) ≤ F.L (hh κ a hi n - hh κ a lo n) := by
  have m := hh_mono F.hκ a h1.le h2 n
  refine le_trans ?_ (S.low _ fun l => by change 0 ≤ hh κ a hi n l - hh κ a lo n l; linarith [m l])
  change _ ≤ S.c * (hh κ a hi n 1 - hh κ a lo n 1)
  have r := hh_ratio a F.hκ h1 h2 n
  have f := S.first _ hi'
  have c0 := S.hc
  have e : S.c * S.c / lo * (hi - lo) = S.c * (S.c * (hi - lo) / lo) := by ring
  rw [e]; refine mul_le_mul_of_nonneg_left ?_ c0.le
  rw [div_le_iff₀ h1]
  have := mul_le_mul_of_nonneg_right f (show 0 ≤ hi - lo by linarith)
  nlinarith

theorem diff_up_all (B : ℝ) (n₁ : ℕ) : ∀ M : ℕ, ∃ C, 0 ≤ C ∧ ∀ n ≤ M, ∀ lo hi, 0 ≤ lo → lo ≤ hi → hi ≤ B →
    nr (pw F.σ) (hh κ a hi (n₁ + n) - hh κ a lo (n₁ + n)) ≤ C * (hi - lo)
  | 0 => by
      obtain ⟨C, C0, hC⟩ := diff_up (F := F) a n₁ B
      exact ⟨C, C0, fun n hn => by rw [Nat.le_zero.1 hn]; exact hC⟩
  | M + 1 => by
      obtain ⟨C, C0, hC⟩ := diff_up_all B n₁ M
      obtain ⟨C', C0', hC'⟩ := diff_up (F := F) a (n₁ + (M + 1)) B
      refine ⟨C + C', add_nonneg C0 C0', fun n hn lo hi h1 h2 h3 => ?_⟩
      have d : 0 ≤ hi - lo := by linarith
      rcases Nat.lt_or_ge n (M + 1) with hl | hl
      · have := hC n (by omega) lo hi h1 h2 h3; nlinarith [mul_nonneg C0' d]
      · rw [show n = M + 1 by omega]; have := hC' lo hi h1 h2 h3; nlinarith [mul_nonneg C0 d]

variable {βc : ℝ} (hβ : 0 < βc) {n₁ : ℕ} (hin : ∀ n, F.In (hh κ a βc (n₁ + n)))
  (hcl : ∀ n, nr (pw F.σ) (hh κ a βc (n₁ + n) - g) ≤ S.η / 2)

include hβ hcl in
/-- Both magnets stay in the region for `M` doublings if the temperatures are close enough. -/
theorem stay_in (M : ℕ) : ∃ t, 0 < t ∧ t ≤ βc / 2 ∧ ∀ lo hi, Pair βc lo hi t → ∀ n ≤ M,
    F.In (hh κ a lo (n₁ + n)) ∧ F.In (hh κ a hi (n₁ + n)) := by
  obtain ⟨C, C0, hC⟩ := diff_up_all (F := F) a (2 * βc) n₁ M
  have η0 := S.hη
  refine ⟨min (βc / 2) (S.η / 2 / (C + 1)), lt_min (by linarith) (by positivity), min_le_left _ _, fun lo hi p n hn => ?_⟩
  obtain ⟨b1, b2, b3⟩ := p.bounds hβ
  have d := hC n hn lo hi b2.le p.1.le b3
  have d2 : C * (hi - lo) ≤ S.η / 2 := by
    have h1 : hi - lo ≤ S.η / 2 / (C + 1) := p.2.2.1.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h1
    have : 0 ≤ hi - lo := by linarith [p.1]
    nlinarith
  have near : ∀ β, 0 ≤ β → nr (pw F.σ) (hh κ a β (n₁ + n) - hh κ a βc (n₁ + n)) ≤ S.η / 2 →
      F.In (hh κ a β (n₁ + n)) := by
    intro β b0 hb
    refine (S.near _ (hh_good' (F := F) a b0 _) (hh_zero a β _) ?_).1
    have t := nr_add_le F.pw0 ((hh_good' (F := F) a b0 (n₁ + n)).sub F.pw0 (hh_good' (F := F) a hβ.le (n₁ + n)))
      ((hh_good' (F := F) a hβ.le (n₁ + n)).sub F.pw0 S.ig.1)
    rw [sub_add_sub_cancel] at t
    linarith [hcl n]
  have self : nr (pw F.σ) (hh κ a βc (n₁ + n) - hh κ a βc (n₁ + n)) ≤ S.η / 2 := by
    rw [sub_self]; simp [nr]; linarith
  rcases p.2.1 with e | e
  · constructor
    · rw [e]; exact near βc hβ.le self
    · refine near hi (b2.trans p.1).le ?_
      rw [← e]; exact d.trans d2
  · constructor
    · refine near lo b2.le ?_
      rw [nr_sub_comm, ← e]; exact d.trans d2
    · rw [e]; exact near βc hβ.le self

include R S hβ hcl in
/-- After a fixed number of doublings the difference points into the growing direction. -/
theorem entry : ∃ (n₀ : ℕ) (t c₁ c₂ : ℝ), 0 < t ∧ t ≤ βc / 2 ∧ 0 < c₁ ∧ 0 < c₂ ∧ ∀ lo hi, Pair βc lo hi t →
    R.a * nr F.u (F.P (hh κ a hi (n₁ + n₀) - hh κ a lo (n₁ + n₀))) < F.L (hh κ a hi (n₁ + n₀) - hh κ a lo (n₁ + n₀))
      ∧ c₁ * (hi - lo) ≤ F.L (hh κ a hi (n₁ + n₀) - hh κ a lo (n₁ + n₀))
      ∧ F.L (hh κ a hi (n₁ + n₀) - hh κ a lo (n₁ + n₀)) ≤ c₂ * (hi - lo) := by
  have c0 := S.hc
  have a0 := R.ha
  set c₁ := S.c * S.c / (2 * βc) with hc₁
  have c10 : 0 < c₁ := by positivity
  obtain ⟨C₀, C00, hC₀⟩ := diff_up (F := F) a n₁ (2 * βc)
  obtain ⟨n₀, hn₀⟩ := ((geom_zero R.q0 R.hq1 (R.a * (F.KP * C₀))).eventually_lt_const c10).exists
  obtain ⟨C, C0, hC⟩ := diff_up_all (F := F) a (2 * βc) n₁ n₀
  obtain ⟨t, t0, t1, hin'⟩ := stay_in S a hβ hcl n₀
  refine ⟨n₀, t, c₁, F.Ls * C + 1, t0, t1, c10, by have := F.hLs0; positivity, fun lo hi p => ?_⟩
  obtain ⟨b1, b2, b3⟩ := p.bounds hβ
  have d0 : 0 < hi - lo := by linarith [p.1]
  have hi0 : 0 < hi := b2.trans p.1
  have inn := hin' lo hi p
  let D : ℕ → ℕ → ℝ := fun n => hh κ a hi (n₁ + n) - hh κ a lo (n₁ + n)
  have low : ∀ n ≤ n₀, c₁ * (hi - lo) ≤ F.L (D n) := by
    intro n hn
    refine le_trans ?_ (diff_low S a b2 p.1.le (n₁ + n) (inn n hn).1)
    refine mul_le_mul_of_nonneg_right ?_ d0.le
    exact div_le_div_of_nonneg_left (by positivity) b2 (by linarith [p.1])
  have pos : ∀ n ≤ n₀, 0 < F.L (D n) := fun n hn => lt_of_lt_of_le (by positivity) (low n hn)
  have gD : ∀ n, Gd (pw F.σ) (D n) := fun n => (hh_good' a hi0.le _).sub F.pw0 (hh_good' a b2.le _)
  refine ⟨?_, low n₀ le_rfl, ?_⟩
  · -- at some level the difference is in the cone
    have ex : ∃ n ≤ n₀, R.a * nr F.u (F.P (D n)) < F.L (D n) := by
      by_contra! hno
      have Yn : ∀ n ≤ n₀, nr F.u (F.P (D n)) ≤ R.q ^ n * nr F.u (F.P (D 0)) := by
        intro n
        induction n with
        | zero => intro _; simp
        | succ n ih =>
          intro hn
          have i := ih (by omega)
          have c := (Frame.contract (inn n (by omega)).2 (inn n (by omega)).1).2
          rw [← hh_step a F hi0.le, ← hh_step a F b2.le] at c
          change nr F.u (F.P (D (n + 1))) ≤ F.ayy * nr F.u (F.P (D n)) + F.ayx * |F.L (D n)| at c
          rw [abs_of_pos (pos n (by omega))] at c
          have Y0 : 0 ≤ nr F.u (F.P (D n)) := nr_nonneg F.u0
          have t1 := mul_le_mul_of_nonneg_left (hno n (by omega)) (Frame.ayx0 (F := F))
          have t2 := mul_le_mul_of_nonneg_right R.hq Y0
          have t3 := mul_le_mul_of_nonneg_left i R.q0
          rw [pow_succ]; nlinarith
      have h1 := Yn n₀ le_rfl
      have h2 := hno n₀ le_rfl
      have h3 := low n₀ le_rfl
      have h4 : nr F.u (F.P (D 0)) ≤ F.KP * (C₀ * (hi - lo)) :=
        (Frame.P_le (gD 0)).trans (mul_le_mul_of_nonneg_left (hC₀ lo hi b2.le p.1.le b3) Frame.KP0)
      have q0 : 0 ≤ R.q ^ n₀ := pow_nonneg R.q0 _
      have h5 := mul_le_mul_of_nonneg_left h4 q0
      have h6 : R.a * nr F.u (F.P (D n₀)) ≤ R.a * (R.q ^ n₀ * (F.KP * (C₀ * (hi - lo)))) :=
        mul_le_mul_of_nonneg_left (h1.trans h5) a0.le
      have h7 : c₁ * (hi - lo) ≤ R.a * (F.KP * C₀) * R.q ^ n₀ * (hi - lo) := by nlinarith
      have h8 := mul_lt_mul_of_pos_right hn₀ d0
      linarith
    obtain ⟨n, hn, hc⟩ := ex
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have s := (Frame.stay R (b := fun j => hh κ a hi (n₁ + n + j)) (b' := fun j => hh κ a lo (n₁ + n + j)) (m := m)
      (fun j hj => by have := (inn (n + j) (by omega)).2; rwa [← add_assoc] at this)
      (fun j hj => by have := (inn (n + j) (by omega)).1; rwa [← add_assoc] at this)
      (fun j _ => hh_step a F hi0.le _) (fun j _ => hh_step a F b2.le _) hc m le_rfl).1
    rw [← add_assoc]; exact s
  · have h1 : |F.L (D n₀)| ≤ F.Ls * nr (pw F.σ) (D n₀) := F.hLs _ (gD n₀)
    have h2 := mul_le_mul_of_nonneg_left (hC n₀ le_rfl lo hi b2.le p.1.le b3) F.hLs0
    have h3 := le_abs_self (F.L (D n₀))
    change F.L (D n₀) ≤ _
    nlinarith

include R S hβ hcl in
/-- Every magnet that is not critical leaves the region, and late if it is close to critical. -/
theorem last (M : ℕ) : ∃ t, 0 < t ∧ t ≤ βc / 2 ∧ ∀ lo hi, Pair βc lo hi t → ∃ N, M ≤ N
    ∧ (∀ n ≤ N, F.In (hh κ a lo (n₁ + n)) ∧ F.In (hh κ a hi (n₁ + n)))
    ∧ ¬(F.In (hh κ a lo (n₁ + (N + 1))) ∧ F.In (hh κ a hi (n₁ + (N + 1)))) := by
  obtain ⟨t, t0, t1, hin'⟩ := stay_in S a hβ hcl M
  refine ⟨t, t0, t1, fun lo hi p => ?_⟩
  obtain ⟨b1, b2, b3⟩ := p.bounds hβ
  have d0 : 0 < hi - lo := by linarith [p.1]
  have hi0 : 0 < hi := b2.trans p.1
  have ex : ∃ n, ¬(F.In (hh κ a lo (n₁ + n)) ∧ F.In (hh κ a hi (n₁ + n))) := by
    by_contra! hall
    have low := fun n => diff_low S a b2 p.1.le (n₁ + n) (hall n).1
    have f1 := Frame.to_fixed R S.ig S.hg (b := fun n => hh κ a lo (n₁ + n)) (fun n => (hall n).1)
      (fun n => hh_step a F b2.le _)
    have f2 := Frame.to_fixed R S.ig S.hg (b := fun n => hh κ a hi (n₁ + n)) (fun n => (hall n).2)
      (fun n => hh_step a F hi0.le _)
    have : S.c * S.c / lo * (hi - lo) ≤ 0 := by
      refine ge_of_tendsto' (f := fun n : ℕ => F.Ls * (2 * R.C) * R.q ^ n) (geom_zero R.q0 R.hq1 _) fun n => ?_
      have g1 := (hall n).1.1; have g2 := (hall n).2.1
      have h1 : |F.L (hh κ a hi (n₁ + n) - hh κ a lo (n₁ + n))| ≤ _ := F.hLs _ (g2.sub F.pw0 g1)
      have h2 := nr_sub_le F.pw0 (g2.sub F.pw0 S.ig.1) (g1.sub F.pw0 S.ig.1)
      rw [sub_sub_sub_cancel_right] at h2
      have h3 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add (f2 n) (f1 n))) F.hLs0
      have h4 := le_abs_self (F.L (hh κ a hi (n₁ + n) - hh κ a lo (n₁ + n)))
      linarith [low n]
    have c0 := S.hc
    have : 0 < S.c * S.c / lo * (hi - lo) := by positivity
    linarith
  classical
  have hs := Nat.find_spec ex
  have hm := fun n (hn : n < Nat.find ex) => not_not.1 (Nat.find_min ex hn)
  have big : M < Nat.find ex := by
    rcases Nat.lt_or_ge M (Nat.find ex) with hl | hl
    · exact hl
    · exact absurd (hin' lo hi p _ hl) hs
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_of_lt big
  refine ⟨M + N, by omega, fun n hn => hm n (by omega), ?_⟩
  rw [show M + N + 1 = Nat.find ex by omega]; exact hs

include R S hβ hin hcl in
/-- **The number of doublings near the critical point.** If two magnets, one of them critical, stay in the region for exactly
`N` doublings, then `(1 / l) ^ N` is proportional to the difference of their temperatures. -/
theorem scaling {vs : ℕ → ℝ} {l : ℝ} (dvs : F.Dir R.ρ vs) (ev : Frame.D κ g g vs = l • vs) (hl : R.μ ≤ l) (M : ℕ) :
    ∃ t C₁ C₂ : ℝ, 0 < t ∧ t ≤ βc / 2 ∧ 0 < C₁ ∧ 0 < C₂ ∧ ∀ lo hi, Pair βc lo hi t → ∃ N, M ≤ N
      ∧ (∀ n ≤ N, F.In (hh κ a lo (n₁ + n)) ∧ F.In (hh κ a hi (n₁ + n)))
      ∧ ¬(F.In (hh κ a lo (n₁ + (N + 1))) ∧ F.In (hh κ a hi (n₁ + (N + 1))))
      ∧ C₁ * (hi - lo) ≤ (1 / l) ^ N ∧ (1 / l) ^ N ≤ C₂ * (hi - lo) := by
  obtain ⟨n₀, t₁, c₁, c₂, t₁0, t₁1, c₁0, c₂0, hen⟩ := entry R S a hβ hcl
  obtain ⟨t₂, t₂0, t₂1, hla⟩ := last R S a hβ hcl (M + n₀)
  have hμ := R.hμ
  have l0 : 0 < l := by linarith
  have l1 : 1 / l ≤ 1 := by rw [div_le_one l0]; linarith
  have il0 : 0 < 1 / l := by positivity
  have a0 := R.ha
  have rx0 := S.hrx
  have Vs0 := F.Vs0
  have q1 : 0 < 1 - R.q := by linarith [R.hq1]
  have μ1 : 0 < R.μ - 1 := by linarith
  have C0 : 0 ≤ R.C := by have := F.Vs0; have := F.hry; unfold Rates.C; positivity
  set Λ := |F.lam| + F.axx + F.axy / R.a with hΛ
  have Λ0 : 0 < Λ := by
    have h1 := R.hμ'; have h2 := le_abs_self F.lam
    have h3 := Frame.axx0 (F := F); have h4 : 0 ≤ F.axy / R.a := div_nonneg Frame.axy0 a0.le
    linarith
  set B := 2 * R.C / (1 - R.q) + (F.Vs + 1 / R.a) * (2 * F.rx / (R.μ - 1)) with hB
  set E := Real.exp (Frame.KG R B) with hE
  have E0 : 0 < E := Real.exp_pos _
  refine ⟨min t₁ t₂, c₁ / E / (2 * F.rx) * (1 / l) ^ n₀, c₂ * E / (3 * F.rx / 4 / Λ), lt_min t₁0 t₂0,
    (min_le_left _ _).trans t₁1, by positivity, by positivity, fun lo hi p => ?_⟩
  obtain ⟨b1, b2, b3⟩ := p.bounds hβ
  have d0 : 0 < hi - lo := by linarith [p.1]
  have hi0 : 0 < hi := b2.trans p.1
  obtain ⟨e1, e2, e3⟩ := hen lo hi (p.mono (min_le_left _ _) t₁1)
  obtain ⟨N, hN, inn, out⟩ := hla lo hi (p.mono (min_le_right _ _) t₂1)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show n₀ ≤ N by omega)
  refine ⟨n₀ + m, by omega, inn, out, ?_⟩
  let b : ℕ → ℕ → ℝ := fun j => hh κ a hi (n₁ + n₀ + j)
  let b' : ℕ → ℕ → ℝ := fun j => hh κ a lo (n₁ + n₀ + j)
  have ib : ∀ j ≤ m, F.In (b j) := fun j hj => by
    have := (inn (n₀ + j) (by omega)).2; rwa [← add_assoc] at this
  have ib' : ∀ j ≤ m, F.In (b' j) := fun j hj => by
    have := (inn (n₀ + j) (by omega)).1; rwa [← add_assoc] at this
  have sb : ∀ j < m, b (j + 1) = step κ (b j) := fun j _ => hh_step a F hi0.le _
  have sb' : ∀ j < m, b' (j + 1) = step κ (b' j) := fun j _ => hh_step a F b2.le _
  have cn := Frame.stay R ib ib' sb sb' e1
  have X0 : 0 < F.L (b 0 - b' 0) := lt_of_lt_of_le (by positivity) e2
  have Xp : ∀ j ≤ m, 0 < F.L (b j - b' j) := fun j hj =>
    lt_of_le_of_lt (mul_nonneg a0.le (nr_nonneg F.u0)) (cn j hj).1
  have gD : ∀ j, Gd (pw F.σ) (b j - b' j) := fun j => (hh_good' a hi0.le _).sub F.pw0 (hh_good' a b2.le _)
  -- the difference at the end is not too large
  have top : ∀ j ≤ m, F.L (b j - b' j) ≤ 2 * F.rx := by
    intro j hj
    have e : b j - b' j = (b j - F.bb) - (b' j - F.bb) := by abel
    rw [e, Frame.L_sub]
    linarith [(abs_le.1 (ib j hj).2.2.1).2, (abs_le.1 (ib' j hj).2.2.1).1]
  -- the magnets are close to the common limit most of the time
  have cr : ∀ j, nr (pw F.σ) (hh κ a βc (n₁ + n₀ + j) - g) ≤ R.C * R.q ^ j := by
    intro j
    have := Frame.to_fixed R S.ig S.hg (b := fun n => hh κ a βc (n₁ + n)) hin (fun n => hh_step a F hβ.le _) (n₀ + j)
    rw [← add_assoc] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ C0)
    exact pow_le_pow_of_le_one R.q0 R.hq1.le (by omega)
  have grow1 : ∀ j < m, R.μ * F.L (b j - b' j) ≤ F.L (b (j + 1) - b' (j + 1)) := by
    intro j hj
    have := (Frame.stay R (b := fun i => b (j + i)) (b' := fun i => b' (j + i)) (m := 1)
      (fun i hi => ib (j + i) (by omega)) (fun i hi => ib' (j + i) (by omega)) (fun i hi => sb (j + i) (by omega))
      (fun i hi => sb' (j + i) (by omega)) (cn j hj.le).1 1 le_rfl).2
    simpa using this
  have hS : ∑ j ∈ range m, (nr (pw F.σ) (b j - g) + nr (pw F.σ) (b' j - g)) ≤ B := by
    have term : ∀ j ∈ range m, nr (pw F.σ) (b j - g) + nr (pw F.σ) (b' j - g)
        ≤ 2 * R.C * R.q ^ j + (F.Vs + 1 / R.a) * F.L (b j - b' j) := by
      intro j hj
      have hj : j < m := mem_range.1 hj
      have s := F.size_le (gD j)
      have x := Xp j hj.le
      rw [abs_of_pos x] at s
      have y : nr F.u (F.P (b j - b' j)) ≤ 1 / R.a * F.L (b j - b' j) := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ a0]; linarith [(cn j hj.le).1]
      have c := cr j
      have g1 := (ib j hj.le).1; have g2 := (ib' j hj.le).1
      rcases p.2.1 with e | e
      · have h1 : b' j = hh κ a βc (n₁ + n₀ + j) := by simp only [b']; rw [e]
        rw [← h1] at c
        have t := nr_add_le F.pw0 (g1.sub F.pw0 g2) (g2.sub F.pw0 S.ig.1)
        rw [sub_add_sub_cancel] at t; linarith
      · have h1 : b j = hh κ a βc (n₁ + n₀ + j) := by simp only [b]; rw [e]
        rw [← h1] at c
        have t := nr_add_le F.pw0 (g2.sub F.pw0 g1) (g1.sub F.pw0 S.ig.1)
        rw [sub_add_sub_cancel, nr_sub_comm _ (b' j) (b j)] at t; linarith
    refine (sum_le_sum term).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have t1 := sum_growing hμ X0.le m grow1
    have t2 := sum_shrinking R.q0 R.hq1 m
    have t3 : F.L (b m - b' m) / (R.μ - 1) ≤ 2 * F.rx / (R.μ - 1) := div_le_div_of_nonneg_right (top m le_rfl) μ1.le
    have t4 := mul_le_mul_of_nonneg_left t2 (show 0 ≤ 2 * R.C by positivity)
    have t5 := mul_le_mul_of_nonneg_left (t1.trans t3) (show 0 ≤ F.Vs + 1 / R.a by positivity)
    have t6 : 2 * R.C / (1 - R.q) = 2 * R.C * (1 / (1 - R.q)) := by ring
    rw [hB, t6]; linarith
  have gr := Frame.growth R S.ig dvs ev hl ib ib' sb sb' e1 hS
  rw [Real.exp_neg, ← hE] at gr
  -- the difference at the end is not too small
  have bot : 3 * F.rx / 4 / Λ ≤ F.L (b m - b' m) := by
    have cc := (Frame.contract (ib m le_rfl) (ib' m le_rfl)).1
    rw [abs_of_pos (Xp m le_rfl)] at cc
    have y : F.axy * nr F.u (F.P (b m - b' m)) ≤ F.axy / R.a * F.L (b m - b' m) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ a0]
      have := mul_le_mul_of_nonneg_left (cn m le_rfl).1.le (Frame.axy0 (F := F)); linarith
    have u1 := (abs_le.1 cc).2
    have u2 := mul_le_mul_of_nonneg_right (le_abs_self F.lam) (Xp m le_rfl).le
    have up : F.L (step κ (b m) - step κ (b' m)) ≤ Λ * F.L (b m - b' m) := by rw [hΛ]; linarith
    rw [div_le_iff₀ Λ0]
    refine le_trans ?_ (up.trans (le_of_eq (mul_comm _ _)))
    have e4 : step κ (b m) = hh κ a hi (n₁ + (n₀ + m + 1)) := (hh_step a F hi0.le _).symm.trans (by congr 1; ring)
    have e5 : step κ (b' m) = hh κ a lo (n₁ + (n₀ + m + 1)) := (hh_step a F b2.le _).symm.trans (by congr 1; ring)
    have crit : |F.L (hh κ a βc (n₁ + (n₀ + m + 1)) - F.bb)| ≤ F.rx / 4 :=
      (S.near _ (hh_good' a hβ.le _) (hh_zero a βc _) ((hcl _).trans (by linarith [S.hη]))).2
    have mono := hh_mono F.hκ a b2.le p.1.le (n₁ + (n₀ + m + 1))
    have dd0 : F.L (hh κ a lo (n₁ + (n₀ + m + 1)) - F.bb) ≤ F.L (hh κ a hi (n₁ + (n₀ + m + 1)) - F.bb) := by
      have := S.low (hh κ a hi (n₁ + (n₀ + m + 1)) - hh κ a lo (n₁ + (n₀ + m + 1))) fun l => by
        change 0 ≤ hh κ a hi _ l - hh κ a lo _ l; linarith [mono l]
      have h1 : 0 ≤ S.c * (hh κ a hi (n₁ + (n₀ + m + 1)) - hh κ a lo (n₁ + (n₀ + m + 1))) 1 :=
        mul_nonneg S.hc.le (by change 0 ≤ hh κ a hi _ 1 - hh κ a lo _ 1; linarith [mono 1])
      have e : hh κ a hi (n₁ + (n₀ + m + 1)) - hh κ a lo (n₁ + (n₀ + m + 1))
          = (hh κ a hi (n₁ + (n₀ + m + 1)) - F.bb) - (hh κ a lo (n₁ + (n₀ + m + 1)) - F.bb) := by abel
      rw [e, Frame.L_sub] at this; rw [← e] at this; linarith
    have e6 : F.L (step κ (b m) - step κ (b' m)) = F.L (hh κ a hi (n₁ + (n₀ + m + 1)) - F.bb)
        - F.L (hh κ a lo (n₁ + (n₀ + m + 1)) - F.bb) := by
      rw [e4, e5, ← Frame.L_sub]; congr 1; abel
    rw [e6]
    rcases p.2.1 with e | e
    · have o : F.rx < |F.L (hh κ a hi (n₁ + (n₀ + m + 1)) - F.bb)| := by
        by_contra! hle
        refine out ⟨by rw [e]; exact hin _, ?_⟩
        rw [← e4]; exact Frame.step_in (ib m le_rfl) (by rw [e4]; exact hle)
      have cl := crit; rw [← e] at cl
      have cl' := abs_le.1 cl
      rcases lt_abs.1 o with o | o <;> linarith
    · have o : F.rx < |F.L (hh κ a lo (n₁ + (n₀ + m + 1)) - F.bb)| := by
        by_contra! hle
        refine out ⟨?_, by rw [e]; exact hin _⟩
        rw [← e5]; exact Frame.step_in (ib' m le_rfl) (by rw [e5]; exact hle)
      have cl := crit; rw [← e] at cl
      have cl' := abs_le.1 cl
      rcases lt_abs.1 o with o | o <;> linarith
  have X0' : F.L (b 0 - b' 0) = F.L (hh κ a hi (n₁ + n₀) - hh κ a lo (n₁ + n₀)) := rfl
  rw [← X0'] at e2 e3
  have lm : 0 < l ^ m := by positivity
  constructor
  · -- lower bound
    have h1 := gr.1.trans (top m le_rfl)
    rw [pow_add, one_div, inv_pow, inv_pow]
    have h2 : c₁ * (hi - lo) * l ^ m ≤ 2 * F.rx * E := by
      have : l ^ m * F.L (b 0 - b' 0) ≤ 2 * F.rx * E := by
        rw [← div_eq_mul_inv, div_le_iff₀ E0] at h1; exact h1
      have := mul_le_mul_of_nonneg_left e2 lm.le; linarith
    have h3 : c₁ / E / (2 * F.rx) * (hi - lo) ≤ (l ^ m)⁻¹ := by
      rw [← one_div, le_div_iff₀ lm, div_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one (by positivity)]
      linarith
    have h4 : 0 ≤ (l ^ n₀)⁻¹ := by positivity
    calc _ = (l ^ n₀)⁻¹ * (c₁ / E / (2 * F.rx) * (hi - lo)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 h4
  · -- upper bound
    have h1 := bot.trans gr.2
    have h2 : 3 * F.rx / 4 / Λ ≤ l ^ m * (c₂ * (hi - lo)) * E :=
      h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e3 lm.le) E0.le)
    have x : 0 < 3 * F.rx / 4 / Λ := by positivity
    have h3 : (1 / l) ^ m ≤ c₂ * E / (3 * F.rx / 4 / Λ) * (hi - lo) := by
      rw [one_div, inv_pow, ← one_div, div_le_iff₀ lm, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ x]
      linarith
    calc (1 / l) ^ (n₀ + m) ≤ (1 / l) ^ m := pow_le_pow_of_le_one il0.le l1 (by omega)
      _ ≤ _ := h3

end
/-! ### Magnets that leave the region -/

section
variable (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32)
variable {g : ℕ → ℝ} (ig : (frame h0 h).In g) (hg : step κ g = g)
  (a : Law)
  {βc : ℝ} (hβ : 0 < βc) {n₁ : ℕ} (hin : ∀ n, (frame h0 h).In (hh κ a βc (n₁ + n)))
  (hcl : ∀ n, |(frame h0 h).L (hh κ a βc (n₁ + n) - bb)| ≤ 0.000001)

include h hβ hin

/-- A magnet between the two of a pair that has, at the first level outside the region, the growing coordinate of the
explicit path, is close to the end of this path. -/
theorem follow {lo hi t : ℝ} (p : Pair βc lo hi t) (hst : ∀ lo hi, Pair βc lo hi t →
      (frame h0 h).In (hh κ a lo (n₁ + 0)) ∧ (frame h0 h).In (hh κ a hi (n₁ + 0))) {N : ℕ}
    (inn : ∀ n ≤ N, (frame h0 h).In (hh κ a lo (n₁ + n)) ∧ (frame h0 h).In (hh κ a hi (n₁ + n)))
    (hN : 60 ≤ N) (hq : (0.985 : ℝ) ^ (N + 1) * 0.0008 ≤ 0.000000000002) {r : ℕ → ℕ → ℝ} (hr : Path h0 h r) {β : ℝ}
    (h1 : lo ≤ β) (h2 : β ≤ hi)
    (hz : (frame h0 h).L (hh κ a β (n₁ + (N + 1)) - bb) = (frame h0 h).L (r 61 - bb)) :
    nr (pw σ) (hh κ a β (n₁ + (N + 1)) - r 61) ≤ 0.00000000002 := by
  obtain ⟨b1, b2, b3⟩ := p.bounds hβ
  have b0 : 0 < β := b2.trans_le h1
  have hi0 : 0 < hi := b2.trans p.1
  obtain ⟨r1, r2, r3⟩ := hr
  have r61 := (r1 61 le_rfl)
  have start : (frame h0 h).In (hh κ a β (n₁ + 0)) := by
    rcases p.2.1 with e | e
    · rcases eq_or_lt_of_le h1 with e' | e'
      · rw [← e', e]; exact hin 0
      · exact (hst βc β ⟨by rw [← e]; exact e', Or.inl rfl, by rw [← e]; linarith [p.2.2.1], p.2.2.2⟩).2
    · rcases eq_or_lt_of_le h2 with e' | e'
      · rw [e', e]; exact hin 0
      · exact (hst β βc ⟨by rw [← e]; exact e', Or.inr rfl, by rw [← e]; linarith [p.2.2.1], p.2.2.2⟩).1
  have st : ∀ n, hh κ a β (n₁ + (n + 1)) = step κ (hh κ a β (n₁ + n)) := fun n =>
    hh_succ h0 hσ (hs h0 h) a b0.le (n₁ + n)
  have Lm : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → ∀ n, (frame h0 h).L (hh κ a x n - bb) ≤ (frame h0 h).L (hh κ a y n - bb) := by
    intro x y hx hxy n
    refine sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (ee_nonneg m)
    change hh κ a x n m - bb m ≤ hh κ a y n m - bb m
    linarith [hh_mono h0 a hx hxy n m]
  have all : ∀ n ≤ N + 1, (frame h0 h).In (hh κ a β (n₁ + n)) := by
    intro n
    induction n with
    | zero => intro _; exact start
    | succ n ih =>
      intro hn
      have i := ih (by omega)
      rw [st n]
      refine Frame.step_in i ?_
      rw [← st n]
      rcases Nat.lt_or_ge n N with hl | hl
      · have i1 := (inn (n + 1) (by omega)).1.2.2.1
        have i2 := (inn (n + 1) (by omega)).2.2.2.1
        exact abs_le.2 ⟨(abs_le.1 i1).1.trans (Lm b2.le h1 _), (Lm b0.le h2 _).trans (abs_le.1 i2).2⟩
      · rw [show n = N by omega]
        change |(frame h0 h).L (hh κ a β (n₁ + (N + 1)) - bb)| ≤ _
        rw [hz]; exact r61.2.2.1
  have s := Frame.shadow (rates h0 h) (J := 61) r1 r2 r3 (b := fun n => hh κ a β (n₁ + n)) (m := N + 1) (by omega)
    all (fun n _ => st n) (by
      have e : hh κ a β (n₁ + (N + 1)) - r 61 = (hh κ a β (n₁ + (N + 1)) - bb) - (r 61 - bb) := by abel
      change (frame h0 h).L (hh κ a β (n₁ + (N + 1)) - r 61) = 0
      rw [e, Frame.L_sub, hz, sub_self])
  have k := KS_small h0 h
  change nr (pw σ) (hh κ a β (n₁ + (N + 1)) - r 61)
    ≤ (0.985 : ℝ) ^ (N + 1) * (2 * 0.0004) + Frame.KS (rates h0 h) * 0.00000000000006 at s
  norm_num at s hq k ⊢; linarith

include h0 in
omit hβ hin in
theorem orbit {β : ℝ} (b0 : 0 ≤ β) (n : ℕ) : Orbit κ fun j => hh κ a β (n + j) :=
  ⟨fun _ => hh_zero a β _, fun _ i => hh_nonneg h0 a b0 _ i, fun _ => hh_good h0 a b0 _,
    fun j => hh_succ h0 hσ (hs h0 h) a b0 (n + j)⟩

include hcl in
/-- **Warm magnets.** 34 doublings after the last level in the region the moments are small. -/
theorem leave_warm {lo hi t : ℝ} (p : Pair βc lo hi t) (hc : hi = βc) (hst : ∀ lo hi, Pair βc lo hi t →
      (frame h0 h).In (hh κ a lo (n₁ + 0)) ∧ (frame h0 h).In (hh κ a hi (n₁ + 0))) {N : ℕ}
    (inn : ∀ n ≤ N, (frame h0 h).In (hh κ a lo (n₁ + n)) ∧ (frame h0 h).In (hh κ a hi (n₁ + n)))
    (out : ¬((frame h0 h).In (hh κ a lo (n₁ + (N + 1))) ∧ (frame h0 h).In (hh κ a hi (n₁ + (N + 1)))))
    (hN : 60 ≤ N) (hq : (0.985 : ℝ) ^ (N + 1) * 0.0008 ≤ 0.000000000002) :
    excess σ (hh κ a lo (n₁ + (N + 1) + 33)) ≤ 0.36 := by
  obtain ⟨r, hr, hz, hend⟩ := warm_path h0 h
  obtain ⟨b1, b2, b3⟩ := p.bounds hβ
  let ϕ : ℝ → ℝ := fun β => (frame h0 h).L (hh κ a β (n₁ + (N + 1)) - bb)
  have cϕ : Continuous ϕ := by
    change Continuous fun β => ∑ m ∈ range 16, ee m * (hh κ a β (n₁ + (N + 1)) m - bb m)
    exact continuous_finsetSum _ fun m _ => continuous_const.mul ((hh_continuous κ a _ m).sub continuous_const)
  have Lm : ϕ lo ≤ ϕ hi := by
    refine sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (ee_nonneg m)
    change hh κ a lo _ m - bb m ≤ hh κ a hi _ m - bb m
    linarith [hh_mono h0 a b2.le p.1.le (n₁ + (N + 1)) m]
  have c := hcl (N + 1)
  have hϕ : ϕ hi = (frame h0 h).L (hh κ a βc (n₁ + (N + 1)) - bb) := by simp only [ϕ]; rw [hc]
  rw [← hϕ] at c
  have rx : |(frame h0 h).L (r 61 - bb)| ≤ 0.000004 := (hr.1 61 le_rfl).2.2.1
  have lowx : ϕ lo < -0.000004 := by
    by_contra! hge
    refine out ⟨?_, by rw [hc]; exact hin _⟩
    rw [show n₁ + (N + 1) = n₁ + N + 1 by ring, hh_succ h0 hσ (hs h0 h) a b2.le]
    refine Frame.step_in (inn N le_rfl).1 ?_
    rw [← hh_succ h0 hσ (hs h0 h) a b2.le]
    change |ϕ lo| ≤ 0.000004
    have := (abs_le.1 c).2
    exact abs_le.2 ⟨hge, by norm_num at this ⊢; linarith⟩
  have mem : (frame h0 h).L (r 61 - bb) ∈ Set.Icc (ϕ lo) (ϕ hi) := by
    have := (abs_le.1 rx).1; have := (abs_le.1 c).1
    constructor
    · linarith
    · norm_num at this hz ⊢; linarith
  obtain ⟨β, ⟨h1, h2⟩, e⟩ := intermediate_value_Icc p.1.le cϕ.continuousOn mem
  have f := follow h0 h a hβ hin p hst inn hN hq hr h1 h2 e
  have b0 : 0 < β := b2.trans_le h1
  have fin := hend _ (orbit h0 h a b0.le (n₁ + (N + 1))) (by simpa using f)
  refine le_trans ?_ fin
  have g1 := (hh_good h0 a b2.le (n₁ + (N + 1) + 33)).sub (pw_pos hσ) (ez_good _)
  have g2 := (hh_good h0 a b0.le (n₁ + (N + 1) + 33)).sub (pw_pos hσ) (ez_good _)
  refine nr_mono (pw_pos hσ) (fun l => ?_) g2
  change |hh κ a lo _ l - ez l| ≤ |hh κ a β _ l - ez l|
  by_cases hl : l = 0
  · subst hl; rw [hh_zero, hh_zero, ez_zero]
  · rw [ez_pos hl, sub_zero, sub_zero, abs_of_nonneg (hh_nonneg h0 a b2.le _ _), abs_of_nonneg (hh_nonneg h0 a b0.le _ _)]
    exact hh_mono h0 a b2.le h1 _ l

include hcl in
/-- **Cold magnets.** 34 doublings after the last level in the region the first moment is large. -/
theorem leave_cold {lo hi t : ℝ} (p : Pair βc lo hi t) (hc : lo = βc) (hst : ∀ lo hi, Pair βc lo hi t →
      (frame h0 h).In (hh κ a lo (n₁ + 0)) ∧ (frame h0 h).In (hh κ a hi (n₁ + 0))) {N : ℕ}
    (inn : ∀ n ≤ N, (frame h0 h).In (hh κ a lo (n₁ + n)) ∧ (frame h0 h).In (hh κ a hi (n₁ + n)))
    (out : ¬((frame h0 h).In (hh κ a lo (n₁ + (N + 1))) ∧ (frame h0 h).In (hh κ a hi (n₁ + (N + 1)))))
    (hN : 60 ≤ N) (hq : (0.985 : ℝ) ^ (N + 1) * 0.0008 ≤ 0.000000000002) :
    2.6 ≤ 2 * hh κ a hi (n₁ + (N + 1) + 33) 1 := by
  obtain ⟨r, hr, hz, hend⟩ := cold_path h0 h
  obtain ⟨b1, b2, b3⟩ := p.bounds hβ
  have hi0 : 0 < hi := b2.trans p.1
  let ϕ : ℝ → ℝ := fun β => (frame h0 h).L (hh κ a β (n₁ + (N + 1)) - bb)
  have cϕ : Continuous ϕ := by
    change Continuous fun β => ∑ m ∈ range 16, ee m * (hh κ a β (n₁ + (N + 1)) m - bb m)
    exact continuous_finsetSum _ fun m _ => continuous_const.mul ((hh_continuous κ a _ m).sub continuous_const)
  have c := hcl (N + 1)
  have hϕ : ϕ lo = (frame h0 h).L (hh κ a βc (n₁ + (N + 1)) - bb) := by simp only [ϕ]; rw [hc]
  rw [← hϕ] at c
  have Lm : ϕ lo ≤ ϕ hi := by
    refine sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (ee_nonneg m)
    change hh κ a lo _ m - bb m ≤ hh κ a hi _ m - bb m
    linarith [hh_mono h0 a b2.le p.1.le (n₁ + (N + 1)) m]
  have rx : |(frame h0 h).L (r 61 - bb)| ≤ 0.000004 := (hr.1 61 le_rfl).2.2.1
  have highx : 0.000004 < ϕ hi := by
    by_contra! hge
    refine out ⟨by rw [hc]; exact hin _, ?_⟩
    rw [show n₁ + (N + 1) = n₁ + N + 1 by ring, hh_succ h0 hσ (hs h0 h) a hi0.le]
    refine Frame.step_in (inn N le_rfl).2 ?_
    rw [← hh_succ h0 hσ (hs h0 h) a hi0.le]
    change |ϕ hi| ≤ 0.000004
    have := (abs_le.1 c).1
    exact abs_le.2 ⟨by norm_num at this ⊢; linarith, hge⟩
  have mem : (frame h0 h).L (r 61 - bb) ∈ Set.Icc (ϕ lo) (ϕ hi) := by
    have := (abs_le.1 rx).2; have := (abs_le.1 c).2
    constructor
    · norm_num at this hz ⊢; linarith
    · linarith
  obtain ⟨β, ⟨h1, h2⟩, e⟩ := intermediate_value_Icc p.1.le cϕ.continuousOn mem
  have f := follow h0 h a hβ hin p hst inn hN hq hr h1 h2 e
  have b0 : 0 < β := b2.trans_le h1
  have fin := hend _ (orbit h0 h a b0.le (n₁ + (N + 1))) (by simpa using f)
  refine fin.trans ?_
  have := hh_mono h0 a b0.le h2 (n₁ + (N + 1) + 33) 1
  linarith

end
/-! ### All claims about one magnet -/

theorem per_atom (κ : ℝ) (a : Law) (β : ℝ) (n : ℕ) : ms κ a β n / 4 ^ n = ms κ a β n / 2 ^ n * (1 / 2) ^ n := by
  rw [show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num, one_div, inv_pow]; field_simp

theorem av_one (a : Law) {β : ℝ} (hβ : 0 < β) (n : ℕ) : av κ a β n 1 = β * κ ^ n * ms κ a β n := by
  rw [← G.hh_one a hβ n]; unfold av; simp

theorem ms_mono (a : Law) {β β' : ℝ} (hβ : 0 < β) (hb : β ≤ β') (n : ℕ) : ms κ a β n ≤ ms κ a β' n := by
  have k := G.k0 (κ := κ)
  have := G.hh_ratio (κ := κ) a hβ hb n
  have b' := hβ.trans_le hb
  unfold G.ms; rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have p : 0 < κ ^ n := by positivity
  nlinarith

theorem unique_temperature (a : Law) {w : ℝ} (hw : 0 < w) {β β' : ℝ} (hβ : 0 < β) (hβ' : 0 < β')
    (l1 : Tendsto (fun n => av κ a β n 1) atTop (𝓝 w)) (l2 : Tendsto (fun n => av κ a β' n 1) atTop (𝓝 w)) : β = β' := by
  have key : ∀ β β' : ℝ, 0 < β → β < β' → Tendsto (fun n => av κ a β n 1) atTop (𝓝 w) → Tendsto (fun n => av κ a β' n 1) atTop (𝓝 w) → False := by
    intro β β' hβ hlt l1 l2
    have h4 : β' * w ≤ β * w := le_of_tendsto_of_tendsto' (l1.const_mul β') (l2.const_mul β) fun n => by
      have := G.hh_ratio (κ := κ) a hβ hlt.le n; unfold av; simp; linarith
    nlinarith
  rcases lt_trichotomy β β' with h | h | h
  · exact (key β β' hβ h l1 l2).elim
  · exact h
  · exact (key β' β hβ' h l2 l1).elim

section
variable (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) (a : Law)

theorem no_magnet {β χ : ℝ} (hχ : Susceptibility κ a β χ) : Magnetization κ a β 0 := by
  refine ⟨le_rfl, ?_⟩
  have t := hχ.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  rw [mul_zero] at t
  rw [zero_pow two_ne_zero]
  exact t.congr fun n => (per_atom κ a β n).symm

include h0 h in
/-- all claims about one magnet -/
theorem transition {W : ℕ → ℝ} (W1 : 0 < W 1) {γ βc : ℝ} (hβ : 0 < βc) (lim : HasLimit κ a βc W)
    (uniq : ∀ β > 0, HasLimit κ a β W → β = βc) (pl : PowerLaws κ a βc γ) : Transition κ a W γ βc := by
  have κu := κ_le h0 h
  have κl := κ_ge h0 h
  have mono : ∀ {β β' : ℝ}, 0 < β → β ≤ β' → ∀ n,
      ms κ a β n ≤ ms κ a β' n := by
    intro β β' h1 h2 n
    exact ms_mono a h1 h2 n
  have up : ∀ {β : ℝ}, 0 < β → Monotone fun n => ms κ a β n / 2 ^ n := by
    intro β hβ
    refine monotone_nat_of_le_succ fun n => ?_
    have := G.ms_double a hβ n (κ := κ)
    rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
    have p : (0 : ℝ) < 2 ^ n := by positivity
    nlinarith
  have pl' := pl
  obtain ⟨C₁, C₂, t₀, c1, c2, t0, tβ, laws⟩ := pl'
  refine ⟨⟨lim, uniq⟩, fun β b0 b1 => ?_, ?_, fun β b1 => ?_, pl⟩
  · -- warm
    set t := min (t₀ / 2) (βc - β) with ht'
    have t1 : 0 < t := lt_min (by linarith) (by linarith)
    have t2 : t < t₀ := (min_le_left _ _).trans_lt (by linarith)
    have t3 : t ≤ βc - β := min_le_right _ _
    obtain ⟨⟨χ, hχ, -, -⟩, -⟩ := laws t t1 t2
    have bd : ∀ n, ms κ a β n / 2 ^ n ≤ χ := fun n =>
      (div_le_div_of_nonneg_right (mono b0 (by linarith) n) (by positivity)).trans
        ((up (by linarith : 0 < βc - t)).ge_of_tendsto hχ n)
    have s : Susceptibility κ a β (⨆ n, ms κ a β n / 2 ^ n) :=
      tendsto_atTop_ciSup (up b0) ⟨χ, by rintro _ ⟨n, rfl⟩; exact bd n⟩
    exact ⟨⟨_, s⟩, no_magnet a s⟩
  · -- critical
    have l1 := lim 1
    have e : ∀ n, av κ a βc n 1 = βc * κ ^ n * ms κ a βc n := fun n => av_one a hβ n
    have l2 := l1.div_const βc
    constructor
    · have g : Tendsto (fun n : ℕ => (1 / (2 * κ)) ^ n) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by rw [lt_div_iff₀ (by positivity)]; linarith)
      refine (l2.pos_mul_atTop (div_pos W1 hβ) g).congr fun n => ?_
      rw [e, one_div, inv_pow, mul_pow]; field_simp
    · refine ⟨le_rfl, ?_⟩
      have g : Tendsto (fun n : ℕ => (1 / (4 * κ)) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
      have t := l2.mul g
      rw [mul_zero] at t
      rw [zero_pow two_ne_zero]
      refine t.congr fun n => ?_
      rw [e, per_atom, one_div, inv_pow, mul_pow, one_div, inv_pow, show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by
        rw [← mul_pow]; norm_num]
      field_simp
  · -- cold
    have b0 : 0 < β := hβ.trans b1
    set t := min (t₀ / 2) (β - βc) with ht'
    have t1 : 0 < t := lt_min (by linarith) (by linarith)
    have t2 : t < t₀ := (min_le_left _ _).trans_lt (by linarith)
    have t3 : t ≤ β - βc := min_le_right _ _
    obtain ⟨-, M, ⟨M0, hM⟩, l1, -⟩ := laws t t1 t2
    have Mp : 0 < M := lt_of_lt_of_le (by positivity) l1
    obtain ⟨M2, p, l2, -, -⟩ := cold_volume h0 h a b0 (m' := 0) le_rfl
    have le1 : M ^ 2 ≤ M2 := by
      refine le_of_tendsto_of_tendsto' hM l2 fun n => ?_
      rw [per_atom, per_atom]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mono (by linarith) (by linarith) n) (by positivity))
        (by positivity)
    have M2p : 0 < M2 := lt_of_lt_of_le (by positivity) le1
    exact ⟨Real.sqrt M2, Real.sqrt_pos.2 M2p, Real.sqrt_nonneg _, by rw [Real.sq_sqrt p]; exact l2⟩

end

/-! ### Power laws -/

section
variable (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32)

/-- a magnet that reaches the region and stays there has the common limit -/
theorem magnet_from {N₀ : ℕ} (a : Law) {β : ℝ}
    (hβ : 0 < β) (hin : ∀ n, (frame h0 h).In (hh κ a β (N₀ + n))) {b : ℕ → ℕ → ℝ}
    (hb : ∀ n, (frame h0 h).In (b n)) (sb : ∀ n, b (n + 1) = step κ (b n)) {w : ℕ → ℝ}
    (hw : ∀ l, Tendsto (fun n => b n l) atTop (𝓝 (w l))) : HasLimit κ a β fun l => 2 ^ l * l ! * w l := by
  intro l
  have t := limit_eq h0 h hb sb hin
    (fun n => hh_succ h0 hσ (hs h0 h) a hβ.le (N₀ + n)) (hw l)
  have t2 : Tendsto (fun n => hh κ a β (n + N₀) l) atTop (𝓝 (w l)) := by
    refine t.congr fun n => ?_; rw [add_comm]
  have t3 := ((tendsto_add_atTop_iff_nat (f := fun n => hh κ a β n l) N₀).1 t2).const_mul ((2 : ℝ) ^ l * l !)
  exact t3.congr fun n => rfl

include h0 h in
/-- **One magnet.** Every magnet whose critical point reaches the region after any number `N₀` of doublings has the power laws with the exponent `γ` that belongs to
the growth factor `l` at the common limit. -/
theorem power_laws_from {N₀ : ℕ} {g vs : ℕ → ℝ} {l : ℝ} (ig : (frame h0 h).In g) (hg : step κ g = g)
    (dvs : (frame h0 h).Dir (rates h0 h).ρ vs) (ev : Frame.D κ g g vs = l • vs) (hl : (rates h0 h).μ ≤ l)
    (a : Law) {βc : ℝ} (hβ : 0 < βc)
    (hin : ∀ n, (frame h0 h).In (hh κ a βc (N₀ + n))) :
    PowerLaws κ a βc (Real.log (1 / (2 * κ)) / Real.log l) := by
  have κu := κ_le h0 h
  have κl := κ_ge h0 h
  let S := setting h0 h ig hg
  have l1 : 1 < l := lt_of_lt_of_le (rates h0 h).hμ hl
  have l0 : 0 < l := by linarith
  have q0 : (0 : ℝ) ≤ 0.985 := by norm_num
  have q1 : (0.985 : ℝ) < 1 := by norm_num
  -- a level from which on the critical magnet is very close to the limit
  obtain ⟨j₁, hj₁⟩ := ((geom_zero q0 q1 (rates h0 h).C).eventually_le_const
    (show (0 : ℝ) < 0.0000005 by norm_num)).exists
  set n₁ := N₀ + j₁ with hn₁
  have hin' : ∀ n, (frame h0 h).In (hh κ a βc (n₁ + n)) := fun n => by
    have := hin (j₁ + n); rwa [← add_assoc] at this
  have hη : ∀ n, nr (pw σ) (hh κ a βc (n₁ + n) - g) ≤ 0.0000005 := by
    intro n
    have t := Frame.to_fixed (rates h0 h) ig hg (b := fun n => hh κ a βc (N₀ + n)) hin
      (fun n => hh_succ h0 hσ (hs h0 h) a hβ.le (N₀ + n)) (j₁ + n)
    rw [← add_assoc] at t
    change nr (pw σ) (hh κ a βc (n₁ + n) - g) ≤ (rates h0 h).C * (0.985 : ℝ) ^ (j₁ + n) at t
    have C0 : 0 ≤ (rates h0 h).C := by
      change (0 : ℝ) ≤ (0.01 * 14.157 + 1) * (2 * 0.0004); norm_num
    exact t.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one q0 q1.le (by omega)) C0).trans hj₁)
  have hη' : ∀ n, nr (pw (frame h0 h).σ) (hh κ a βc (n₁ + n) - g) ≤ S.η / 2 := fun n => by
    refine (hη n).trans ?_
    change (0.0000005 : ℝ) ≤ 0.000001 / 2; norm_num
  have hcl : ∀ n, |(frame h0 h).L (hh κ a βc (n₁ + n) - bb)| ≤ 0.000001 := fun n =>
    (near_in h0 h ig hg (hh_good h0 a hβ.le _) (hh_zero a βc _) ((hη n).trans (by norm_num))).2
  -- a late level
  obtain ⟨M₀, hM₀⟩ := ((geom_zero q0 q1 0.0008).eventually_le_const
    (show (0 : ℝ) < 0.000000000002 by norm_num)).exists
  obtain ⟨t₁, C₁, C₂, t₁0, t₁1, C₁0, C₂0, sc⟩ :=
    scaling (rates h0 h) S a hβ hin' hη' dvs ev hl (M₀ + 60)
  obtain ⟨t₂, t₂0, t₂1, st⟩ := stay_in S a hβ hη' 0
  set γ := Real.log (1 / (2 * κ)) / Real.log l with hγ
  have y1 : 1 < 1 / (2 * κ) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have γ0 : 0 < γ := div_pos (Real.log_pos y1) (Real.log_pos l1)
  have z1 : 1 / (4 * κ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have z0 : 0 < 1 / (4 * κ) := by positivity
  have qN : ∀ N : ℕ, M₀ + 60 ≤ N → (0.985 : ℝ) ^ (N + 1) * 0.0008 ≤ 0.000000000002 := fun N hN => by
    refine le_trans ?_ hM₀
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one q0 q1.le (by omega)) (by norm_num)
  -- the constants
  have Kw0 : 0 < Kw κ := by unfold Kw; positivity
  have s1 : 0 < 1 - 2 * κ := by linarith
  have s2 : κ / (1 - 2 * κ) < σ / 2 := by rw [div_lt_iff₀ s1]; norm_num; linarith
  have B0 : (0 : ℝ) < 3.05 := by norm_num
  have Kc0 : 0 < Kc κ 3.05 := div_pos B0 (by linarith)
  set c1 := 0.7 / βc * C₂ ^ (-γ) with hc1
  set c2 := Kw κ / (βc / 2) * (1 / (2 * κ)) ^ (n₁ + 34) * C₁ ^ (-γ) with hc2
  set c3 := Real.sqrt (0.03 / (2 * βc) * (1 / (4 * κ)) ^ (n₁ + 34)) * C₁ ^ (γ / 4) with hc3
  set c4 := Real.sqrt (Kc κ 3.05 / βc) * C₂ ^ (γ / 4) with hc4
  have c10 : 0 < c1 := by positivity
  have c20 : 0 < c2 := by positivity
  have c30 : 0 < c3 := by positivity
  have c40 : 0 < c4 := by positivity
  refine ⟨min c1 c3, max c2 c4, min t₁ t₂, lt_min c10 c30, lt_max_of_lt_left c20, lt_min t₁0 t₂0,
    lt_of_le_of_lt (min_le_left _ _) (by linarith), fun t t0 tt => ⟨?_, ?_⟩⟩
  · -- the warm side
    have p : Pair βc (βc - t) βc (min t₁ t₂) :=
      ⟨by linarith, Or.inr rfl, by linarith, (min_le_left _ _).trans t₁1⟩
    obtain ⟨b1, b2, b3⟩ := p.bounds hβ
    obtain ⟨N, hN, inn, out, u1, u2⟩ := sc _ _ (p.mono (min_le_left _ _) t₁1)
    rw [sub_sub_cancel] at u1 u2
    have ex := leave_warm h0 h a hβ hin' hcl (p.mono (min_le_right _ _) t₂1) rfl
      (fun lo hi p' => st lo hi p' 0 le_rfl) inn out (by omega) (qN N hN)
    obtain ⟨χ, l1', l2, l3⟩ := warm_volume h0 h a b2 ex
    refine ⟨χ, l1', ?_, ?_⟩
    · -- lower bound
      have i := (inn N le_rfl).1
      have f := first h0 h i
      have e := l3 (n₁ + N)
      have mm : ms κ a (βc - t) (n₁ + N) = 2 * hh κ a (βc - t) (n₁ + N) 1 / ((βc - t) * κ ^ (n₁ + N)) := rfl
      rw [mm, div_div] at e
      have x0 : 0 < ((1 / l) ^ N : ℝ) := by positivity
      have pw1 : (C₂ * t) ^ (-γ) ≤ (1 / (2 * κ)) ^ N := by
        rw [← level_chi l1 (by linarith : 0 < 1 / (2 * κ)) N]
        exact Real.rpow_le_rpow_of_nonpos x0 u2 (by linarith)
      rw [Real.mul_rpow C₂0.le t0.le] at pw1
      have pw2 : (1 / (2 * κ)) ^ N ≤ (1 / (2 * κ)) ^ (n₁ + N) := pow_le_pow_right₀ y1.le (by omega)
      have low : 0.7 / βc * (1 / (2 * κ)) ^ (n₁ + N) ≤ 2 * hh κ a (βc - t) (n₁ + N) 1 / ((βc - t) * κ ^ (n₁ + N) * 2 ^ (n₁ + N)) := by
        rw [one_div, inv_pow, ← div_eq_mul_inv, div_div, mul_assoc (βc - t), ← mul_pow, mul_comm κ 2]
        refine div_le_div₀ (by linarith) (by norm_num at f ⊢; linarith) (by positivity) ?_
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc min c1 c3 * t ^ (-γ) ≤ c1 * t ^ (-γ) := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = 0.7 / βc * (C₂ ^ (-γ) * t ^ (-γ)) := by rw [hc1]; ring
        _ ≤ 0.7 / βc * (1 / (2 * κ)) ^ (n₁ + N) := mul_le_mul_of_nonneg_left (pw1.trans pw2) (by positivity)
        _ ≤ _ := low.trans e
    · -- upper bound
      have pw1 : (1 / (2 * κ)) ^ N ≤ (C₁ * t) ^ (-γ) := by
        rw [← level_chi l1 (by linarith : 0 < 1 / (2 * κ)) N]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) u1 (by linarith)
      rw [Real.mul_rpow C₁0.le t0.le] at pw1
      have h1 : Kw κ / (βc - t) ≤ Kw κ / (βc / 2) := div_le_div_of_nonneg_left Kw0.le (by linarith) b1
      calc χ ≤ _ := l2
        _ = Kw κ / (βc - t) * ((1 / (2 * κ)) ^ (n₁ + 34) * (1 / (2 * κ)) ^ N) := by
            rw [← pow_add]; congr 2; ring
        _ ≤ Kw κ / (βc / 2) * ((1 / (2 * κ)) ^ (n₁ + 34) * (C₁ ^ (-γ) * t ^ (-γ))) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_left pw1 (by positivity)) (by positivity) (by positivity)
        _ = c2 * t ^ (-γ) := by rw [hc2]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · -- the cold side
    have p : Pair βc βc (βc + t) (min t₁ t₂) :=
      ⟨by linarith, Or.inl rfl, by linarith, (min_le_left _ _).trans t₁1⟩
    obtain ⟨b1, b2, b3⟩ := p.bounds hβ
    have b0 : 0 < βc + t := by linarith
    obtain ⟨N, hN, inn, out, u1, u2⟩ := sc _ _ (p.mono (min_le_left _ _) t₁1)
    rw [add_sub_cancel_left] at u1 u2
    have ex := leave_cold h0 h a hβ hin' hcl (p.mono (min_le_right _ _) t₂1) rfl
      (fun lo hi p' => st lo hi p' 0 le_rfl) inn out (by omega) (qN N hN)
    have sz : nr (pw σ) (hh κ a (βc + t) (n₁ + N)) ≤ 3.05 := by
      refine (Frame.In.size (F := frame h0 h) (inn N le_rfl).2).trans ?_
      change (3.0438 : ℝ) + 0.00045663 ≤ 3.05; norm_num
    obtain ⟨M2, M20, l1', l2', l3⟩ := cold_volume h0 h a b0 sz
    have l2 : 0.03 / (βc + t) * (1 / (4 * κ)) ^ (n₁ + (N + 1) + 33) ≤ M2 := by
      refine le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ b0.le) (by positivity)) (l2' (n₁ + (N + 1) + 33))
      norm_num at ex ⊢; linarith
    have x0 : 0 < ((1 / l) ^ N : ℝ) := by positivity
    set x := ((1 / l) ^ N : ℝ) ^ (γ / 4) with hx
    have xp : 0 ≤ x := by positivity
    have lv : x ^ 2 = (1 / (4 * κ)) ^ N := level_m l1 h0 h N
    refine ⟨Real.sqrt M2, ⟨Real.sqrt_nonneg _, by rw [Real.sq_sqrt M20]; exact l1'⟩, ?_, ?_⟩
    · have pw1 : (C₁ * t) ^ (γ / 4) ≤ x := Real.rpow_le_rpow (by positivity) u1 (by positivity)
      rw [Real.mul_rpow C₁0.le t0.le] at pw1
      have h1 : 0.03 / (2 * βc) ≤ 0.03 / (βc + t) := div_le_div_of_nonneg_left (by norm_num) b0 b3
      have low : 0.03 / (2 * βc) * (1 / (4 * κ)) ^ (n₁ + 34) * x ^ 2 ≤ M2 := by
        rw [lv]
        refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans l2)
        rw [mul_assoc, ← pow_add]; congr 2; ring
      have s : Real.sqrt (0.03 / (2 * βc) * (1 / (4 * κ)) ^ (n₁ + 34)) * x ≤ Real.sqrt M2 := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow, Real.sq_sqrt (by positivity)]; exact low
      calc min c1 c3 * t ^ (γ / 4) ≤ c3 * t ^ (γ / 4) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = Real.sqrt (0.03 / (2 * βc) * (1 / (4 * κ)) ^ (n₁ + 34)) * (C₁ ^ (γ / 4) * t ^ (γ / 4)) := by rw [hc3]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left pw1 (Real.sqrt_nonneg _)).trans s
    · have pw1 : x ≤ (C₂ * t) ^ (γ / 4) := Real.rpow_le_rpow x0.le u2 (by positivity)
      rw [Real.mul_rpow C₂0.le t0.le] at pw1
      have h1 : Kc κ 3.05 / (βc + t) ≤ Kc κ 3.05 / βc := div_le_div_of_nonneg_left Kc0.le hβ (by linarith)
      have up : M2 ≤ Kc κ 3.05 / βc * x ^ 2 := by
        rw [lv]
        have h2 : (1 / (4 * κ)) ^ (n₁ + N) ≤ (1 / (4 * κ)) ^ N := pow_le_pow_of_le_one z0.le z1 (by omega)
        exact l3.trans (mul_le_mul h1 h2 (by positivity) (by positivity))
      have s : Real.sqrt M2 ≤ Real.sqrt (Kc κ 3.05 / βc) * x := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]; exact up
      calc Real.sqrt M2 ≤ Real.sqrt (Kc κ 3.05 / βc) * (C₂ ^ (γ / 4) * t ^ (γ / 4)) :=
            s.trans (mul_le_mul_of_nonneg_left pw1 (Real.sqrt_nonneg _))
        _ = c4 * t ^ (γ / 4) := by rw [hc4]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end

end Dyson.GT

end

/-! ## 60. General atoms: a magnet between two others -/

section

open Finset Filter Topology MeasureTheory
open scoped BigOperators Nat

namespace Dyson.GT
open Dyson.Num Dyson.Ord

variable {κ : ℝ} [kf : Fact (0 < κ ∧ κ ^ 3 = 1 / 32)]

section
variable (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) {g : ℕ → ℝ} (ig : (frame h0 h).In g) (hg : step κ g = g) (a : Law) {βc : ℝ} (hβ : 0 < βc) {n₁ : ℕ}
  (hcl : ∀ n, nr (pw σ) (hh κ a βc (n₁ + n) - g) ≤ 0.0000005)

include h0 h ig hg hβ hcl in
set_option maxHeartbeats 2000000 in
/-- Take any small number `x`. On every late level there is a magnet, colder or warmer than the critical one as one likes, whose
distance from the critical one is `x` in the growing direction; then the first moments differ by at least `x / 2`. -/
theorem approach {lo hi : ℝ → ℝ} (cl : Continuous lo) (ch : Continuous hi) (h00 : lo 0 = βc) (h01 : hi 0 = βc)
    (hp : ∀ t > 0, lo t < hi t ∧ (lo t = βc ∨ hi t = βc) ∧ hi t - lo t = t) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 0.000001) :
    ∃ N, ∀ n ≥ N, ∃ t > 0, t ≤ βc / 2
      ∧ nr (pw σ) (hh κ a (hi t) (n₁ + n) - hh κ a (lo t) (n₁ + n)) ≤ 17 * x
      ∧ x / 2 ≤ hh κ a (hi t) (n₁ + n) 1 - hh κ a (lo t) (n₁ + n) 1 := by
  set F := frame h0 h with hF
  let S := setting h0 h ig hg
  let R := rates h0 h
  have hcl' : ∀ n, nr (pw F.σ) (hh κ a βc (n₁ + n) - g) ≤ S.η / 2 := fun n => by
    refine (hcl n).trans ?_
    change (0.0000005 : ℝ) ≤ 0.000001 / 2; norm_num
  obtain ⟨n₀, t₂, c₁, c₂, t20, t21, c10, -, ent⟩ := entry R S a hβ hcl'
  obtain ⟨t₃, t30, t31, lst⟩ := last R S a hβ hcl' 0
  obtain ⟨t₄, t40, t41, sty⟩ := stay_in S a hβ hcl' n₀
  obtain ⟨C, C0, hC⟩ := diff_up_all (F := F) a (2 * βc) n₁ n₀
  have Ls0 : 0 ≤ F.Ls := F.hLs0
  set K := F.Ls * C + 1 with hK
  have K0 : 0 < K := by positivity
  set t₁ := min (min t₂ t₃) (min t₄ (x / K)) / 2 with ht₁
  have m0 : 0 < min (min t₂ t₃) (min t₄ (x / K)) := lt_min (lt_min t20 t30) (lt_min t40 (div_pos x0 K0))
  have t10 : 0 < t₁ := by linarith
  have l2 : t₁ < t₂ := by linarith [min_le_left (min t₂ t₃) (min t₄ (x / K)), min_le_left t₂ t₃]
  have l3 : t₁ < t₃ := by linarith [min_le_left (min t₂ t₃) (min t₄ (x / K)), min_le_right t₂ t₃]
  have l4 : t₁ < t₄ := by linarith [min_le_right (min t₂ t₃) (min t₄ (x / K)), min_le_left t₄ (x / K)]
  have l5 : t₁ < x / K := by linarith [min_le_right (min t₂ t₃) (min t₄ (x / K)), min_le_right t₄ (x / K)]
  have pr : ∀ {t t'}, 0 < t → t < t' → t' ≤ βc / 2 → Pair βc (lo t) (hi t) t' := fun {t t'} a1 a2 a3 =>
    ⟨(hp t a1).1, (hp t a1).2.1, by rw [(hp t a1).2.2]; exact a2, a3⟩
  let D : ℝ → ℕ → ℕ → ℝ := fun t j => hh κ a (hi t) (n₁ + j) - hh κ a (lo t) (n₁ + j)
  let ξ : ℕ → ℝ → ℝ := fun j t => F.L (D t j)
  have cξ : ∀ j, Continuous (ξ j) := fun j => by
    change Continuous fun t => ∑ m ∈ range F.N, F.ell m * (hh κ a (hi t) (n₁ + j) m - hh κ a (lo t) (n₁ + j) m)
    exact continuous_finsetSum _ fun m _ => continuous_const.mul
      (((hh_continuous κ a (n₁ + j) m).comp ch).sub ((hh_continuous κ a (n₁ + j) m).comp cl))
  have ξ0 : ∀ j, ξ j 0 = 0 := fun j => by
    change F.L (hh κ a (hi 0) (n₁ + j) - hh κ a (lo 0) (n₁ + j)) = 0
    rw [h00, h01, sub_self]; unfold Frame.L; simp
  -- the critical magnet stays well inside
  have crit : ∀ j, |F.L (hh κ a βc (n₁ + j) - bb)| ≤ 0.000001 := fun j =>
    (near_in h0 h ig hg (hh_good h0 a hβ.le _) (hh_zero a βc _) ((hcl j).trans (by norm_num))).2
  have critIn : ∀ j, F.In (hh κ a βc (n₁ + j)) := fun j =>
    (near_in h0 h ig hg (hh_good h0 a hβ.le _) (hh_zero a βc _) ((hcl j).trans (by norm_num))).1
  -- one more step inside
  have more : ∀ t, 0 < t → t ≤ βc / 2 → ∀ j, F.In (hh κ a (lo t) (n₁ + j)) → F.In (hh κ a (hi t) (n₁ + j)) → |ξ (j + 1) t| ≤ 0.000003 →
      F.In (hh κ a (lo t) (n₁ + (j + 1))) ∧ F.In (hh κ a (hi t) (n₁ + (j + 1))) := by
    intro t t0 tt j i1 i2 hξ
    obtain ⟨p1, p2, p3⟩ := hp t t0
    have go : ∀ β', 0 < β' → F.In (hh κ a β' (n₁ + j)) → |F.L (hh κ a β' (n₁ + (j + 1)) - hh κ a βc (n₁ + (j + 1)))| ≤ 0.000003 →
        F.In (hh κ a β' (n₁ + (j + 1))) := by
      intro β' b0 i hd
      have e := hh_step a F b0.le (n₁ + j)
      have e2 : hh κ a β' (n₁ + (j + 1)) = step κ (hh κ a β' (n₁ + j)) := e
      rw [e2]
      refine Frame.step_in i ?_
      rw [← e2, show hh κ a β' (n₁ + (j + 1)) - F.bb = (hh κ a β' (n₁ + (j + 1)) - hh κ a βc (n₁ + (j + 1)))
        + (hh κ a βc (n₁ + (j + 1)) - bb) by change _ = _ + (_ - F.bb); abel, F.L_add]
      have t1 := abs_add_le (F.L (hh κ a β' (n₁ + (j + 1)) - hh κ a βc (n₁ + (j + 1)))) (F.L (hh κ a βc (n₁ + (j + 1)) - bb))
      have t2 := crit (j + 1)
      change _ ≤ (0.000004 : ℝ)
      norm_num at t1 t2 hd ⊢; linarith
    have hξ' : |F.L (hh κ a (hi t) (n₁ + (j + 1)) - hh κ a (lo t) (n₁ + (j + 1)))| ≤ 0.000003 := hξ
    rcases p2 with e | e
    · refine ⟨by rw [e]; exact critIn _, go _ (by linarith) i2 ?_⟩
      rw [e] at hξ'; exact hξ'
    · refine ⟨go _ (by linarith) i1 ?_, by rw [e]; exact critIn _⟩
      rw [e] at hξ'
      have : F.L (hh κ a (lo t) (n₁ + (j + 1)) - hh κ a βc (n₁ + (j + 1)))
          = -F.L (hh κ a βc (n₁ + (j + 1)) - hh κ a (lo t) (n₁ + (j + 1))) := by rw [F.L_sub, F.L_sub]; ring
      rw [this, abs_neg]; exact hξ'
  -- the pair at t₁ separates
  obtain ⟨N, -, inn, out⟩ := lst (lo t₁) (hi t₁) (pr t10 l3 t31)
  have sep : 0.000003 < |ξ (N + 1) t₁| := by
    by_contra! hc
    exact out (more t₁ t10 (by linarith) N (inn N le_rfl).1 (inn N le_rfl).2 hc)
  have pos : ∀ t, 0 < t → t ≤ βc / 2 → ∀ j, 0 ≤ ξ j t := fun t t0 tt j => by
    obtain ⟨p1, p2, p3⟩ := hp t t0
    have b0 : 0 < lo t := by rcases p2 with e | e <;> linarith
    have m := hh_mono h0 a b0.le p1.le (n₁ + j)
    have := S.low (D t j) fun l => by change 0 ≤ hh κ a (hi t) (n₁ + j) l - hh κ a (lo t) (n₁ + j) l; linarith [m l]
    have m1 := m 1
    have : S.c * (hh κ a (hi t) (n₁ + j) 1 - hh κ a (lo t) (n₁ + j) 1) ≤ ξ j t := this
    exact le_trans (mul_nonneg S.hc.le (by linarith)) this
  refine ⟨max (N + 1) (n₀ + 23), fun n hn => ?_⟩
  have n1 : N + 1 ≤ n := (le_max_left _ _).trans hn
  have n2 : n₀ + 23 ≤ n := (le_max_right _ _).trans hn
  -- the first pair that reaches the distance x
  let A : Set ℝ := {t | t ∈ Set.Icc 0 t₁ ∧ ∃ j ∈ range (n + 1), x ≤ ξ j t}
  have Ac : IsClosed A := by
    have : A = Set.Icc 0 t₁ ∩ ⋃ j ∈ (range (n + 1) : Finset ℕ), {t | x ≤ ξ j t} := by
      ext t; simp only [A, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
    rw [this]
    exact isClosed_Icc.inter ((finite_toSet _).isClosed_biUnion fun j _ => isClosed_le continuous_const (cξ j))
  have Ane : A.Nonempty := ⟨t₁, ⟨t10.le, le_rfl⟩, N + 1, mem_range.2 (by omega), by
    have := pos t₁ t10 (by linarith) (N + 1)
    rw [abs_of_nonneg this] at sep; norm_num at sep x1 ⊢; linarith⟩
  have Ab : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
  set t := sInf A with htd
  obtain ⟨⟨tge, tle⟩, j, hj, hjx⟩ : t ∈ A := Ac.csInf_mem Ane Ab
  have tp : 0 < t := by
    rcases tge.eq_or_lt with e | e
    · rw [← e, ξ0] at hjx; linarith
    · exact e
  have tβ : t ≤ βc / 2 := by linarith
  have le_x : ∀ i ≤ n, ξ i t ≤ x := by
    intro i hi'
    by_contra! hc
    have ev := ((cξ i).tendsto t).eventually (lt_mem_nhds hc)
    obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff.1 ev
    have m1 : 0 < min ε t := lt_min e0 tp
    have mem : t - min ε t / 2 ∈ A := by
      refine ⟨⟨by linarith [min_le_right ε t], by linarith⟩, i, mem_range.2 (by omega), le_of_lt (he ?_)⟩
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]; linarith [min_le_left ε t]
    linarith [csInf_le Ab mem]
  have pt := pr tp (tle.trans_lt l2) t21
  have pt4 := pr tp (tle.trans_lt l4) t41
  -- both magnets stay inside
  have inside : ∀ i ≤ n, F.In (hh κ a (lo t) (n₁ + i)) ∧ F.In (hh κ a (hi t) (n₁ + i)) := by
    intro i
    induction i with
    | zero => intro _; exact sty _ _ pt4 0 (Nat.zero_le _)
    | succ i ih =>
      intro hi'
      obtain ⟨i1, i2⟩ := ih (by omega)
      refine more t tp tβ i i1 i2 ?_
      rw [abs_of_nonneg (pos t tp tβ _)]
      have := le_x (i + 1) hi'
      norm_num at x1 ⊢; linarith
  obtain ⟨b1, b2, b3⟩ := pt.bounds hβ
  have hi0 : 0 < hi t := b2.trans pt.1
  obtain ⟨cone0, -, -⟩ := ent _ _ pt
  -- the cone from the level n₀ on
  have cone : ∀ i m, n₀ + i + m ≤ n → R.a * nr F.u (F.P (D t (n₀ + i))) < ξ (n₀ + i) t →
      R.a * nr F.u (F.P (D t (n₀ + i + m))) < ξ (n₀ + i + m) t ∧ R.μ ^ m * ξ (n₀ + i) t ≤ ξ (n₀ + i + m) t := by
    intro i m hm hc
    have s := Frame.stay R (b := fun j => hh κ a (hi t) (n₁ + (n₀ + i) + j)) (b' := fun j => hh κ a (lo t) (n₁ + (n₀ + i) + j)) (m := m)
      (fun j hj => by have := (inside (n₀ + i + j) (by omega)).2; rwa [← add_assoc] at this)
      (fun j hj => by have := (inside (n₀ + i + j) (by omega)).1; rwa [← add_assoc] at this)
      (fun j _ => hh_step a F hi0.le _) (fun j _ => hh_step a F b2.le _) hc m le_rfl
    have e : n₁ + (n₀ + i) + m = n₁ + (n₀ + i + m) := by omega
    simp only [e] at s
    exact s
  have cone1 : ∀ i, n₀ + i ≤ n → R.a * nr F.u (F.P (D t (n₀ + i))) < ξ (n₀ + i) t := fun i hi' =>
    (cone 0 i (by simpa using hi') cone0).1
  have μ1 : (1 : ℝ) ≤ R.μ := by change (1 : ℝ) ≤ 1.33; norm_num
  -- the distance x is reached at the last level
  have last_x : ξ n t = x := by
    refine le_antisymm (le_x n le_rfl) ?_
    have hj' : j ≤ n := by have := mem_range.1 hj; omega
    rcases Nat.lt_or_ge j n₀ with hl | hl
    · exfalso
      have gD : Gd (pw F.σ) (D t j) := (hh_good' a hi0.le _).sub F.pw0 (hh_good' a b2.le _)
      have u1 := (le_abs_self _).trans (F.hLs _ gD)
      have u2 := mul_le_mul_of_nonneg_left (hC j hl.le (lo t) (hi t) b2.le pt.1.le b3) Ls0
      rw [(hp t tp).2.2] at u2
      have u3 : ξ j t ≤ F.Ls * (C * t) := le_trans u1 u2
      have u4 : t * K < x := (lt_div_iff₀ K0).1 (tle.trans_lt l5)
      rw [hK] at u4
      nlinarith
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hl
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj'
      have c := (cone i m le_rfl (cone1 i (by omega))).2
      have p0 := pos t tp tβ (n₀ + i)
      have : ξ (n₀ + i) t ≤ R.μ ^ m * ξ (n₀ + i) t := le_mul_of_one_le_left p0 (one_le_pow₀ μ1)
      linarith
  -- the direction becomes good
  have good : ∀ i, n₀ + i ≤ n → nr F.u (F.P (D t (n₀ + i))) ≤ (1.9 + 98.1 * 0.74 ^ i) * ξ (n₀ + i) t := by
    intro i
    induction i with
    | zero =>
      intro _
      have c := cone1 0 (by omega)
      change (0.01 : ℝ) * _ < _ at c
      norm_num at c ⊢; linarith
    | succ i ih =>
      intro hi'
      have i1 := ih (by omega)
      have c := (Frame.contract (inside (n₀ + i) (by omega)).2 (inside (n₀ + i) (by omega)).1).2
      rw [← hh_step a F hi0.le, ← hh_step a F b2.le] at c
      change nr F.u (F.P (D t (n₀ + i + 1))) ≤ 0.97808 * nr F.u (F.P (D t (n₀ + i))) + 0.6605 * |ξ (n₀ + i) t| at c
      rw [abs_of_nonneg (pos t tp tβ _)] at c
      have gr := (cone i 1 (by omega) (cone1 i (by omega))).2
      change (1.33 : ℝ) ^ 1 * _ ≤ _ at gr
      rw [pow_one] at gr
      change nr F.u (F.P (D t (n₀ + i + 1))) ≤ (1.9 + 98.1 * 0.74 ^ (i + 1)) * ξ (n₀ + i + 1) t
      have q0 : (0 : ℝ) < 0.74 ^ i := by positivity
      have q1 : (0 : ℝ) ≤ 1.9 + 98.1 * 0.74 ^ (i + 1) := by positivity
      have t1 := mul_le_mul_of_nonneg_left gr q1
      have p0 := pos t tp tβ (n₀ + i)
      have t2 : 0 ≤ 0.74 ^ i * ξ (n₀ + i) t := by positivity
      rw [pow_succ] at t1 ⊢
      norm_num at c i1 t1 t2 ⊢
      nlinarith
  obtain ⟨i, rfl⟩ : ∃ i, n = n₀ + i := Nat.exists_eq_add_of_le (by omega)
  have Y2 : nr F.u (F.P (D t (n₀ + i))) ≤ 2 * x := by
    have g1 := good i le_rfl
    rw [last_x] at g1
    have : (0.74 : ℝ) ^ i ≤ 0.74 ^ 23 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have e : (98.1 : ℝ) * 0.74 ^ 23 ≤ 0.1 := by norm_num
    nlinarith
  have gD : Gd (pw F.σ) (D t (n₀ + i)) := (hh_good' a hi0.le _).sub F.pw0 (hh_good' a b2.le _)
  refine ⟨t, tp, tβ, ?_, ?_⟩
  · have s := F.size_le gD
    have : F.L (D t (n₀ + i)) = x := last_x
    rw [this, abs_of_pos x0] at s
    change nr (pw σ) _ ≤ x * 14.157 + _ at s
    change nr (pw σ) (D t (n₀ + i)) ≤ _
    norm_num at s Y2 ⊢; linarith
  · have c := coord F.u0 (F.good_u (F.good_P gD)) 1
    have e : D t (n₀ + i) 1 = x * vv 1 + F.P (D t (n₀ + i)) 1 := by
      have := congrFun (F.split (D t (n₀ + i))) 1
      have hx : F.L (D t (n₀ + i)) = x := last_x
      rw [hx] at this; exact this
    change x / 2 ≤ D t (n₀ + i) 1
    have u1 : F.u 1 = 6.8112 := uu_one
    rw [u1] at c
    have v1 := vv_one
    have b := (abs_le.1 (show |F.P (D t (n₀ + i)) 1| ≤ 0.3 * x by norm_num at c ⊢; linarith)).1
    rw [e]
    have := mul_le_mul_of_nonneg_left v1 x0.le
    norm_num at b this ⊢; linarith

end

/-- **The common limit and the common exponents** for general atoms. -/
theorem reference (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) : ∃ (W : ℕ → ℝ) (γ : ℝ), (0.716 < W 1 ∧ W 1 < 0.719 ∧ 2.49 * W 1 ^ 2 < W 2 ∧ W 2 < 2.51 * W 1 ^ 2)
    ∧ (1.299140729 < γ ∧ γ < 1.299140731)
    ∧ (∃ β, 1.17903017044625 < β ∧ β < 1.17903017044629 ∧ ∀ n, (frame h0 h).In (Dyson.hh κ ![1, -1] β (58 + n)))
    ∧ ∀ (a : Law) {β : ℝ} (_ : 0 < β) (N₀ : ℕ), (∀ n, (frame h0 h).In (hh κ a β (N₀ + n))) → Transition κ a W γ β := by
  have s0 : ∀ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i ^ 2 = ((1 : ℕ) : ℝ) := by intro i; fin_cases i <;> norm_num
  have t0 : ∀ i, (![1, -1] : Fin 2 → ℝ) (rev 2 i) = -(![1, -1] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> simp [rev]
  obtain ⟨β, h1, h2, h3⟩ := exists_critical h0 h (by norm_num) ![1, -1] (fun _ => 1) s0 t0 (by norm_num) (by norm_num)
    (by intro i _; norm_num) good_ising
  have p : 0 < β := lt_of_lt_of_le (by norm_num) h1
  set b : ℕ → ℕ → ℝ := fun n => Dyson.hh κ ![1, -1] β (58 + n) with hb
  have sb : ∀ n, b (n + 1) = step κ (b n) := fun n => Dyson.hh_succ h0 hσ (hs h0 h) _ (rev 2) t0 p.le (58 + n)
  choose w hw using has_limit h0 h h3 sb
  obtain ⟨w1, w2⟩ := limit_bounds h0 h h3 hw
  have w1p : 0 < w 1 := by linarith [w1.1]
  obtain ⟨g, ig, hg⟩ := Frame.fixed (rates h0 h) h3 sb
  obtain ⟨vs, l, dvs, ev, hl, -⟩ := Frame.eigen (rates h0 h) ig
  obtain ⟨l1, l2⟩ := growth_factor h0 h ig hg dvs ev
  have W1 : 0 < (fun l => 2 ^ l * l ! * w l : ℕ → ℝ) 1 := by simpa using w1p
  refine ⟨fun l => 2 ^ l * l ! * w l, Real.log (1 / (2 * κ)) / Real.log l, ?_, gamma_bounds h0 h l1 l2,
    ⟨β, lt_of_lt_of_le (by norm_num) h1, lt_of_le_of_lt h2 (by norm_num), h3⟩, ?_⟩
  · norm_num [Nat.factorial] at w1 w2 ⊢
    refine ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩
  · intro a β' hβ' N₀ hin
    have lim := magnet_from h0 h a hβ' hin h3 sb hw
    refine transition h0 h a W1 hβ' lim (fun β'' hβ'' lim' => ?_) (power_laws_from h0 h ig hg dvs ev hl a hβ' hin)
    exact unique_temperature a (w := 2 ^ 1 * 1 ! * w 1) (by simpa using w1p) hβ'' hβ' (lim' 1) (lim 1)

section
variable (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) {W : ℕ → ℝ} {γ : ℝ}
include h0 h

theorem cold_first (a : Law) {βc : ℝ} (T : Transition κ a W γ βc) (h1 : 0 < βc) {β : ℝ} (hb : βc < β) :
    Tendsto (fun n => hh κ a β n 1) atTop atTop := by
  obtain ⟨M, M0, -, hM⟩ := T.2.2.2.1 β hb
  have κl := Num.κ_ge h0 h
  have g : Tendsto (fun n : ℕ => (4 * κ) ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by linarith)
  have b0 : 0 < β := h1.trans hb
  refine ((g.atTop_mul_pos (pow_pos M0 2) hM).const_mul_atTop (by positivity : 0 < β / 2)).congr fun n => ?_
  have e := G.hh_one (κ := κ) a b0 n
  rw [per_atom, show (4 * κ) ^ n = 2 ^ n * 2 ^ n * κ ^ n by rw [← mul_pow, ← mul_pow]; norm_num, one_div, inv_pow]
  have p : (0 : ℝ) < 2 ^ n := by positivity
  rw [show hh κ a β n 1 = (2 * hh κ a β n 1) / 2 by ring, e]
  field_simp

theorem warm_first (a : Law) {βc : ℝ} (T : Transition κ a W γ βc) {β : ℝ} (b0 : 0 < β) (hb : β < βc) :
    Tendsto (fun n => hh κ a β n 1) atTop (𝓝 0) := by
  obtain ⟨⟨χ, hχ⟩, -⟩ := T.2.1 β b0 hb
  have κu := Num.κ_le h0 h
  have g : Tendsto (fun n : ℕ => (2 * κ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by linarith)
  have t := (g.mul hχ).const_mul (β / 2)
  rw [zero_mul, mul_zero] at t
  refine t.congr fun n => ?_
  have e := G.hh_one (κ := κ) a b0 n
  have p : (0 : ℝ) < 2 ^ n := by positivity
  rw [show hh κ a β n 1 = (2 * hh κ a β n 1) / 2 by ring, e, mul_pow]
  field_simp

end

end Dyson.GT

end

/-! ## 61. General atoms: what lies between two critical magnets reaches the region -/

section

open Finset Filter Topology MeasureTheory
open scoped BigOperators Nat

namespace Dyson.GT
open Dyson.Num Dyson.Ord

variable {κ : ℝ} [kf : Fact (0 < κ ∧ κ ^ 3 = 1 / 32)]

/-- the generating function of the moments is a Gaussian integral -/
theorem phi_eq (a : Law) (β : ℝ) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ σ) :
    Integrable (fun v => Real.exp (-v ^ 2 / 2) * Pn κ a β n (Real.sqrt s * v))
      ∧ ∑' l, s ^ l * hh κ a β n l = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ v, Real.exp (-v ^ 2 / 2) * Pn κ a β n (Real.sqrt s * v) := by
  have k := G.k0 (κ := κ)
  have s2 : s ≤ 1.72 := by unfold σ at hs1; norm_num at hs1 ⊢; linarith
  obtain ⟨B, B0, hR, hB⟩ := G.Pn_le (κ := κ) a β n
  obtain ⟨B', hB'⟩ := G.ap_bound (κ := κ) a (s := 2) (by norm_num) β n
  have dom : ∀ P : ℝ → ℝ, (∀ t, 0 ≤ P t) → (∀ t, P t ≤ B * Real.exp (t ^ 2 / 4)) → ∀ v,
      ‖Real.exp (-v ^ 2 / 2) * P (Real.sqrt s * v)‖ ≤ B * Real.exp (-(0.07 * v ^ 2)) := by
    intro P P0 hP v
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (P0 _))]
    calc _ ≤ Real.exp (-v ^ 2 / 2) * (B * Real.exp ((Real.sqrt s * v) ^ 2 / 4)) := mul_le_mul_of_nonneg_left (hP _) (Real.exp_pos _).le
      _ = B * (Real.exp (-v ^ 2 / 2) * Real.exp (s * v ^ 2 / 4)) := by rw [mul_pow, Real.sq_sqrt hs]; ring
      _ ≤ _ := by
          rw [← Real.exp_add]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) B0.le
          nlinarith [sq_nonneg v]
  have ib : Integrable fun v : ℝ => B * Real.exp (-(0.07 * v ^ 2)) := by
    simpa using (Phi.gaussI 0 (r := 0.07) (by norm_num)).const_mul B
  have c := G.Pn_cont (κ := κ) a β n
  have p0 := fun t => (G.Pn_pos (κ := κ) a β n t).le
  have i1 : Integrable (fun v => Real.exp (-v ^ 2 / 2) * Pn κ a β n (Real.sqrt s * v)) :=
    Integrable.mono' ib (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall (dom _ p0 hB))
  refine ⟨i1, ?_⟩
  -- the finite lists
  have fin : ∀ R, ∑' l, s ^ l * G.ap κ a R β n l = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ v, Real.exp (-v ^ 2 / 2) * G.Pr κ a R β n (Real.sqrt s * v) := by
    intro R
    have h := (Ord.phi_eq (κ := κ) (β := |β|) k.le (abs_nonneg β) (a.a R) n hs).2
    rw [Ps_zero] at h
    exact h.tsum_eq
  have l1 : Tendsto (fun R => ∑' l, s ^ l * G.ap κ a R β n l) atTop (𝓝 (∑' l, s ^ l * hh κ a β n l)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun l => B' * (1.72 / 2 : ℝ) ^ l)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left B') (fun l => (G.ap_lim a β n l).const_mul _)
      (Eventually.of_forall fun R l => ?_)
    have f0 := G.ap_nonneg (κ := κ) a R β n l
    have c := (coord (fun l => G.pw0 (s := 2) two_pos l) (hB' R).1 l).trans (hB' R).2
    rw [abs_of_nonneg f0] at c
    rw [Real.norm_of_nonneg (by positivity)]
    have c2 : G.ap κ a R β n l ≤ B' / 2 ^ l := by rw [le_div_iff₀ (by positivity)]; unfold pw at c; linarith
    calc _ ≤ 1.72 ^ l * (B' / 2 ^ l) := mul_le_mul (pow_le_pow_left₀ hs s2 l) c2 f0 (by positivity)
      _ = _ := by rw [div_pow]; ring
  have l2 : Tendsto (fun R => ∫ v, Real.exp (-v ^ 2 / 2) * G.Pr κ a R β n (Real.sqrt s * v)) atTop
      (𝓝 (∫ v, Real.exp (-v ^ 2 / 2) * Pn κ a β n (Real.sqrt s * v))) := by
    refine tendsto_integral_of_dominated_convergence (fun v => B * Real.exp (-(0.07 * v ^ 2))) (fun R => ?_) ib
      (fun R => Eventually.of_forall (dom _ (fun t => (G.Pr_le a k R β n t).1) (hR R))) (Eventually.of_forall fun v => (G.Pr_lim a β n _).const_mul _)
    have c : Continuous (G.Pr κ a R β n) := (Ps_continuous _ _).div_const _
    exact Continuous.aestronglyMeasurable (by fun_prop)
  exact tendsto_nhds_unique l1 (by simp only [fin]; exact l2.const_mul _)

/-- ordered quotients give ordered generating functions -/
theorem phi_le (a a' : Law) {β β' : ℝ} {n n' : ℕ} (h : RiseOn (Pn κ a' β' n') (Pn κ a β n)) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ σ) :
    ∑' l, s ^ l * hh κ a β n l ≤ ∑' l, s ^ l * hh κ a' β' n' l := by
  obtain ⟨i1, s1⟩ := phi_eq (κ := κ) a β n hs hs1
  obtain ⟨i2, s2⟩ := phi_eq (κ := κ) a' β' n' hs hs1
  rw [s1, s2]
  refine mul_le_mul_of_nonneg_left (integral_mono i1 i2 fun v => ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (G.value_of_rise a a' h _) (Real.exp_pos _).le

section
variable (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) (a aI aW : Law) {bI bW : ℝ} (hI : 0 < bI) (hW : 0 < bW) {NI NW : ℕ}
  (inI : ∀ n, (frame h0 h).In (hh κ aI bI (NI + n))) (inW : ∀ n, (frame h0 h).In (hh κ aW bW (NW + n)))

include h0 h hI hW inI inW in
/-- **The sandwich.** After `N` doublings the magnet `a` lies between two critical magnets on every level. Then it reaches the region of the
common limit and stays there. -/
theorem into_region {βc : ℝ} (hβ : 0 < βc) (N : ℕ) (humpI : ∀ b, 0 < b → ∀ n, HumpOn (Pn κ aI b n) (Pn κ a βc n))
    {δ : ℝ} (δ0 : 0 < δ) (humpW : ∀ b, bW < b → b < bW + δ → ∀ n, HumpOn (Pn κ a βc (N + n)) (Pn κ aW b n))
    (hs1 : ∀ n, hh κ a βc n 1 ≤ hh κ aI bI n 1) (hs2 : ∀ n, hh κ aW bW n 1 ≤ hh κ a βc (N + n) 1) :
    ∃ N₀, ∀ n, (frame h0 h).In (hh κ a βc (N₀ + n)) := by
  obtain ⟨g, ig, hg⟩ := Frame.fixed (rates h0 h) (b := fun n => hh κ aI bI (NI + n)) inI fun n => rfl
  have cI := Frame.to_fixed (rates h0 h) ig hg (b := fun n => hh κ aI bI (NI + n)) inI fun n => rfl
  have cW := Frame.to_fixed (rates h0 h) ig hg (b := fun n => hh κ aW bW (NW + n)) inW fun n => rfl
  have z := geom_zero (q := (0.985 : ℝ)) (by norm_num) (by norm_num) (rates h0 h).C
  have dI : Tendsto (fun n => nr (pw σ) (hh κ aI bI n - g)) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat NI]
    refine squeeze_zero (fun n => nr_nonneg (pw_pos hσ)) (fun n => ?_) z
    rw [add_comm n NI]; exact cI n
  have dW : Tendsto (fun n => nr (pw σ) (hh κ aW bW n - g)) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat NW]
    refine squeeze_zero (fun n => nr_nonneg (pw_pos hσ)) (fun n => ?_) z
    rw [add_comm n NW]; exact cW n
  obtain ⟨n₁, hn₁⟩ := ((dI.eventually_le_const (show (0 : ℝ) < 0.0000005 by norm_num)).and
    (dW.eventually_le_const (show (0 : ℝ) < 0.0000005 by norm_num))).exists_forall_of_atTop
  have gI := fun n => hh_good h0 aI hI.le n
  have gW := fun n => hh_good h0 aW hW.le n
  have ga := fun n => hh_good h0 a hβ.le n
  have g0 : ∀ l, 0 ≤ g l := by
    intro l
    refine ge_of_tendsto' (f := fun n => hh κ aI bI n l) (x := atTop) ?_ fun n => hh_nonneg h0 _ hI.le n l
    have : Tendsto (fun n => hh κ aI bI n l - g l) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) dI
      have c := coord (pw_pos hσ) ((gI n).sub (pw_pos hσ) ig.1) l
      have : 1 ≤ pw σ l := by unfold pw; exact one_le_pow₀ hσ
      exact (le_mul_of_one_le_left (abs_nonneg _) this).trans c
    simpa using this.add_const (g l)
  have dist : ∀ {f : ℕ → ℝ} {s : ℝ}, 0 ≤ s → s ≤ σ → Gd (pw σ) f → (∀ l, 0 ≤ f l) → |(∑' l, s ^ l * f l) - ∑' l, s ^ l * g l| ≤ nr (pw σ) (f - g) := by
    intro f s s0 s1 gf f0
    have sm : ∀ {f : ℕ → ℝ}, (∀ l, 0 ≤ f l) → Gd (pw σ) f → Summable fun l => s ^ l * f l := fun {f} f0 hf =>
      Summable.of_nonneg_of_le (fun l => mul_nonneg (by positivity) (f0 l)) (fun l => by
        rw [abs_of_nonneg (f0 l)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0 s1 l) (f0 l)) hf
    have gd := gf.sub (pw_pos hσ) ig.1
    rw [← (sm f0 gf).tsum_sub (sm g0 ig.1)]
    have le : ∀ l, |s ^ l * f l - s ^ l * g l| ≤ pw σ l * |(f - g) l| := fun l => by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0 s1 l) (abs_nonneg _)
    have sb : Summable fun l => |s ^ l * f l - s ^ l * g l| := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) le gd
    have t1 := norm_tsum_le_tsum_norm (f := fun l => s ^ l * f l - s ^ l * g l) (by simpa [Real.norm_eq_abs] using sb)
    simp only [Real.norm_eq_abs] at t1
    exact t1.trans (Summable.tsum_le_tsum le sb gd)
  have one : ∀ {f : ℕ → ℝ}, Gd (pw σ) (f - g) → |f 1 - g 1| ≤ nr (pw σ) (f - g) := fun {f} gf => by
    have c := coord (pw_pos hσ) gf 1
    have : 1 ≤ pw σ 1 := by unfold pw; exact one_le_pow₀ hσ
    exact (le_mul_of_one_le_left (abs_nonneg _) this).trans c
  have one' : ∀ {f f' : ℕ → ℝ} {gWW : Gd (pw σ) (f - f')}, |f 1 - f' 1| ≤ nr (pw σ) (f - f') := fun {f f'} {gf} => by
    have c := coord (pw_pos hσ) gf 1
    have : 1 ≤ pw σ 1 := by unfold pw; exact one_le_pow₀ hσ
    exact (le_mul_of_one_le_left (abs_nonneg _) this).trans c
  have dI' := (tendsto_add_atTop_iff_nat (f := fun n => nr (pw σ) (hh κ aI bI n - g)) N).2 dI
  -- the generating functions of the magnet lie between two others that are close to the limit
  have close : ∀ x, 0 < x → x ≤ 0.000001 → 100 * bW * x ≤ δ → ∀ᶠ n in atTop, ∀ s, 0 ≤ s → s ≤ σ →
      |(∑' l, s ^ l * hh κ a βc (N + n) l) - ∑' l, s ^ l * g l| ≤ 18 * x := by
    intro x x0 x1 xδ
    obtain ⟨N1, H1⟩ := approach h0 h ig hg aI hI (n₁ := n₁)
      (fun n => (hn₁ _ (Nat.le_add_right _ _)).1) (lo := fun t => bI - t) (hi := fun _ => bI)
      (continuous_const.sub continuous_id) continuous_const (sub_zero _) rfl
      (fun t t0 => ⟨by linarith, Or.inr rfl, by ring⟩) x0 x1
    obtain ⟨N2, H2⟩ := approach h0 h ig hg aW hW (n₁ := n₁)
      (fun n => (hn₁ _ (Nat.le_add_right _ _)).2) (lo := fun _ => bW) (hi := fun t => bW + t)
      continuous_const (continuous_const.add continuous_id) rfl (add_zero _)
      (fun t t0 => ⟨by linarith, Or.inl rfl, by ring⟩) x0 x1
    -- the neighbour of the wide magnet is close to it, because the distance is small
    filter_upwards [eventually_ge_atTop (n₁ + N1 + N2 + NW), dI'.eventually_le_const (show (0 : ℝ) < x / 8 by linarith),
      dW.eventually_le_const (show (0 : ℝ) < x / 8 by linarith)] with n n1 e1 e2 s s0 s1
    obtain ⟨m1, hm1⟩ := Nat.exists_eq_add_of_le (show n₁ ≤ N + n by omega)
    obtain ⟨m2, hm2⟩ := Nat.exists_eq_add_of_le (show n₁ ≤ n by omega)
    obtain ⟨t, t0, tb, P1, P2⟩ := H1 m1 (by omega)
    obtain ⟨t', t0', tb', Q1, Q2⟩ := H2 m2 (by omega)
    rw [← hm1] at P1 P2; rw [← hm2] at Q1 Q2
    rw [add_comm n N] at e1
    have bl : 0 < bI - t := by linarith
    have bu : 0 < bW + t' := by linarith
    have a1 := abs_le.1 ((one ((gI (N + n)).sub (pw_pos hσ) ig.1)).trans e1)
    have a2 := abs_le.1 ((one ((gW n).sub (pw_pos hσ) ig.1)).trans e2)
    have w1 := hs2 n; have w2 := hs1 (N + n)
    have td : t' < δ := by
      have f1 := first h0 h (inW (n - NW))
      rw [show NW + (n - NW) = n by omega] at f1
      have r := hh_ratio (κ := κ) aW h0 hW (show bW ≤ bW + t' by linarith) n
      have c := (one' (gWW := (hh_good h0 aW bu.le n).sub (pw_pos hσ) (gW n))).trans Q1
      have c2 := (abs_le.1 c).2
      have : t' * hh κ aW bW n 1 ≤ bW * (17 * x) := by nlinarith
      have : t' * 0.35 ≤ bW * (17 * x) := le_trans (mul_le_mul_of_nonneg_left (by norm_num at f1 ⊢; linarith) t0'.le) this
      nlinarith [mul_pos hW x0]
    -- the warm neighbour of the magnet with the spins 1, -1 lies below
    have r1 := G.rise_of_hump aI a (humpI (bI - t) bl (N + n)) (by linarith)
    -- the cold neighbour of the wide magnet lies above
    have r2 := G.rise_of_hump a aW (humpW (bW + t') (by linarith) (by linarith) n) (by linarith)
    have l1 := phi_le aI a r1 s0 s1
    have l2 := phi_le a aW r2 s0 s1
    have gP := hh_good h0 aI bl.le (N + n)
    have gQ := hh_good h0 aW bu.le n
    have d1 := dist s0 s1 gP (hh_nonneg h0 _ bl.le _)
    have d2 := dist s0 s1 gQ (hh_nonneg h0 _ bu.le _)
    have u1 : nr (pw σ) (hh κ aI (bI - t) (N + n) - g) ≤ 17 * x + x / 8 := by
      have t5 := nr_add_le (pw_pos hσ) (gP.sub (pw_pos hσ) (gI (N + n))) ((gI (N + n)).sub (pw_pos hσ) ig.1)
      have t6 := nr_sub_comm (pw σ) (hh κ aI (bI - t) (N + n)) (hh κ aI bI (N + n))
      rw [sub_add_sub_cancel] at t5
      linarith
    have u2 : nr (pw σ) (hh κ aW (bW + t') n - g) ≤ 17 * x + x / 8 := by
      have t := nr_add_le (pw_pos hσ) (gQ.sub (pw_pos hσ) (gW n)) ((gW n).sub (pw_pos hσ) ig.1)
      rw [sub_add_sub_cancel] at t
      linarith
    have v1 := abs_le.1 (d1.trans u1); have v2 := abs_le.1 (d2.trans u2)
    exact abs_le.2 ⟨by linarith [v1.1], by linarith [v2.2]⟩
  have lim : ∀ s, 0 ≤ s → s ≤ σ → Tendsto (fun n => ∑' l, s ^ l * hh κ a βc (N + n) l) atTop (𝓝 (∑' l, s ^ l * g l)) := by
    intro s s0 s1
    rw [Metric.tendsto_atTop']
    intro ε e0
    have m0 : 0 < min (min 0.000001 (δ / (100 * bW))) (ε / 36) := lt_min (lt_min (by norm_num) (by positivity)) (by linarith)
    obtain ⟨M, hM⟩ := (close _ m0 ((min_le_left _ _).trans (min_le_left _ _))
      (by have := (min_le_left (min 0.000001 (δ / (100 * bW))) (ε / 36)).trans (min_le_right _ _); rw [le_div_iff₀ (by positivity)] at this; linarith)).exists_forall_of_atTop
    refine ⟨M, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have := hM n hn.le s s0 s1
    have : min (min 0.000001 (δ / (100 * bW))) (ε / 36) ≤ ε / 36 := min_le_right _ _
    linarith
  have fin := scheffe hσ (fun n => hh_nonneg h0 a hβ.le (N + n)) g0 (fun n => ga (N + n)) ig.1 lim
  obtain ⟨N₀, hN₀⟩ := (fin.eventually_le_const (show (0 : ℝ) < 0.000001 by norm_num)).exists_forall_of_atTop
  refine ⟨N + N₀, fun n => ?_⟩
  rw [add_assoc]
  exact (Num.near_in h0 h ig hg (ga _) (hh_zero a βc _) (hN₀ _ (Nat.le_add_right _ _))).1

end
end Dyson.GT

end

/-! ## 62. General atoms: the critical temperature by comparison -/

section

open Finset Filter Topology MeasureTheory
open scoped BigOperators Nat

namespace Dyson.GT
open Dyson.Num Dyson.Ord

variable {κ : ℝ} [kf : Fact (0 < κ ∧ κ ^ 3 = 1 / 32)]

theorem exp_one_le : Real.exp 1 ≤ 2.8 := by
  have h := Real.exp_bound (x := 1) (by norm_num) (n := 5) (by norm_num)
  rw [abs_le] at h; norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith [h.2]

/-- at small `β` all moments are small, on every level -/
theorem small_beta (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) (a : Law) {c : ℝ} (c0 : 0 < c) : ∃ β > 0, ∀ n, hh κ a β n 1 ≤ c := by
  obtain ⟨C, C0, hC⟩ := G.smooth (κ := κ) a (s := σ) (by norm_num) 0 1
  have κu := κ_le h0 h; have κl := κ_ge h0 h
  set θ := min 0.006 (c / 2) with hθ
  have θ0 : 0 < θ := lt_min (by norm_num) (by linarith)
  have θ1 : θ ≤ 0.006 := min_le_left _ _
  have θ2 : θ ≤ c / 2 := min_le_right _ _
  set β := min 1 (θ / (C + 1)) with hβ
  have β0 : 0 < β := lt_min one_pos (by positivity)
  have β1 : β ≤ 1 := min_le_left _ _
  have β2 : β ≤ θ / (C + 1) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at β2
  refine ⟨β, β0, fun n => ?_⟩
  have ez0 : hh κ a 0 0 = ez := by
    funext l; change G.hz a 0 l = ez l
    unfold G.hz ez
    rcases eq_or_ne l 0 with rfl | hl
    · simp [G.Law.m0]
    · simp [hl]
  have start : excess σ (hh κ a β 0) ≤ θ := by
    have := hC 0 β le_rfl β0.le β1
    rw [ez0, sub_zero] at this
    refine le_trans this ?_; nlinarith
  have it := warm_iter (N := fun i => excess σ (hh κ a β i)) (k := 2 * κ) (θ := θ) (η := 0.01) (by positivity)
    (fun i => nr_nonneg (pw_pos hσ)) (fun i => warm_step h0 hσ (hs h0 h) (hh_zero a β i) (hh_nonneg h0 a β0.le i) (hh_good h0 a β0.le i))
    start (by norm_num) (by norm_num at θ1 ⊢; linarith) n
  have cc := coord (pw_pos hσ) ((hh_good (κ := κ) h0 a β0.le n).sub (pw_pos hσ) (ez_good _)) 1
  have e1 : (hh κ a β n - ez) 1 = hh κ a β n 1 := by change _ - ez 1 = _; rw [ez_pos one_ne_zero, sub_zero]
  have p1 : pw σ 1 = σ := by unfold pw; rw [pow_one]
  rw [e1, p1, abs_of_nonneg (hh_nonneg h0 a β0.le n 1)] at cc
  have x1 : (2 * κ) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  have x2 : Real.exp (θ / (2 * κ * 0.01)) ≤ 2.8 := by
    refine le_trans (Real.exp_le_exp.2 ?_) exp_one_le
    rw [div_le_one (by positivity)]; norm_num at θ1 ⊢; linarith
  have x3 : (2 * κ) ^ n * (θ * Real.exp (θ / (2 * κ * 0.01))) ≤ 1 * (θ * 2.8) :=
    mul_le_mul x1 (mul_le_mul_of_nonneg_left x2 θ0.le) (by positivity) one_pos.le
  have x4 : σ * hh κ a β n 1 ≤ θ * 2.8 := by
    have := cc.trans it; linarith
  unfold σ at x4; norm_num at x4 ⊢; nlinarith

/-- the critical magnet has a first moment that is never small -/
theorem floor (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) (aI : Law) {bI : ℝ} (hI : 0 < bI) {NI : ℕ} (inI : ∀ n, (frame h0 h).In (hh κ aI bI (NI + n))) :
    ∃ c > 0, ∀ n, c ≤ hh κ aI bI n 1 := by
  have fin : ∀ M : ℕ, ∃ c > 0, ∀ n < M, c ≤ hh κ aI bI n 1 := by
    intro M; induction M with
    | zero => exact ⟨1, one_pos, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
    | succ M ih =>
      obtain ⟨c, c0, hc⟩ := ih
      refine ⟨min c (hh κ aI bI M 1), lt_min c0 (G.hh_first_pos aI hI M), fun n hn => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hl | rfl
      · exact (min_le_left _ _).trans (hc n hl)
      · exact min_le_right _ _
  obtain ⟨c, c0, hc⟩ := fin NI
  refine ⟨min c 0.35, lt_min c0 (by norm_num), fun n => ?_⟩
  rcases lt_or_ge n NI with hl | hl
  · exact (min_le_left _ _).trans (hc n hl)
  · have := first h0 h (inI (n - NI)); rw [Nat.add_sub_cancel' hl] at this; exact (min_le_right _ _).trans this

section
variable (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) (a aI aW : Law) {W W' : ℕ → ℝ} {γ γ' bI bW : ℝ} (hI : 0 < bI) (hW : 0 < bW) {NI : ℕ}
  (inI : ∀ n, (frame h0 h).In (hh κ aI bI (NI + n))) (TI : Transition κ aI W γ bI) (TW : Transition κ aW W' γ' bW)

include h0 h hI hW inI TI TW in
/-- **The critical temperature.** Let `a` be a magnet that is, after `N` doublings, narrower than the magnets `aW` near their critical
point, as long as it is not much colder than the critical magnet `aI`. Then there is a temperature at which it lies between the two. -/
theorem caught (humpI : ∀ b, 0 < b → ∀ β, 0 < β → HumpOn (Pn κ aI b 0) (Pn κ a β 0)) {N : ℕ} {ε δ : ℝ} (ε0 : 0 < ε) (δ0 : 0 < δ)
    (narrow : ∀ β, 0 < β → (∀ n ≤ N, hh κ a β n 1 ≤ hh κ aI bI n 1 + ε) → ∀ b, 0 < b → |b - bW| < δ → HumpOn (Pn κ a β N) (Pn κ aW b 0)) :
    ∃ βc > 0, (∀ n, hh κ a βc n 1 ≤ hh κ aI bI n 1) ∧ (∀ n, hh κ aW bW n 1 ≤ hh κ a βc (N + n) 1)
      ∧ ∀ b, 0 < b → |b - bW| < δ → HumpOn (Pn κ a βc N) (Pn κ aW b 0) := by
  let Co : Set ℝ := {β | 0 < β ∧ ∃ n, hh κ aI bI n 1 < hh κ a β n 1}
  have up : ∀ β ∈ Co, ∀ β', β ≤ β' → β' ∈ Co := fun β ⟨b0, n, hn⟩ β' hb =>
    ⟨b0.trans_le hb, n, hn.trans_le (hh_mono h0 a b0.le hb n 1)⟩
  obtain ⟨c, c0, hc⟩ := floor h0 h aI hI inI
  obtain ⟨β₀, β0, hβ₀⟩ := small_beta h0 h a c0
  have low : ∀ β ∈ Co, β₀ < β := fun β hβ => by
    by_contra! hc'
    obtain ⟨-, n, hn⟩ := up β hβ β₀ hc'
    exact absurd ((hβ₀ n).trans (hc n)) (not_le.2 hn)
  have ne : Co.Nonempty := by
    have m1 := a.m1
    refine ⟨(bI * aI.m 1 + 1) / a.m 1, div_pos (by have := aI.m1; positivity) m1, 0, ?_⟩
    change G.hz aI bI 1 < G.hz a _ 1
    unfold G.hz
    have p : 0 < (bI * aI.m 1 + 1) / a.m 1 := div_pos (by have := aI.m1; positivity) m1
    rw [abs_of_pos hI, abs_of_pos p]; simp
    have : (bI * aI.m 1 + 1) / a.m 1 / 2 * a.m 1 = (bI * aI.m 1 + 1) / 2 := by field_simp
    rw [this]; linarith
  have bdd : BddBelow Co := ⟨β₀, fun β hβ => (low β hβ).le⟩
  set βc := sInf Co with hβc
  have bc0 : 0 < βc := β0.trans_le (le_csInf ne fun β hβ => (low β hβ).le)
  have above : ∀ β, βc < β → β ∈ Co := fun β hβ => by
    obtain ⟨β', h1, h2⟩ := exists_lt_of_csInf_lt ne hβ
    exact up β' h1 β h2.le
  have not : ∀ n, hh κ a βc n 1 ≤ hh κ aI bI n 1 := by
    intro n; by_contra! hn
    have ev := ((hh_continuous κ a n 1).tendsto βc).eventually (lt_mem_nhds hn)
    obtain ⟨e, e0, he⟩ := Metric.eventually_nhds_iff.1 ev
    have m : βc - min (e / 2) (βc / 2) ∈ Co := by
      refine ⟨by have := min_le_right (e / 2) (βc / 2); linarith, n, he ?_⟩
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (lt_min (by linarith) (by linarith))]
      have := min_le_left (e / 2) (βc / 2); linarith
    have := csInf_le bdd m
    have : 0 < min (e / 2) (βc / 2) := lt_min (by linarith) (by linarith)
    linarith
  refine ⟨βc, bc0, not, ?_, narrow βc bc0 fun n _ => by linarith [not n]⟩
  -- if it were warmer than the wide magnet at some level, then a little colder magnet would be warm and cold
  by_contra! hno
  obtain ⟨k, hk⟩ := hno
  have ev1 := ((hh_continuous κ a (N + k) 1).tendsto βc).eventually (gt_mem_nhds hk)
  have ev2 : ∀ᶠ β in 𝓝 βc, ∀ n ∈ Finset.range (N + 1), hh κ a β n 1 < hh κ aI bI n 1 + ε := by
    rw [Filter.eventually_all_finset]; intro n _
    exact ((hh_continuous κ a n 1).tendsto βc).eventually (gt_mem_nhds (by linarith [not n]))
  obtain ⟨e, e0, he⟩ := Metric.eventually_nhds_iff.1 (ev1.and ev2)
  set β := βc + e / 2 with hβ
  have b0 : 0 < β := by linarith
  obtain ⟨g1, g2⟩ := he (y := β) (by rw [Real.dist_eq, hβ, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
  -- it is cold
  obtain ⟨-, n₂, hn₂⟩ := above β (by linarith)
  have ev3 := ((hh_continuous κ aI n₂ 1).tendsto bI).eventually (gt_mem_nhds hn₂)
  obtain ⟨e', e0', he'⟩ := Metric.eventually_nhds_iff.1 ev3
  have bI' : 0 < bI + e' / 2 := by linarith
  have c1 : hh κ aI (bI + e' / 2) n₂ 1 < hh κ a β n₂ 1 := he' (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
  have hump1 := G.hump_all aI a (humpI _ bI' β b0) n₂
  rw [Nat.zero_add] at hump1
  have rc := G.rise_of_hump aI a hump1 c1
  -- it is warm
  have ev4 := ((hh_continuous κ aW k 1).tendsto bW).eventually (lt_mem_nhds g1)
  obtain ⟨e'', e0'', he''⟩ := Metric.eventually_nhds_iff.1 ev4
  set d := min (e'' / 2) (min (δ / 2) (bW / 2)) with hd
  have d0 : 0 < d := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have d1 : d ≤ e'' / 2 := min_le_left _ _
  have d2 : d ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : d ≤ bW / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have ad : |bW - d - bW| = d := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos d0]
  have w1 : hh κ a β (N + k) 1 < hh κ aW (bW - d) k 1 := he'' (by rw [Real.dist_eq, ad]; linarith)
  have hump2 := G.hump_all a aW (narrow β b0 (fun n hn => (g2 n (Finset.mem_range.2 (by omega))).le) (bW - d) (by linarith) (by rw [ad]; linarith)) k
  rw [Nat.zero_add] at hump2
  have rw' := G.rise_of_hump a aW hump2 w1
  -- both together are impossible
  have p1 : 0 < bW - d := by linarith
  have p2 : bW - d < bW := by linarith
  have p3 : bI < bI + e' / 2 := by linarith
  have t1 := (warm_first h0 h aW TW p1 p2).eventually_lt_const (show (0 : ℝ) < 1 by norm_num)
  have t2 := (cold_first h0 h aI TI hI p3).eventually_gt_atTop 1
  obtain ⟨M, hM⟩ := (t1.and t2).exists_forall_of_atTop
  have f1 := G.first_of_rise a aW (G.rise_all aW a rw' (M + n₂))
  have f2 := G.first_of_rise aI a (G.rise_all a aI rc (M + N + k))
  have s1 := (hM (k + (M + n₂)) (by omega)).1
  have s2 := (hM (n₂ + (M + N + k)) (by omega)).2
  rw [show n₂ + (M + N + k) = N + k + (M + n₂) by omega] at f2 s2
  linarith

end
end Dyson.GT

end

/-! ## 63. All magnets of the class become as narrow as one fixed φ⁴ law -/

section

open Finset Filter Topology MeasureTheory
open scoped BigOperators Nat

namespace Dyson.GT
open Dyson.Num Dyson.Ord
open Dyson.Phi (Fi ex me mo_pos ex_dens Fi_pos Fi_scale HumpOn.stretch)

variable {κ : ℝ} [kf : Fact (0 < κ ∧ κ ^ 3 = 1 / 32)]

theorem unscale_left {A B : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (h : HumpOn (fun t => c * A t) B) : HumpOn A B :=
  (G.HumpOn_scale (A := A) (B := B) hc (show (0 : ℝ) < 1 by norm_num)).1 (by simpa using h)

theorem unscale_right {A B : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (h : HumpOn A (fun t => c * B t)) : HumpOn A B :=
  (G.HumpOn_scale (A := A) (B := B) (show (0 : ℝ) < 1 by norm_num) hc).1 (by simpa using h)

/-- After `n` doublings the magnet is narrower than all `φ ^ 4` laws of strength `q`: the quotient of the exponential moments rises
first and falls then. -/
def Narrow (κ : ℝ) (a : Law) (β : ℝ) (n : ℕ) (q : ℝ) : Prop := ∀ p, HumpOn (Pn κ a β n) (Fi p q)

theorem me_large {q : ℝ} (hq : 0 < q) (V : ℝ) : ∃ p, V < me q p := by
  refine ⟨-(6 * q * (|V| + 1)), ?_⟩
  have l := Phi.me_low hq (-(6 * q * (|V| + 1))); have y := Phi.me_pos hq (-(6 * q * (|V| + 1)))
  set m := me q (-(6 * q * (|V| + 1)))
  have : 12 * q * m * (|V| + 1) < 12 * q * m * m := by nlinarith
  have := lt_of_mul_lt_mul_left this (by positivity)
  linarith [le_abs_self V]

/-- a `φ ^ 4` law with a larger mean square is colder -/
theorem rise_Fi (a : Law) {β q p : ℝ} {n : ℕ} (hq : 0 < q) (h : Narrow κ a β n q) (hp : 2 * hh κ a β n 1 < me q p) :
    RiseOn (Fi p q) (Pn κ a β n) := by
  obtain ⟨K, K0, hK⟩ := G.Pn_up (κ := κ) a β n
  have m0 := mo_pos hq p 0; have m1 := mo_pos hq p 1
  have d0 := ex_dens hq p
  have f1 := hh_nonneg (κ := κ) G.k0 a (le_refl (0 : ℝ)) n 1
  set D := mo (ex p q) 1 - 2 * hh κ a β n 1 * mo (ex p q) 0 with hD
  have D0 : 0 < D := by
    have : 2 * hh κ a β n 1 * mo (ex p q) 0 < mo (ex p q) 1 := by unfold me at hp; rwa [lt_div_iff₀ m0] at hp
    linarith
  have low : ∀ t, mo (ex p q) 0 + t ^ 2 / 2 * mo (ex p q) 1 ≤ Fi p q t := by
    intro t
    unfold Fi mo; rw [← integral_const_mul, ← integral_add (d0.int_mo 0) ((d0.int_mo 1).const_mul _)]
    refine integral_mono ((d0.int_mo 0).add ((d0.int_mo 1).const_mul _)) (d0.int _) fun s => ?_
    have := mul_le_mul_of_nonneg_right (Phi.cosh_low (t * s)) (d0.pos s).le
    simp only [mul_zero, pow_zero, one_mul, mul_one]
    refine le_trans (le_of_eq ?_) this; ring
  have F0 : Fi p q 0 = mo (ex p q) 0 := by unfold Fi mo; simp
  set K' := K * mo (ex p q) 0
  have K0' : 0 ≤ K' := mul_nonneg K0 m0.le
  refine Phi.rise_gen (Fi_pos hq p) (G.Pn_cont a β n).continuousAt (Phi.Fi_cont hq p).continuousAt (h p) (t₀ := min 1 (Real.sqrt (D / (2 * (K' + 1)))))
    (lt_min (by norm_num) (Real.sqrt_pos.2 (by positivity))) fun t t0 ht => ?_
  rw [G.Pn_zero, F0, mul_one]
  have t1 : t ^ 2 ≤ 1 := by have := (ht.trans_le (min_le_left _ _)).le; nlinarith
  have t2 : t ^ 2 < D / (2 * (K' + 1)) := by rw [← Real.lt_sqrt t0.le]; exact ht.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at t2
  have tp : 0 < t ^ 2 := by positivity
  calc Pn κ a β n t * mo (ex p q) 0 ≤ (1 + t ^ 2 * hh κ a β n 1 + K * t ^ 4) * mo (ex p q) 0 := mul_le_mul_of_nonneg_right (hK t t1) m0.le
    _ = mo (ex p q) 0 + t ^ 2 / 2 * (2 * hh κ a β n 1 * mo (ex p q) 0) + t ^ 2 * (K' * t ^ 2) := by ring
    _ < mo (ex p q) 0 + t ^ 2 / 2 * mo (ex p q) 1 := by
        have : K' * t ^ 2 < D / 2 := by nlinarith
        have := mul_lt_mul_of_pos_left this tp
        nlinarith
    _ ≤ _ := low t

/-- narrower than a `φ ^ 4` law, hence narrower than everything that is wider than these laws -/
theorem Narrow.trans {a : Law} {β q : ℝ} {n : ℕ} (hβ : 0 < β) (hq : 0 < q) (h : Narrow κ a β n q) {C : ℝ → ℝ} (hC : ∀ p, HumpOn (Fi p q) C) :
    HumpOn (Pn κ a β n) C := by
  obtain ⟨p₁, hp⟩ := me_large hq (2 * hh κ a β n 1)
  exact Phi.trans_hump (B := fun p => Fi p q) (p₁ := p₁) (G.Pn_pos a β n) (fun x z x0 xz => G.Pn_mono a hβ n x0 xz) (fun p _ => Fi_pos hq p)
    (fun t => Phi.Fi_contp hq t p₁) (Phi.Fi_slow hq p₁) (fun p _ => h p) (rise_Fi a hq h hp) fun p _ => hC p

theorem Narrow.weaken {a : Law} {β q q' : ℝ} {n : ℕ} (hβ : 0 < β) (hq : 0 < q) (hq' : 0 < q') (hqq : q' ≤ q) (h : Narrow κ a β n q) :
    Narrow κ a β n q' := fun p' => h.trans hβ hq fun p => by
  refine HumpOn.smooth (ex_dens hq p) (ex_dens hq' p') (Phi.hump_of_concave (g := fun w => (p' - p) * w - (q - q') * w ^ 2) ?_ (Phi.ex_pos p' q') fun v _ => ?_)
  · refine ⟨convex_Ici 0, fun x _ y _ s t s0 t0 st => ?_⟩
    simp only [smul_eq_mul]
    have t1 : t = 1 - s := by linarith
    have : 0 ≤ (q - q') * (s * t * (x - y) ^ 2) := by have : 0 ≤ q - q' := by linarith
                                                      positivity
    have e : s * ((p' - p) * x - (q - q') * x ^ 2) + t * ((p' - p) * y - (q - q') * y ^ 2)
        = (p' - p) * (s * x + t * y) - (q - q') * (s * x + t * y) ^ 2 - (q - q') * (s * t * (x - y) ^ 2) := by rw [t1]; ring
    linarith
  · unfold ex; rw [← Real.exp_add]; congr 1; ring

/-- one doubling -/
theorem Narrow.step {a : Law} {β q q' V m p₁ : ℝ} {n : ℕ} (hβ : 0 < β) (hq : 0 < q) (hq' : 0 < q') (V0 : 0 < V) (m0 : 0 < m) (hp : 0 < p₁)
    (n1 : 1 ≤ 4 * p₁ * m + 8 * q * m ^ 2) (n2 : (p₁ - κ + 6 * q * m) * (V / κ) + 3 / 2 * q * (V / κ) ^ 2 < 1)
    (n3 : κ ^ 2 * q' ≤ q / 8 - 9 * q ^ 2 * m ^ 2) (hV : 2 * hh κ a β (n + 1) 1 ≤ V) (h : Narrow κ a β n q) : Narrow κ a β (n + 1) q' := by
  have k := G.k0 (κ := κ); have k' := G.k3 (κ := κ)
  have z := G.zn_pos (κ := κ) a β n
  have e : Phi.Nx κ (Pn κ a β n) = fun t => G.zn κ a β n * Pn κ a β (n + 1) t := funext (G.Nx_Pn a β n)
  intro p'
  have g := Phi.grow k (by linarith) hq hq' V0 m0 hp n1 n2 n3 (G.Pn_pos a β n) (G.db_dens a β n) h (fun x z' x0 xz => ?_) ?_ p'
  · rw [e] at g
    exact unscale_left z g
  · simp only [e]; exact mul_lt_mul_of_pos_left (G.Pn_mono a hβ (n + 1) x0 xz) z
  · obtain ⟨K, K0, hK⟩ := G.Pn_up (κ := κ) a β (n + 1)
    refine ⟨G.zn κ a β n * K, by positivity, fun t ht => ?_⟩
    simp only [e, G.Pn_zero, mul_one]
    have t2 : 0 ≤ t ^ 2 := sq_nonneg t
    have : Pn κ a β (n + 1) t ≤ 1 + V / 2 * t ^ 2 + K * t ^ 4 := (hK t ht).trans (by nlinarith)
    calc _ ≤ G.zn κ a β n * (1 + V / 2 * t ^ 2 + K * t ^ 4) := mul_le_mul_of_nonneg_left this z.le
      _ = _ := by ring

/-- as long as the mean square is bounded, a small strength does not get smaller -/
theorem keep {V : ℝ} (V0 : 0 < V) : ∃ q₁ > 0, ∀ (a : Law) (β q : ℝ) (n : ℕ), 0 < β → 0 < q → q ≤ q₁ → 2 * hh κ a β (n + 1) 1 ≤ V →
    Narrow κ a β n q → Narrow κ a β (n + 1) q := by
  have k := G.k0 (κ := κ); have k' := G.k3 (κ := κ)
  set m := V / (4 * κ) with hm
  have m0 : 0 < m := by positivity
  refine ⟨min (κ / (20 * m)) (1 / (400 * m ^ 2)), by positivity, fun a β q n hβ hq hqq hV h => ?_⟩
  have q1 : q ≤ κ / (20 * m) := hqq.trans (min_le_left _ _)
  have q2 : q ≤ 1 / (400 * m ^ 2) := hqq.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at q1 q2
  have hp : 0 < (1 - 8 * q * m ^ 2) / (4 * m) := div_pos (by nlinarith) (by positivity)
  have e4 : 4 * ((1 - 8 * q * m ^ 2) / (4 * m)) * m = 1 - 8 * q * m ^ 2 := by field_simp
  have eV : V / κ = 4 * m := by rw [hm]; field_simp
  refine h.step hβ hq hq V0 m0 hp (by rw [e4]; linarith) ?_ ?_ hV
  · rw [eV]
    have : ((1 - 8 * q * m ^ 2) / (4 * m) - κ + 6 * q * m) * (4 * m) + 3 / 2 * q * (4 * m) ^ 2 = 1 - 4 * κ * m + 40 * q * m ^ 2 := by field_simp; ring
    rw [this]
    have : 40 * q * m ^ 2 ≤ 2 * κ * m := by nlinarith
    have : 0 < κ * m := by positivity
    linarith
  · have k2 : κ ^ 2 ≤ 0.0993 := by nlinarith
    have : 9 * q ^ 2 * m ^ 2 ≤ 0.0225 * q := by nlinarith
    nlinarith

/-- close to the critical point the strength grows by 1.8 percent, until it is 0.0185 -/
theorem gain {a : Law} {β q : ℝ} {n : ℕ} (hβ : 0 < β) (hq : 0 < q) (hq1 : q ≤ 0.0185) (hV : 2 * hh κ a β (n + 1) 1 ≤ 0.72) (h : Narrow κ a β n q) :
    Narrow κ a β (n + 1) (1.018 * q) := by
  have k := G.k0 (κ := κ)
  have κu := κ_le (κ := κ) kf.out.1 kf.out.2; have κl := κ_ge (κ := κ) kf.out.1 kf.out.2
  have k2 : κ ^ 2 ≤ 0.09922583 := by nlinarith
  have w1 : 0.72 / κ ≤ 2.28586 := by rw [div_le_iff₀ k]; linarith
  have w0 : 0 < 0.72 / κ := by positivity
  have e4 : 4 * ((1 - 8 * q * 0.379 ^ 2) / (4 * 0.379)) * 0.379 = 1 - 8 * q * 0.379 ^ 2 := by field_simp
  refine h.step (V := 0.72) (m := 0.379) (p₁ := (1 - 8 * q * 0.379 ^ 2) / (4 * 0.379)) hβ hq (by positivity) (by norm_num) (by norm_num)
    (div_pos (by nlinarith) (by norm_num)) (by rw [e4]; linarith) ?_ ?_ hV
  · have x : (1 - 8 * q * 0.379 ^ 2) / (4 * 0.379) - κ + 6 * q * 0.379 ≤ 0.344652 + 1.516 * q := by
      rw [div_eq_mul_inv]; norm_num; linarith
    have x0 : 0 ≤ 0.344652 + 1.516 * q := by linarith
    have y1 : ((1 - 8 * q * 0.379 ^ 2) / (4 * 0.379) - κ + 6 * q * 0.379) * (0.72 / κ) ≤ (0.344652 + 1.516 * q) * 2.28586 :=
      (mul_le_mul_of_nonneg_right x w0.le).trans (mul_le_mul_of_nonneg_left w1 x0)
    have y2 : (0.72 / κ) ^ 2 ≤ 2.28586 ^ 2 := pow_le_pow_left₀ w0.le w1 2
    have y3 : 3 / 2 * q * (0.72 / κ) ^ 2 ≤ 3 / 2 * q * 2.28586 ^ 2 := mul_le_mul_of_nonneg_left y2 (by positivity)
    norm_num at y1 y3 ⊢; linarith
  · nlinarith

theorem hh_start (a : Law) {β : ℝ} (hβ : 0 < β) : hh κ a β 0 1 = β * a.m 1 / 2 := by
  change G.hz a β 1 = _; unfold G.hz; rw [abs_of_pos hβ]; simp; ring

/-- another temperature for a single atom -/
theorem Narrow.temperature {a : Law} {q β : ℝ} (hq : 0 < q) (hβ : 0 < β) (h : Narrow κ a 1 0 q) : Narrow κ a β 0 (q / β ^ 2) := by
  have s0 : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  have s2 : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
  have s4 : Real.sqrt β ^ 4 = β ^ 2 := by rw [show Real.sqrt β ^ 4 = (Real.sqrt β ^ 2) ^ 2 by ring, s2]
  have e : ∀ t, Pn κ a 1 0 (Real.sqrt β * t) = Pn κ a β 0 t := by
    intro t; unfold G.Pn; congr 1; funext l
    change G.cw l * (Real.sqrt β * t) ^ (2 * l) * G.hz a 1 l = G.cw l * t ^ (2 * l) * G.hz a β l
    unfold G.hz; rw [abs_one, abs_of_pos hβ, mul_pow, pow_mul (Real.sqrt β), s2, div_pow, div_pow, one_pow]; ring
  intro p
  have t := HumpOn.stretch (h (Real.sqrt β ^ 2 * p)) s0
  have f : ∀ t, Fi (Real.sqrt β ^ 2 * p) q (Real.sqrt β * t) = (Real.sqrt β)⁻¹ * Fi p (q / β ^ 2) t := by
    intro t
    have := Fi_scale s0 p (q / β ^ 2) t
    rw [s4, mul_div_cancel₀ _ (by positivity)] at this; exact this
  simp only [e, f] at t
  exact unscale_right (inv_pos.2 s0) t

/-- **All magnets of the class become as narrow as one fixed `φ ^ 4` law**, after a number of doublings that does not depend on the
temperature, as long as they are not much colder than a critical magnet. -/
theorem narrow_eventually (a : Law) {q₀ : ℝ} (hq : 0 < q₀) (H : Narrow κ a 1 0 q₀) (aI : Law) {bI : ℝ} {W : ℕ → ℝ} (hW : W 1 < 0.719)
    (L : HasLimit κ aI bI W) : ∃ N : ℕ, ∃ ε > 0, ∀ β, 0 < β → (∀ n ≤ N, hh κ a β n 1 ≤ hh κ aI bI n 1 + ε) → Narrow κ a β N 0.0185 := by
  have l1 : Tendsto (fun n => 2 * hh κ aI bI n 1) atTop (𝓝 (W 1)) := by
    refine (L 1).congr fun n => ?_; unfold av; simp
  obtain ⟨n₁, hn₁⟩ := (l1.eventually_lt_const hW).exists_forall_of_atTop
  obtain ⟨V, hV⟩ := l1.bddAbove_range
  have hV : ∀ n, 2 * hh κ aI bI n 1 ≤ V := fun n => hV ⟨n, rfl⟩
  obtain ⟨q₁, q10, keep⟩ := keep (κ := κ) (V := |V| + 1) (by positivity)
  have m1 := a.m1
  set B := (|V| + 1) / a.m 1 with hB
  have B0 : 0 < B := by positivity
  set r := min (min (q₀ / B ^ 2) q₁) 0.0185 with hr
  have r0 : 0 < r := lt_min (lt_min (by positivity) q10) (by norm_num)
  have r1 : r ≤ q₀ / B ^ 2 := (min_le_left _ _).trans (min_le_left _ _)
  have r2 : r ≤ q₁ := (min_le_left _ _).trans (min_le_right _ _)
  have r3 : r ≤ 0.0185 := min_le_right _ _
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (0.0185 / r) (show (1 : ℝ) < 1.018 by norm_num)
  rw [div_lt_iff₀ r0] at hj
  refine ⟨n₁ + j, 0.0005, by norm_num, fun β hβ near => ?_⟩
  have b1 : ∀ n ≤ n₁ + j, 2 * hh κ a β n 1 ≤ |V| + 1 := fun n hn => by
    have := near n hn; have := hV n; have := le_abs_self V; norm_num at *; linarith
  have b2 : ∀ n, n₁ ≤ n → n ≤ n₁ + j → 2 * hh κ a β n 1 ≤ 0.72 := fun n h1 h2 => by
    have := near n h2; have := hn₁ n h1; norm_num at *; linarith
  -- the start
  have s0 : Narrow κ a β 0 r := by
    have hb : β ≤ B := by
      have := b1 0 (Nat.zero_le _); rw [hh_start a hβ] at this
      rw [hB, le_div_iff₀ m1]; linarith
    refine (H.temperature hq hβ).weaken hβ (by positivity) r0 (r1.trans ?_)
    exact div_le_div_of_nonneg_left hq.le (by positivity) (pow_le_pow_left₀ hβ.le hb 2)
  have s1 : ∀ n ≤ n₁, Narrow κ a β n r := by
    intro n; induction n with
    | zero => exact fun _ => s0
    | succ n ih => exact fun hn => keep a β r n hβ r0 r2 (b1 _ (by omega)) (ih (by omega))
  have s2 : ∀ i ≤ j, Narrow κ a β (n₁ + i) (min (1.018 ^ i * r) 0.0185) := by
    intro i; induction i with
    | zero => intro _; rw [pow_zero, one_mul, min_eq_left r3]; exact s1 n₁ le_rfl
    | succ i ih =>
      intro hi
      have p0 : 0 < min (1.018 ^ i * r) 0.0185 := lt_min (by positivity) (by norm_num)
      have g := gain hβ p0 (min_le_right _ _) (b2 (n₁ + i + 1) (by omega) (by omega)) (ih (by omega))
      refine g.weaken hβ (by positivity) (lt_min (by positivity) (by norm_num)) ?_
      rcases min_cases (1.018 ^ i * r) (0.0185 : ℝ) with ⟨e, -⟩ | ⟨e, -⟩
      · rw [e]; exact (min_le_left _ _).trans (le_of_eq (by rw [pow_succ]; ring))
      · rw [e]; exact (min_le_right _ _).trans (by norm_num)
  have := s2 j le_rfl
  rwa [min_eq_right hj.le] at this

end Dyson.GT

end

/-! ## 64. Finite lists as general atoms -/

section

open Finset Filter Topology MeasureTheory
open scoped BigOperators Nat

namespace Dyson.GT
open Dyson.Num Dyson.Ord

/-- a finite symmetric list of real numbers, not all zero -/
noncomputable def ofList {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) (τ : Fin k ≃ Fin k) (ht : ∀ i, a (τ i) = -a i) (hne : ∃ i, a i ≠ 0) : Law where
  k _ := k
  kp _ := hk
  a _ := a
  τ _ := τ
  sym _ := ht
  m l := (∑ i, (a i ^ 2) ^ l) / k
  lim _ := tendsto_const_nhds
  bd s := ⟨(∑ i, Real.exp (s * a i ^ 2)) / k, fun _ => le_rfl⟩
  m1 := by
    obtain ⟨i, hi⟩ := hne
    refine div_pos (lt_of_lt_of_le (by positivity : 0 < (a i ^ 2) ^ 1) (single_le_sum (f := fun i => (a i ^ 2) ^ 1) (fun i _ => by positivity) (mem_univ i))) (by exact_mod_cast hk)

variable {κ : ℝ} [kf : Fact (0 < κ ∧ κ ^ 3 = 1 / 32)]

theorem hh_ofList {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) (τ : Fin k ≃ Fin k) (ht : ∀ i, a (τ i) = -a i) (hne : ∃ i, a i ≠ 0) {β : ℝ} (hβ : 0 ≤ β)
    (n : ℕ) : hh κ (ofList hk a τ ht hne) β n = Dyson.hh κ a β n := by
  funext l
  refine tendsto_nhds_unique (G.ap_lim (ofList hk a τ ht hne) β n l) (tendsto_const_nhds.congr fun R => ?_)
  change _ = Dyson.hh κ a |β| n l; rw [abs_of_nonneg hβ]

theorem ms_ofList {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) (τ : Fin k ≃ Fin k) (ht : ∀ i, a (τ i) = -a i) (hne : ∃ i, a i ≠ 0) {β : ℝ} (hβ : 0 < β)
    (n : ℕ) : ms κ (ofList hk a τ ht hne) β n = mean κ a β n fun x => spin a n x ^ 2 := by
  have k0 := G.k0 (κ := κ)
  unfold G.ms; rw [hh_ofList hk a τ ht hne hβ.le, Dyson.hh_one κ a β n, mul_div_cancel_left₀ _ (by positivity)]

/-- the transition for the general atom is the transition for the list -/
theorem transition_ofList {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) (τ : Fin k ≃ Fin k) (ht : ∀ i, a (τ i) = -a i) (hne : ∃ i, a i ≠ 0)
    {W : ℕ → ℝ} {γ βc : ℝ} (hβ : 0 < βc) (T : Transition κ (ofList hk a τ ht hne) W γ βc) : Dyson.Transition κ a W γ βc := by
  have L : ∀ β, 0 < β → (HasLimit κ (ofList hk a τ ht hne) β W ↔ Dyson.HasLimit κ a β W) := fun β hb => by
    unfold HasLimit Dyson.HasLimit
    refine forall_congr' fun l => ?_
    simp only [mean_eq]; unfold av; rw [show (fun n => (2 : ℝ) ^ l * l ! * hh κ (ofList hk a τ ht hne) β n l) = fun n => 2 ^ l * l ! * Dyson.hh κ a β n l from
      funext fun n => by rw [hh_ofList hk a τ ht hne hb.le]]
  have S : ∀ β, 0 < β → ∀ χ, (Susceptibility κ (ofList hk a τ ht hne) β χ ↔ Dyson.Susceptibility κ a β χ) := fun β hb χ => by
    unfold Susceptibility Dyson.Susceptibility; simp only [ms_ofList hk a τ ht hne hb]
  have M : ∀ β, 0 < β → ∀ m, (Magnetization κ (ofList hk a τ ht hne) β m ↔ Dyson.Magnetization κ a β m) := fun β hb m => by
    unfold Magnetization Dyson.Magnetization; simp only [ms_ofList hk a τ ht hne hb]
    have e : ∀ n, mean κ a β n (fun x => spin a n x ^ 2) / 4 ^ n = mean κ a β n fun x => (spin a n x / 2 ^ n) ^ 2 := fun n => by
      unfold mean
      have : ∑ x : Conf (Fin k) n, Real.exp (β * bond κ a n x) * (spin a n x / 2 ^ n) ^ 2
          = (∑ x : Conf (Fin k) n, Real.exp (β * bond κ a n x) * spin a n x ^ 2) / 4 ^ n := by
        rw [sum_div]; refine sum_congr rfl fun x _ => ?_
        rw [div_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num; ring
      rw [this]; ring
    simp only [e]
  obtain ⟨⟨t1, t2⟩, t3, ⟨t4, t5⟩, t6, C₁, C₂, t₀, c1, c2, t0, tb, t7⟩ := T
  refine ⟨⟨(L βc hβ).1 t1, fun β hb hl => t2 β hb ((L β hb).2 hl)⟩, fun β b0 b1 => ?_, ⟨?_, (M βc hβ 0).1 t5⟩, fun β hb => ?_, C₁, C₂, t₀, c1, c2, t0, tb, fun t h1 h2 => ?_⟩
  · obtain ⟨⟨χ, x⟩, y⟩ := t3 β b0 b1; exact ⟨⟨χ, (S β b0 χ).1 x⟩, (M β b0 0).1 y⟩
  · simpa only [ms_ofList hk a τ ht hne hβ] using t4
  · obtain ⟨m, m0, x⟩ := t6 β hb; exact ⟨m, m0, (M β (hβ.trans hb) m).1 x⟩
  · obtain ⟨⟨χ, x, y⟩, m, x', y'⟩ := t7 t h1 h2
    exact ⟨⟨χ, (S _ (by linarith) χ).1 x, y⟩, m, (M _ (by linarith) m).1 x', y'⟩

/-- the shape of the quotient passes to limits -/
theorem HumpOn.limit {A : ℝ → ℝ} {F : ℕ → ℝ → ℝ} {B : ℝ → ℝ} (A0 : ∀ t, 0 < A t) (B0 : ∀ t, 0 < B t) (h : ∀ R, HumpOn A (F R))
    (hF : ∀ t, Tendsto (fun R => F R t) atTop (𝓝 (B t))) : HumpOn A B := by
  intro x y z x0 xy yz C c1 c3
  rcases le_or_gt C 0 with hC | hC
  · have := mul_nonneg (neg_nonneg.2 hC) (B0 y).le; have := A0 y; linarith
  by_contra! hc
  obtain ⟨D, d1, d2⟩ : ∃ D, D < C ∧ A y < D * B y := by
    have : A y / B y < C := by rwa [div_lt_iff₀ (B0 y)]
    obtain ⟨D, h1, h2⟩ := exists_between this
    exact ⟨D, h2, by rwa [div_lt_iff₀ (B0 y)] at h1⟩
  have e1 := ((hF x).const_mul D).eventually (gt_mem_nhds (show D * B x < A x by have := mul_lt_mul_of_pos_right d1 (B0 x); linarith))
  have e2 := ((hF z).const_mul D).eventually (gt_mem_nhds (show D * B z < A z by have := mul_lt_mul_of_pos_right d1 (B0 z); linarith))
  have e3 := ((hF y).const_mul D).eventually (lt_mem_nhds d2)
  obtain ⟨R, r1, r2, r3⟩ := (e1.and (e2.and e3)).exists
  exact absurd (h R x0 xy yz D r1.le r2.le) (not_le.2 r3)

theorem ising_ne : ∃ i, (![1, -1] : Fin 2 → ℝ) i ≠ 0 := ⟨0, by norm_num⟩

/-- the magnet with the spins 1, -1 -/
noncomputable def one : Law := ofList (by norm_num) ![1, -1] (Num.rev 2) ising_flip ising_ne

/-- **The magnet with the spins 1, -1 lies below every other magnet.** -/
theorem hump_one (a : Law) {b β : ℝ} (hb : 0 < b) (hβ : 0 < β) : HumpOn (Pn κ one b 0) (Pn κ a β 0) := by
  have m2 := mom_zero_pos κ (![1, -1] : Fin 2 → ℝ) b 0
  have e : Pn κ one b 0 = fun t => (mom κ (![1, -1] : Fin 2 → ℝ) b 0 0)⁻¹ * Ps κ (![1, -1] : Fin 2 → ℝ) b 0 t := by
    funext t
    refine tendsto_nhds_unique (G.Pr_lim one b 0 t) (tendsto_const_nhds.congr fun R => ?_)
    change _ = Ps κ (![1, -1] : Fin 2 → ℝ) |b| 0 t / mom κ (![1, -1] : Fin 2 → ℝ) |b| 0 0
    rw [abs_of_pos hb]; ring
  refine HumpOn.limit (F := fun R => G.Pr κ a R β 0) (G.Pn_pos _ _ _) (G.Pn_pos _ _ _) (fun R => ?_) (G.Pr_lim a β 0)
  rw [e]
  have m0 := mom_zero_pos κ (a.a R) |β| 0
  have h := hump_ising κ (a.a R) (abs_nonneg β) hb
  have := (G.HumpOn_scale (inv_pos.2 m2) (inv_pos.2 m0)).2 h
  refine (show G.Pr κ a R β 0 = fun t => (mom κ (a.a R) |β| 0 0)⁻¹ * Ps κ (a.a R) |β| 0 t from ?_) ▸ this
  funext t; unfold G.Pr; ring

end Dyson.GT

end

/-! ## 65. Atoms with a density -/

section

/-!

A long list of independent samples does it (strong law of large numbers). -/

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators Nat

namespace Dyson.GT
open Dyson.Ord

/-- every number of a sequence with both signs -/
def both (x : ℕ → ℝ) (i : ℕ) : ℝ := if i % 2 = 0 then x (i / 2) else -x (i / 2)

theorem sum_both (x : ℕ → ℝ) (g : ℝ → ℝ) (n : ℕ) : ∑ i : Fin (2 * n), g (both x i ^ 2) = 2 * ∑ i ∈ range n, g (x i ^ 2) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => g (both x i ^ 2)) (2 * n)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    have e1 : both x (2 * n) = x n := by unfold both; rw [if_pos (by omega)]; congr 1; omega
    have e2 : both x (2 * n + 1) = -x n := by unfold both; rw [if_neg (by omega)]; congr 2; omega
    rw [e1, e2, neg_sq]; ring

/-- the partner with the other sign -/
def partner (n : ℕ) : Fin (2 * n) ≃ Fin (2 * n) where
  toFun i := ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by have := i.isLt; split_ifs <;> omega⟩
  invFun i := ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by have := i.isLt; split_ifs <;> omega⟩
  left_inv i := by ext; simp only; split_ifs <;> omega
  right_inv i := by ext; simp only; split_ifs <;> omega

theorem both_partner (x : ℕ → ℝ) (n : ℕ) (i : Fin (2 * n)) : both x (partner n i) = -both x i := by
  rcases Nat.mod_two_eq_zero_or_one i.val with h | h
  · have e : (partner n i).val = i.val + 1 := by change (if i.val % 2 = 0 then i.val + 1 else i.val - 1) = _; rw [if_pos h]
    have q : (i.val + 1) / 2 = i.val / 2 := by omega
    unfold both; rw [e, if_neg (by omega), if_pos h, q]
  · have e : (partner n i).val = i.val - 1 := by change (if i.val % 2 = 0 then i.val + 1 else i.val - 1) = _; rw [if_neg (by omega)]
    have q : (i.val - 1) / 2 = i.val / 2 := by omega
    unfold both; rw [e, if_pos (by omega), if_neg (by omega), neg_neg, q]

/-- **Every atom with a positive even density, all of whose exponential moments of the square are finite, is a limit of finite lists.** -/
theorem exists_law {ρ : ℝ → ℝ} (d : Dens ρ) (sq : ∀ s : ℝ, Integrable fun x => Real.exp (s * x ^ 2) * ρ x) :
    ∃ a : Law, ∀ l, a.m l = mo ρ l / mo ρ 0 := by
  have Z0 : 0 < mo ρ 0 := d.mo_pos 0
  have iρ : Integrable ρ := by simpa using d.int 0
  set μ : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (ρ x / mo ρ 0) with hμ
  have meas : Measurable fun x => ENNReal.ofReal (ρ x / mo ρ 0) := (d.cont.measurable.div_const _).ennreal_ofReal
  have prob : IsProbabilityMeasure μ := ⟨by
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (iρ.div_const _) (Eventually.of_forall fun x => (div_pos (d.pos x) Z0).le), integral_div]
    have : ∫ x, ρ x = mo ρ 0 := by unfold mo; simp
    rw [this, div_self Z0.ne', ENNReal.ofReal_one]⟩
  have tr : ∀ f : ℝ → ℝ, (Integrable fun x => f x * ρ x) → Integrable f μ ∧ ∫ x, f x ∂μ = (∫ x, f x * ρ x) / mo ρ 0 := by
    intro f hf
    have e : ∀ x, (ENNReal.ofReal (ρ x / mo ρ 0)).toReal • f x = f x * ρ x / mo ρ 0 := fun x => by
      rw [ENNReal.toReal_ofReal (div_pos (d.pos x) Z0).le, smul_eq_mul]; ring
    constructor
    · rw [hμ, integrable_withDensity_iff_integrable_smul' meas (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
      simp only [e]; exact hf.div_const _
    · rw [hμ, integral_withDensity_eq_integral_toReal_smul meas (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
      simp only [e]; rw [integral_div]
  obtain ⟨Ω, _, P, X, mX, lX, iX, pP⟩ := exists_iid ℕ μ
  -- the strong law of large numbers
  have slln : ∀ f : ℝ → ℝ, Measurable f → (Integrable fun x => f x * ρ x) →
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ range n, f (X i ω)) / n) atTop (𝓝 ((∫ x, f x * ρ x) / mo ρ 0)) := by
    intro f mf hf
    obtain ⟨i1, i2⟩ := tr f hf
    have id0 : ∀ i, IdentDistrib (X i) (X 0) P P := fun i => ⟨(mX i).aemeasurable, (mX 0).aemeasurable, by rw [(lX i).map_eq, (lX 0).map_eq]⟩
    have s := strong_law_ae_real (fun i ω => f (X i ω)) (by
        have : Integrable f (P.map (X 0)) := by rw [(lX 0).map_eq]; exact i1
        exact this.comp_measurable (mX 0))
      (fun i j hij => (iX.indepFun hij).comp mf mf) fun i => (id0 i).comp mf
    have e : ∫ ω, f (X 0 ω) ∂P = (∫ x, f x * ρ x) / mo ρ 0 := by
      rw [← i2, ← (lX 0).map_eq, integral_map (mX 0).aemeasurable mf.aestronglyMeasurable]
    rw [e] at s; exact s
  have A1 := ae_all_iff.2 fun l : ℕ => slln (fun x => (x ^ 2) ^ l) (by fun_prop) (by
    have := d.int_mo l; simpa [pow_mul] using this)
  have A2 := ae_all_iff.2 fun s : ℕ => slln (fun x => Real.exp (s * x ^ 2)) (by fun_prop) (sq s)
  obtain ⟨ω, h1, h2⟩ := (A1.and A2).exists
  set x : ℕ → ℝ := fun i => X i ω
  have avg : ∀ (g : ℝ → ℝ) (R : ℕ), (∑ i : Fin (2 * (R + 1)), g (both x i ^ 2)) / ((2 * (R + 1) : ℕ) : ℝ) = (∑ i ∈ range (R + 1), g (x i ^ 2)) / ((R + 1 : ℕ) : ℝ) := by
    intro g R; rw [sum_both]; push_cast; field_simp
  refine ⟨{ k := fun R => 2 * (R + 1), kp := fun R => by omega, a := fun R i => both x i, τ := fun R => partner (R + 1),
            sym := fun R i => both_partner x _ i, m := fun l => mo ρ l / mo ρ 0, lim := fun l => ?_, bd := fun s => ?_,
            m1 := div_pos (d.mo_pos 1) Z0 }, fun l => rfl⟩
  · simp only [avg (fun y => y ^ l)]
    have := (tendsto_add_atTop_iff_nat 1).2 (h1 l)
    have e : ∫ y, (y ^ 2) ^ l * ρ y = mo ρ l := by unfold mo; simp only [pow_mul]
    rw [e] at this; exact this
  · obtain ⟨m, hm⟩ := exists_nat_ge s
    obtain ⟨B, hB⟩ := ((tendsto_add_atTop_iff_nat 1).2 (h2 m)).bddAbove_range
    refine ⟨B, fun R => ?_⟩
    rw [avg (fun y => Real.exp (s * y)) R]
    refine le_trans ?_ (hB ⟨R, rfl⟩)
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)

end Dyson.GT

end

/-! ## 66. The calculation with 120 moments and 512 binary digits -/

section

set_option maxRecDepth 20000
/-! The same algorithm as in section 40, now with 120 moments and 512 binary digits. -/

section

/-! ### The same algorithm with larger numbers

This is a copy of the modules `Algo`, `AlgoProof` and `Traj` of number 8 with `ONE = 2 ^ 512` and `MM = 2 ^ 1800`. -/


/-! The algorithm, for whole numbers only. A number `x` stands for `x / 2 ^ 512` here.
Everything is written with bare recursors, because Lean's kernel itself runs it. -/

namespace Dyson.Huge

/-- `[a + s₀, s₀ + s₁, s₁ + s₂, …]` : multiplication by `1 + t` and addition of `a` -/
noncomputable def go (a : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun a => [a]) (fun b _ ih a => Nat.add a b :: ih b) l a

/-- the coefficients of `P (t + 1)` -/
noncomputable def shift (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun a _ ih => go a ih) l

/-- `x · l + r` for polynomials `l`, `r` and a number `x` -/
noncomputable def axpy (x : ℕ) (l : List ℕ) : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun r => r)
    (fun b _ ih r => List.rec (motive := fun _ => List ℕ) (Nat.mul x b :: ih [])
      (fun c r' _ => Nat.add (Nat.mul x b) c :: ih r') r) l

/-- product of polynomials -/
noncomputable def conv (l r : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun a _ ih => axpy a r (0 :: ih)) l

/-- `aᵢ * M / dᵢ + e` -/
noncomputable def divL (M e : ℕ) (l : List ℕ) : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun _ => [])
    (fun a _ ih r => List.rec (motive := fun _ => List ℕ) []
      (fun d r' _ => Nat.add (Nat.div (Nat.mul a M) d) e :: ih r') r) l

/-- `aᵢ * dᵢ * kᵢ / M + e` -/
noncomputable def mulL (M e : ℕ) (l : List ℕ) : List ℕ → List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ → List ℕ) (fun _ _ => [])
    (fun a _ ih r s => List.rec (motive := fun _ => List ℕ) []
      (fun d r' _ => List.rec (motive := fun _ => List ℕ) []
        (fun k s' _ => Nat.add (Nat.div (Nat.mul (Nat.mul a d) k) M) e :: ih r' s') s) r) l

/-- `Σ aₘ wₘ` -/
noncomputable def dot (l : List ℕ) : List ℕ → ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ) (fun _ => 0)
    (fun a _ ih r => List.rec (motive := fun _ => ℕ) 0 (fun w r' _ => Nat.add (Nat.mul a w) (ih r')) r) l

/-- `(2 q)! / q!` for `q = 0, 1, 2, …` -/
def dTab : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n + 1, q, d => d :: dTab n (q + 1) (d * (2 * (2 * q + 1)))

/-- powers of `k / M`, multiplied by a start value; rounded down (`e = 0`) or up (`e = 1`) -/
def pTab (M k e : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, x => x :: pTab M k e n (x * k / M + e)

def ONE : ℕ := 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096
def MM : ℕ := 71448348576730208360402604523024658663907311448489024669693316988935593287322878666163481950176220037593478347105937422686501991894419788796088422137966026262523598150372719976137911322484446114613284904383977643176193557817897027023063420124852033989626806764509137929914787205373413116077254242653423277386226627159120168223623660139965116969572411841665962582988716865792650075294655252525257343163566042824495509307872827973214736884381496689456792434150079470111661811761376161068055664012337698456291039551943299284254570579952324837376
def MO : ℕ := MM * MM * ONE * ONE

/-- bounds for the quadratic map on two finite sequences -/
noncomputable def quad (e : ℕ) (D K f g : List ℕ) : List ℕ :=
  shift (mulL MO e (conv (divL MM e f D) (divL MM e g D)) D K)

/-- the state of the calculation: lower bounds, upper bounds, a bound for the rest, and a flag -/
structure St where
  lo : List ℕ
  hi : List ℕ
  T : ℕ
  ok : ℕ

/-- one doubling of the magnet, for the bounds -/
noncomputable def dbl (n : ℕ) (D Kl Kh W V C : List ℕ) (s : St) : St :=
  let cl := quad 0 D Kl s.lo s.lo
  let ch := quad 1 D Kh s.hi s.hi
  let E := (2 * (dot s.hi C / ONE + 1) * s.T + s.T * s.T) / ONE + 1
  let l0 := cl.headD 0
  let h0 := ch.headD 0 + E
  ⟨ONE :: ((cl.take n).drop 1).map fun c => c * ONE / h0,
   ONE :: List.zipWith (fun c v => (c + (E * v / ONE + 1)) * ONE / l0 + 1) ((ch.take n).drop 1) (V.drop 1),
   (dot (ch.drop n) (W.drop n) / ONE + 1 + E) * ONE / l0 + 1,
   s.ok * min 1 l0⟩

noncomputable def iter (n : ℕ) (D Kl Kh W V C : List ℕ) : ℕ → St → St
  | 0, s => s
  | k + 1, s => iter n D Kl Kh W V C k (dbl n D Kl Kh W V C s)

end Dyson.Huge

open Finset
open scoped BigOperators Nat

namespace Dyson.Huge

/-- the entry with the number `i` -/
def cf (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

@[simp] theorem cf_nil (i : ℕ) : cf [] i = 0 := by simp [cf]
@[simp] theorem cf_zero (a : ℕ) (l : List ℕ) : cf (a :: l) 0 = a := by simp [cf]
@[simp] theorem cf_succ (a : ℕ) (l : List ℕ) (i : ℕ) : cf (a :: l) (i + 1) = cf l i := by simp [cf]

theorem cf_big {l : List ℕ} {i : ℕ} (h : l.length ≤ i) : cf l i = 0 := by
  unfold cf; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem go_nil (a : ℕ) : go a [] = [a] := rfl
theorem go_cons (a b : ℕ) (l : List ℕ) : go a (b :: l) = (a + b) :: go b l := rfl

theorem cf_go : ∀ (l : List ℕ) (a : ℕ), cf (go a l) 0 = a + cf l 0
    ∧ ∀ i, cf (go a l) (i + 1) = cf l i + cf l (i + 1)
  | [], a => by simp [go_nil]
  | b :: l, a => by
      have h := cf_go l b
      refine ⟨by simp [go_cons], fun i => ?_⟩
      rw [go_cons, cf_succ]
      cases i with
      | zero => rw [h.1]; simp
      | succ i => rw [h.2 i]; simp

theorem shift_nil : shift [] = [] := rfl
theorem shift_cons (a : ℕ) (l : List ℕ) : shift (a :: l) = go a (shift l) := rfl

/-- `shift` replaces `t` by `t + 1` -/
theorem cf_shift : ∀ (l : List ℕ) (m : ℕ), cf (shift l) m = ∑ q ∈ range l.length, q.choose m * cf l q
  | [], m => by simp [shift_nil]
  | a :: l, m => by
      rw [shift_cons, List.length_cons, sum_range_succ', cf_zero]
      cases m with
      | zero =>
        rw [(cf_go _ _).1, cf_shift l 0]; simp [add_comm]
      | succ m =>
        rw [(cf_go _ _).2, cf_shift l m, cf_shift l (m + 1), ← sum_add_distrib]
        simp only [Nat.choose_zero_succ, zero_mul, add_zero, cf_succ]
        refine sum_congr rfl fun q _ => ?_
        rw [Nat.choose_succ_succ]; ring

theorem axpy_nil (x : ℕ) (r : List ℕ) : axpy x [] r = r := rfl
theorem axpy_cons_nil (x b : ℕ) (l : List ℕ) : axpy x (b :: l) [] = (x * b) :: axpy x l [] := rfl
theorem axpy_cons_cons (x b c : ℕ) (l r : List ℕ) :
    axpy x (b :: l) (c :: r) = (x * b + c) :: axpy x l r := rfl

theorem cf_axpy (x : ℕ) : ∀ (l r : List ℕ) (i : ℕ), cf (axpy x l r) i = x * cf l i + cf r i
  | [], r, i => by simp [axpy_nil]
  | b :: l, [], i => by
      rw [axpy_cons_nil]
      cases i with
      | zero => simp
      | succ i => rw [cf_succ, cf_axpy x l []]; simp
  | b :: l, c :: r, i => by
      rw [axpy_cons_cons]
      cases i with
      | zero => simp
      | succ i => rw [cf_succ, cf_axpy x l r]; simp

theorem length_axpy (x : ℕ) : ∀ (l r : List ℕ), (axpy x l r).length = max l.length r.length
  | [], r => by simp [axpy_nil]
  | b :: l, [] => by rw [axpy_cons_nil]; simp [length_axpy x l []]
  | b :: l, c :: r => by rw [axpy_cons_cons]; simp [length_axpy x l r]

theorem conv_nil (r : List ℕ) : conv [] r = [] := rfl
theorem conv_cons (a : ℕ) (l r : List ℕ) : conv (a :: l) r = axpy a r (0 :: conv l r) := rfl

/-- `conv` is the product of polynomials -/
theorem cf_conv : ∀ (l r : List ℕ) (q : ℕ), cf (conv l r) q = ∑ z ∈ antidiagonal q, cf l z.1 * cf r z.2
  | [], r, q => by simp [conv_nil]
  | a :: l, r, q => by
      rw [conv_cons, cf_axpy]
      cases q with
      | zero => simp
      | succ q => rw [cf_succ, cf_conv l r q, Finset.Nat.sum_antidiagonal_succ]; simp

theorem length_conv (r : List ℕ) (hr : 0 < r.length) : ∀ l : List ℕ, 0 < l.length →
    (conv l r).length = l.length + r.length - 1
  | [], h => by simp at h
  | [a], _ => by rw [conv_cons, conv_nil, length_axpy]; simp; omega
  | a :: b :: l, _ => by
      rw [conv_cons, length_axpy, List.length_cons, length_conv r hr (b :: l) (by simp)]
      simp only [List.length_cons]; omega

theorem divL_nil (M e : ℕ) (r : List ℕ) : divL M e [] r = [] := rfl
theorem divL_cons_nil (M e a : ℕ) (l : List ℕ) : divL M e (a :: l) [] = [] := rfl
theorem divL_cons_cons (M e a d : ℕ) (l r : List ℕ) :
    divL M e (a :: l) (d :: r) = (a * M / d + e) :: divL M e l r := rfl

theorem cf_divL (M e : ℕ) : ∀ (l r : List ℕ) (i : ℕ),
    cf (divL M e l r) i = if i < l.length ∧ i < r.length then cf l i * M / cf r i + e else 0
  | [], r, i => by simp [divL_nil]
  | a :: l, [], i => by simp [divL_cons_nil]
  | a :: l, d :: r, i => by
      rw [divL_cons_cons]
      cases i with
      | zero => simp
      | succ i => rw [cf_succ, cf_divL M e l r]; simp

theorem length_divL (M e : ℕ) : ∀ l r : List ℕ, (divL M e l r).length = min l.length r.length
  | [], r => by simp [divL_nil]
  | a :: l, [] => by simp [divL_cons_nil]
  | a :: l, d :: r => by rw [divL_cons_cons]; simp [length_divL M e l r]

theorem mulL_nil (M e : ℕ) (r s : List ℕ) : mulL M e [] r s = [] := rfl
theorem mulL_cons_nil (M e a : ℕ) (l s : List ℕ) : mulL M e (a :: l) [] s = [] := rfl
theorem mulL_cons_cons_nil (M e a d : ℕ) (l r : List ℕ) : mulL M e (a :: l) (d :: r) [] = [] := rfl
theorem mulL_cons (M e a d k : ℕ) (l r s : List ℕ) :
    mulL M e (a :: l) (d :: r) (k :: s) = (a * d * k / M + e) :: mulL M e l r s := rfl

theorem cf_mulL (M e : ℕ) : ∀ (l r s : List ℕ) (i : ℕ), cf (mulL M e l r s) i
    = if i < l.length ∧ i < r.length ∧ i < s.length then cf l i * cf r i * cf s i / M + e else 0
  | [], r, s, i => by simp [mulL_nil]
  | a :: l, [], s, i => by simp [mulL_cons_nil]
  | a :: l, d :: r, [], i => by simp [mulL_cons_cons_nil]
  | a :: l, d :: r, k :: s, i => by
      rw [mulL_cons]
      cases i with
      | zero => simp
      | succ i => rw [cf_succ, cf_mulL M e l r s]; simp

theorem length_mulL (M e : ℕ) : ∀ l r s : List ℕ,
    (mulL M e l r s).length = min l.length (min r.length s.length)
  | [], r, s => by simp [mulL_nil]
  | a :: l, [], s => by simp [mulL_cons_nil]
  | a :: l, d :: r, [] => by simp [mulL_cons_cons_nil]
  | a :: l, d :: r, k :: s => by rw [mulL_cons]; simp [length_mulL M e l r s]

theorem dot_nil (w : List ℕ) : dot [] w = 0 := rfl
theorem dot_cons_nil (a : ℕ) (l : List ℕ) : dot (a :: l) [] = 0 := rfl
theorem dot_cons (a w : ℕ) (l r : List ℕ) : dot (a :: l) (w :: r) = a * w + dot l r := rfl

theorem dot_eq : ∀ (l w : List ℕ) (n : ℕ), l.length ≤ n → dot l w = ∑ i ∈ range n, cf l i * cf w i
  | [], w, n, _ => by simp [dot_nil]
  | a :: l, [], n, _ => by simp [dot_cons_nil]
  | a :: l, w :: r, n, h => by
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at h; omega⟩
      rw [dot_cons, sum_range_succ', dot_eq l r n (by simpa using h)]; simp [add_comm]

/-! ### The tables -/

theorem length_dTab : ∀ n q d, (dTab n q d).length = n
  | 0, _, _ => rfl
  | n + 1, q, d => by simp [dTab, length_dTab n]

/-- `(2 q)! / q!` -/
noncomputable def Dn (q : ℕ) : ℝ := (2 * q)! / q !

theorem Dn_pos (q : ℕ) : 0 < Dn q := by unfold Dn; positivity

theorem Dn_succ (q : ℕ) : Dn (q + 1) = Dn q * (2 * (2 * q + 1)) := by
  unfold Dn
  rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ (2 * q),
    Nat.factorial_succ q]
  have : (q ! : ℝ) ≠ 0 := by positivity
  push_cast; field_simp; ring

theorem A_Dn (k p : ℕ) : A k p = Dn (k + p) / (Dn k * Dn p) := by
  have h := A_fact k p
  unfold Dn
  have h1 : ((2 * k)! : ℝ) ≠ 0 := by positivity
  have h2 : ((2 * p)! : ℝ) ≠ 0 := by positivity
  have h3 : ((k + p)! : ℝ) ≠ 0 := by positivity
  have h4 : (k ! : ℝ) ≠ 0 := by positivity
  have h5 : (p ! : ℝ) ≠ 0 := by positivity
  field_simp; linarith

theorem cf_dTab : ∀ (n q d i : ℕ), (d : ℝ) = Dn q → i < n → (cf (dTab n q d) i : ℝ) = Dn (q + i)
  | 0, _, _, i, _, h => by omega
  | n + 1, q, d, i, hd, h => by
      cases i with
      | zero => simp [dTab, hd]
      | succ i =>
        rw [dTab, cf_succ, cf_dTab n (q + 1) _ i (by push_cast; rw [Dn_succ, hd]) (by omega)]
        congr 1; ring

theorem length_pTab (M k e : ℕ) : ∀ n x, (pTab M k e n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [pTab, length_pTab M k e n]

theorem pTab_low {M k : ℕ} (hM : 0 < M) {y : ℝ} (hy : (k : ℝ) / M ≤ y) : ∀ (n x i : ℕ) (z : ℝ), (x : ℝ) ≤ z →
    (cf (pTab M k 0 n x) i : ℝ) ≤ z * y ^ i
  | 0, x, i, z, hz => by
      have : (0 : ℝ) ≤ z := (Nat.cast_nonneg x).trans hz
      have : 0 ≤ y := le_trans (by positivity) hy
      simp only [pTab, cf_nil, Nat.cast_zero]; positivity
  | n + 1, x, i, z, hz => by
      cases i with
      | zero => simpa [pTab] using hz
      | succ i =>
        rw [pTab, cf_succ, pow_succ, mul_comm (y ^ i), ← mul_assoc]
        refine pTab_low hM hy n _ i (z * y) ?_
        have h1 : ((x * k / M : ℕ) : ℝ) ≤ (x * k : ℕ) / M := Nat.cast_div_le
        have hz0 : (0 : ℝ) ≤ z := (Nat.cast_nonneg x).trans hz
        rw [add_zero]
        calc _ ≤ _ := h1
          _ = x * (k / M) := by push_cast; ring
          _ ≤ z * y := mul_le_mul hz hy (by positivity) hz0

theorem div_up (a M : ℕ) (hM : 0 < M) : (a : ℝ) / M ≤ ((a / M + 1 : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hM)]
  have := (Nat.lt_div_mul_add (a := a) hM)
  have h2 : a ≤ (a / M + 1) * M := by rw [add_mul, one_mul]; exact this.le
  exact_mod_cast h2

theorem pTab_up {M k : ℕ} (hM : 0 < M) {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ (k : ℝ) / M) : ∀ (n x i : ℕ) (z : ℝ), i < n →
    0 ≤ z → z ≤ x → z * y ^ i ≤ (cf (pTab M k 1 n x) i : ℝ)
  | 0, x, i, z, hi, _, _ => by omega
  | n + 1, x, i, z, hi, z0, hz => by
      cases i with
      | zero => simpa [pTab] using hz
      | succ i =>
        rw [pTab, cf_succ, pow_succ, mul_comm (y ^ i), ← mul_assoc]
        refine pTab_up hM hy0 hy n _ i (z * y) (by omega) (by positivity) ?_
        refine le_trans ?_ (div_up (x * k) M hM)
        calc z * y ≤ x * (k / M) := mul_le_mul hz hy hy0 (by positivity)
          _ = _ := by push_cast; ring

/-! ### The quadratic map on finite sequences -/

theorem one_pos : 0 < ONE := by norm_num [ONE]
theorem mm_pos : 0 < MM := by norm_num [MM]
theorem mo_eq : (MO : ℝ) = (MM : ℝ) * MM * ONE * ONE := by unfold MO; push_cast; ring

variable {κ σ : ℝ} (hκ : 0 < κ) (hσ : 1 ≤ σ) (hs : 2 * (κ * (σ + 1)) ≤ σ)

include hκ hσ hs in
theorem Q_hasSum {f g : ℕ → ℝ} (gf : Gd (pw σ) f) (gg : Gd (pw σ) g) (m : ℕ) :
    HasSum (fun q => (q.choose m : ℝ) * (κ ^ q * ∑ z ∈ antidiagonal q, A z.1 z.2 * (f z.1 * g z.2))) (Q κ f g m) := by
  have h1 := hasSum_antidiagonal ((Q_main hκ hσ hs gf gg).1 m)
  change HasSum _ (∑' z : ℕ × ℕ, S κ m z.1 z.2 * (f z.1 * g z.2))
  convert h1 using 2 with q
  rw [mul_sum, mul_sum]; refine sum_congr rfl fun z hz => ?_
  have hz : z.1 + z.2 = q := mem_antidiagonal.1 hz
  unfold S; rw [hz]; ring

include hκ hσ hs in
/-- lower bounds -/
theorem quad_low {D K F G : List ℕ} {f g : ℕ → ℝ} (hD : ∀ i < D.length, (cf D i : ℝ) = Dn i)
    (hK : ∀ i, (cf K i : ℝ) ≤ ONE * κ ^ i) (f0 : ∀ i, 0 ≤ f i) (g0 : ∀ i, 0 ≤ g i) (gf : Gd (pw σ) f)
    (gg : Gd (pw σ) g) (hf : ∀ i, (cf F i : ℝ) ≤ f i * ONE) (hg : ∀ i, (cf G i : ℝ) ≤ g i * ONE) (m : ℕ) :
    (cf (quad 0 D K F G) m : ℝ) ≤ Q κ f g m * ONE := by
  have O : (0 : ℝ) < ONE := by exact_mod_cast one_pos
  have hMM : (0 : ℝ) < MM := by exact_mod_cast mm_pos
  have low : ∀ (F : List ℕ) (f : ℕ → ℝ), (∀ i, 0 ≤ f i) → (∀ i, (cf F i : ℝ) ≤ f i * ONE) →
      ∀ i, (cf (divL MM 0 F D) i : ℝ) ≤ f i * ONE * MM / Dn i := by
    intro F f f0 hf i
    have d0 := Dn_pos i
    rw [cf_divL]; split_ifs with h
    · rw [add_zero]
      refine Nat.cast_div_le.trans ?_
      rw [hD i h.2]; push_cast
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hf i) hMM.le) d0.le
    · have := f0 i; simp only [Nat.cast_zero]; positivity
  have hX : ∀ q, (cf (mulL MO 0 (conv (divL MM 0 F D) (divL MM 0 G D)) D K) q : ℝ)
      ≤ (κ ^ q * ∑ z ∈ antidiagonal q, A z.1 z.2 * (f z.1 * g z.2)) * ONE := by
    intro q
    have pos : 0 ≤ ∑ z ∈ antidiagonal q, A z.1 z.2 * (f z.1 * g z.2) :=
      sum_nonneg fun z _ => mul_nonneg (A_nonneg _ _) (mul_nonneg (f0 _) (g0 _))
    rw [cf_mulL]; split_ifs with h
    · rw [add_zero]
      refine Nat.cast_div_le.trans ?_
      push_cast
      rw [hD q h.2.1, cf_conv, mo_eq]; push_cast
      have h1 : (∑ z ∈ antidiagonal q, (cf (divL MM 0 F D) z.1 : ℝ) * cf (divL MM 0 G D) z.2) * Dn q
          ≤ (∑ z ∈ antidiagonal q, A z.1 z.2 * (f z.1 * g z.2)) * (MM * MM * ONE * ONE) := by
        rw [sum_mul, sum_mul]; refine sum_le_sum fun z hz => ?_
        have hz : z.1 + z.2 = q := mem_antidiagonal.1 hz
        have d1 := Dn_pos z.1; have d2 := Dn_pos z.2; have d3 := Dn_pos q
        rw [A_Dn, hz]
        calc _ ≤ (f z.1 * ONE * MM / Dn z.1) * (g z.2 * ONE * MM / Dn z.2) * Dn q := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul (low F f f0 hf _) (low G g g0 hg _)
                (Nat.cast_nonneg _) ?_) d3.le
              have := f0 z.1; positivity
          _ = _ := by field_simp
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ (∑ z ∈ antidiagonal q, A z.1 z.2 * (f z.1 * g z.2)) * (MM * MM * ONE * ONE) * (ONE * κ ^ q) :=
            mul_le_mul h1 (hK q) (Nat.cast_nonneg _) (by positivity)
        _ = _ := by ring
    · simp only [Nat.cast_zero]; positivity
  unfold quad; rw [cf_shift]; push_cast
  have H := (Q_hasSum hκ hσ hs gf gg m).mul_right (ONE : ℝ)
  refine le_trans (sum_le_sum fun q _ => ?_) (sum_le_hasSum _ (fun q _ => ?_) H)
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hX q) (Nat.cast_nonneg _)
  · have pos : 0 ≤ ∑ z ∈ antidiagonal q, A z.1 z.2 * (f z.1 * g z.2) :=
      sum_nonneg fun z _ => mul_nonneg (A_nonneg _ _) (mul_nonneg (f0 _) (g0 _))
    positivity

include hκ hσ hs in
/-- upper bounds, for sequences that end -/
theorem quad_up {D K F G : List ℕ} {f g : ℕ → ℝ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hD : ∀ i < D.length, (cf D i : ℝ) = Dn i) (lD : a + b ≤ D.length) (lK : a + b ≤ K.length)
    (hK : ∀ i < K.length, ONE * κ ^ i ≤ (cf K i : ℝ)) (f0 : ∀ i, 0 ≤ f i) (g0 : ∀ i, 0 ≤ g i)
    (lF : F.length = a) (lG : G.length = b) (fz : ∀ i, a ≤ i → f i = 0) (gz : ∀ i, b ≤ i → g i = 0)
    (gf : Gd (pw σ) f) (gg : Gd (pw σ) g)
    (hf : ∀ i < a, f i * ONE ≤ (cf F i : ℝ)) (hg : ∀ i < b, g i * ONE ≤ (cf G i : ℝ)) (m : ℕ) :
    Q κ f g m * ONE ≤ (cf (quad 1 D K F G) m : ℝ) := by
  have O : (0 : ℝ) < ONE := by exact_mod_cast one_pos
  have hMM : (0 : ℝ) < MM := by exact_mod_cast mm_pos
  have dpos : ∀ i < D.length, 0 < cf D i := fun i hi => by
    have := Dn_pos i; rw [← hD i hi] at this; exact_mod_cast this
  have up : ∀ (F : List ℕ) (f : ℕ → ℝ) (a : ℕ), F.length = a → a ≤ D.length → (∀ i, a ≤ i → f i = 0) →
      (∀ i < a, f i * ONE ≤ (cf F i : ℝ)) → ∀ i, f i * ONE * MM / Dn i ≤ (cf (divL MM 1 F D) i : ℝ) := by
    intro F f a lF aD fz hf i
    rcases lt_or_ge i a with h | h
    · rw [cf_divL, if_pos ⟨by omega, by omega⟩]
      refine le_trans ?_ (div_up _ _ (dpos i (by omega)))
      rw [hD i (by omega)]; push_cast
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hf i h) hMM.le) (Dn_pos i).le
    · rw [fz i h]; simp
  have lc : (conv (divL MM 1 F D) (divL MM 1 G D)).length = a + b - 1 := by
    rw [length_conv _ (by rw [length_divL]; omega) _ (by rw [length_divL]; omega), length_divL, length_divL]
    omega
  have hX : ∀ q < a + b - 1, (κ ^ q * ∑ z ∈ antidiagonal q, A z.1 z.2 * (f z.1 * g z.2)) * ONE
      ≤ (cf (mulL MO 1 (conv (divL MM 1 F D) (divL MM 1 G D)) D K) q : ℝ) := by
    intro q hq
    rw [cf_mulL, if_pos ⟨by omega, by omega, by omega⟩]
    refine le_trans ?_ (div_up _ _ (by unfold MO; have := one_pos; have := mm_pos; positivity))
    push_cast
    rw [hD q (by omega), cf_conv, mo_eq]; push_cast
    have h1 : (∑ z ∈ antidiagonal q, A z.1 z.2 * (f z.1 * g z.2)) * (MM * MM * ONE * ONE)
        ≤ (∑ z ∈ antidiagonal q, (cf (divL MM 1 F D) z.1 : ℝ) * cf (divL MM 1 G D) z.2) * Dn q := by
      rw [sum_mul, sum_mul]; refine sum_le_sum fun z hz => ?_
      have hz : z.1 + z.2 = q := mem_antidiagonal.1 hz
      have d1 := Dn_pos z.1; have d2 := Dn_pos z.2; have d3 := Dn_pos q
      rw [A_Dn, hz]
      calc _ = (f z.1 * ONE * MM / Dn z.1) * (g z.2 * ONE * MM / Dn z.2) * Dn q := by field_simp
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (up F f a lF (by omega) fz hf _)
            (up G g b lG (by omega) gz hg _) ?_ (Nat.cast_nonneg _)) d3.le
          have := g0 z.2; positivity
    have pos : 0 ≤ ∑ z ∈ antidiagonal q, A z.1 z.2 * (f z.1 * g z.2) :=
      sum_nonneg fun z _ => mul_nonneg (A_nonneg _ _) (mul_nonneg (f0 _) (g0 _))
    rw [le_div_iff₀ (by positivity)]
    calc _ = (∑ z ∈ antidiagonal q, A z.1 z.2 * (f z.1 * g z.2)) * (MM * MM * ONE * ONE) * (ONE * κ ^ q) := by ring
      _ ≤ _ := mul_le_mul h1 (hK q (by omega)) (by positivity) ((by positivity : (0:ℝ) ≤ _).trans h1)
  have fin : ∀ q, a + b - 1 ≤ q → ∑ z ∈ antidiagonal q, A z.1 z.2 * (f z.1 * g z.2) = 0 := by
    intro q hq; refine sum_eq_zero fun z hz => ?_
    have hz : z.1 + z.2 = q := mem_antidiagonal.1 hz
    rcases le_or_gt a z.1 with h | h
    · rw [fz _ h]; ring
    · rw [gz z.2 (by omega)]; ring
  have H := Q_hasSum hκ hσ hs gf gg m
  have H2 : HasSum (fun q => (q.choose m : ℝ) * (κ ^ q * ∑ z ∈ antidiagonal q, A z.1 z.2 * (f z.1 * g z.2)))
      (∑ q ∈ range (a + b - 1), (q.choose m : ℝ) * (κ ^ q * ∑ z ∈ antidiagonal q, A z.1 z.2 * (f z.1 * g z.2))) :=
    hasSum_sum_of_ne_finset_zero fun q hq => by rw [fin q (by simpa using hq)]; ring
  rw [H.unique H2]
  have lq : (mulL MO 1 (conv (divL MM 1 F D) (divL MM 1 G D)) D K).length = a + b - 1 := by
    rw [length_mulL, lc]; omega
  unfold quad; rw [cf_shift, lq, sum_mul]; push_cast
  refine sum_le_sum fun q hq => ?_
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hX q (mem_range.1 hq)) (Nat.cast_nonneg _)

end Dyson.Huge

open Finset
open scoped BigOperators Nat

namespace Dyson.Huge

theorem cf_drop (l : List ℕ) (n i : ℕ) : cf (l.drop n) i = cf l (n + i) := by
  unfold cf; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem cf_take (l : List ℕ) (n i : ℕ) : cf (l.take n) i = if i < n then cf l i else 0 := by
  unfold cf; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
  split_ifs <;> rfl

theorem cf_map (ϕ : ℕ → ℕ) (h : ϕ 0 = 0) (l : List ℕ) (i : ℕ) : cf (l.map ϕ) i = ϕ (cf l i) := by
  unfold cf; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp [h]

theorem cf_zipWith (ψ : ℕ → ℕ → ℕ) : ∀ (l r : List ℕ) (i : ℕ), i < l.length → i < r.length →
    cf (List.zipWith ψ l r) i = ψ (cf l i) (cf r i)
  | [], _, i, h, _ => by simp at h
  | a :: l, [], i, _, h => by simp at h
  | a :: l, b :: r, 0, _, _ => by simp
  | a :: l, b :: r, i + 1, h1, h2 => by
      simp only [List.zipWith_cons_cons, cf_succ]
      exact cf_zipWith ψ l r i (by simpa using h1) (by simpa using h2)

theorem headD_eq (l : List ℕ) : l.headD 0 = cf l 0 := by cases l <;> simp

/-- beginning and rest of a sequence -/
noncomputable def hd (n : ℕ) (f : ℕ → ℝ) (l : ℕ) : ℝ := if l < n then f l else 0
noncomputable def tl (n : ℕ) (f : ℕ → ℝ) (l : ℕ) : ℝ := if l < n then 0 else f l

theorem hd_tl (n : ℕ) (f : ℕ → ℝ) : hd n f + tl n f = f := by
  funext l; simp only [hd, tl, Pi.add_apply]; split_ifs <;> simp

theorem hd_nonneg {n : ℕ} {f : ℕ → ℝ} (h : ∀ i, 0 ≤ f i) (i : ℕ) : 0 ≤ hd n f i := by
  unfold hd; split_ifs; exacts [h i, le_rfl]
theorem tl_nonneg {n : ℕ} {f : ℕ → ℝ} (h : ∀ i, 0 ≤ f i) (i : ℕ) : 0 ≤ tl n f i := by
  unfold tl; split_ifs; exacts [le_rfl, h i]

theorem Gd_mono {v f g : ℕ → ℝ} (hv : ∀ l, 0 < v l) (h : ∀ l, |f l| ≤ |g l|) (gg : Gd v g) : Gd v f :=
  Summable.of_nonneg_of_le (fun l => mul_nonneg (hv l).le (abs_nonneg _))
    (fun l => mul_le_mul_of_nonneg_left (h l) (hv l).le) gg

theorem nr_mono {v f g : ℕ → ℝ} (hv : ∀ l, 0 < v l) (h : ∀ l, |f l| ≤ |g l|) (gg : Gd v g) : nr v f ≤ nr v g :=
  Summable.tsum_le_tsum (fun l => mul_le_mul_of_nonneg_left (h l) (hv l).le) (Gd_mono hv h gg) gg

theorem hd_abs (n : ℕ) (f : ℕ → ℝ) (l : ℕ) : |hd n f l| ≤ |f l| := by
  unfold hd; split_ifs; exacts [le_rfl, by simp]
theorem tl_abs (n : ℕ) (f : ℕ → ℝ) (l : ℕ) : |tl n f l| ≤ |f l| := by
  unfold tl; split_ifs; exacts [by simp, le_rfl]

variable {κ σ : ℝ} (hκ : 0 < κ) (hσ : 1 ≤ σ) (hs : 2 * (κ * (σ + 1)) ≤ σ)

include hκ hσ in
/-- the action of the beginning of a sequence on the rest is small -/
theorem Q_weight {f g c : ℕ → ℝ} {n : ℕ} (gg : Gd (pw σ) g) (fz : ∀ k, n ≤ k → f k = 0) (gz : ∀ p < n, g p = 0)
    (hc : ∀ k < n, ∀ p, n ≤ p → ∀ s : Finset ℕ, ∑ m ∈ s, pw σ m * S κ m k p ≤ c k * σ ^ p) (c0 : ∀ k, 0 ≤ c k) :
    nr (pw σ) (Q κ f g) ≤ (∑ k ∈ range n, c k * |f k|) * nr (pw σ) g := by
  have p0 := fun l => pw_pos hσ l
  have f1 : HasSum (fun k => c k * |f k|) (∑ k ∈ range n, c k * |f k|) :=
    hasSum_sum_of_ne_finset_zero fun k hk => by rw [fz k (by simpa using hk)]; simp
  have hF := Summable.mul_of_nonneg f1.summable gg (fun k => mul_nonneg (c0 k) (abs_nonneg _))
    (fun l => mul_nonneg (p0 l).le (abs_nonneg _))
  have h := op_bound p0 (G := fun m (z : ℕ × ℕ) => S κ m z.1 z.2 * (f z.1 * g z.2)) hF (fun z s => by
    have e : ∑ m ∈ s, pw σ m * |S κ m z.1 z.2 * (f z.1 * g z.2)|
        = (∑ m ∈ s, pw σ m * S κ m z.1 z.2) * (|f z.1| * |g z.2|) := by
      rw [sum_mul]; refine sum_congr rfl fun m _ => ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (S_nonneg hκ.le m z.1 z.2)]; ring
    rw [e]
    rcases le_or_gt n z.1 with h1 | h1
    · rw [fz _ h1]; simp
    · rcases lt_or_ge z.2 n with h2 | h2
      · rw [gz _ h2]; simp
      · calc _ ≤ c z.1 * σ ^ z.2 * (|f z.1| * |g z.2|) :=
              mul_le_mul_of_nonneg_right (hc _ h1 _ h2 s) (by positivity)
          _ = _ := by unfold pw; ring)
  refine h.2.2.trans (le_of_eq ?_)
  rw [← f1.tsum_eq]; exact (Summable.tsum_mul_tsum f1.summable gg hF).symm

/-- the bounds of a state hold for the sequence `f` -/
def Ok (σ : ℝ) (n : ℕ) (f : ℕ → ℝ) (s : St) : Prop :=
  s.hi.length = n ∧ (∀ i, (cf s.lo i : ℝ) ≤ f i * ONE) ∧ (∀ i < n, f i * ONE ≤ (cf s.hi i : ℝ))
    ∧ nr (pw σ) (tl n f) * ONE ≤ s.T

/-- the tables are right -/
structure Tab (κ σ : ℝ) (n : ℕ) (D Kl Kh W V C : List ℕ) : Prop where
  n0 : 0 < n
  lD : 2 * n ≤ D.length
  lK : 2 * n ≤ Kh.length
  lV : n ≤ V.length
  lW : 2 * n ≤ W.length
  hD : ∀ i < D.length, (cf D i : ℝ) = Dn i
  hKl : ∀ i, (cf Kl i : ℝ) ≤ ONE * κ ^ i
  hKh : ∀ i < Kh.length, ONE * κ ^ i ≤ (cf Kh i : ℝ)
  hW : ∀ i < W.length, ONE * σ ^ i ≤ (cf W i : ℝ)
  hV : ∀ i < V.length, ONE * σ⁻¹ ^ i ≤ (cf V i : ℝ)
  hC : ∀ k < n, ∀ p, n ≤ p → (κ * (σ + 1)) ^ (k + p) * A k p ≤ (cf C k : ℝ) / ONE * σ ^ p

include hκ hσ hs in
theorem dbl_ok {n : ℕ} {D Kl Kh W V C : List ℕ} (t : Tab κ σ n D Kl Kh W V C) {f : ℕ → ℝ} (_ : f 0 = 1)
    (fpos : ∀ i, 0 ≤ f i) (gf : Gd (pw σ) f) {s : St} (h : Ok σ n f s) (hok : (dbl n D Kl Kh W V C s).ok ≠ 0) :
    Ok σ n (step κ f) (dbl n D Kl Kh W V C s) := by
  obtain ⟨len, hlo, hhi, hT⟩ := h
  have O : (0 : ℝ) < ONE := by exact_mod_cast one_pos
  have p0 := fun l => pw_pos hσ l
  have n0 := t.n0
  set cl := quad 0 D Kl s.lo s.lo with hcl
  set ch := quad 1 D Kh s.hi s.hi with hch
  set E := (2 * (dot s.hi C / ONE + 1) * s.T + s.T * s.T) / ONE + 1 with hE
  have l0pos : 0 < cf cl 0 := by
    by_contra h0
    apply hok
    change s.ok * min 1 (cl.headD 0) = 0
    rw [headD_eq, Nat.eq_zero_of_not_pos h0]; simp
  -- beginning and rest
  have ghd := Gd_mono p0 (hd_abs n f) gf
  have gtl := Gd_mono p0 (tl_abs n f) gf
  have hz : ∀ i, n ≤ i → hd n f i = 0 := fun i hi => by unfold hd; rw [if_neg (by omega)]
  have tz : ∀ i < n, tl n f i = 0 := fun i hi => by unfold tl; rw [if_pos hi]
  have low := quad_low hκ hσ hs t.hD t.hKl fpos fpos gf gf hlo hlo
  have up := quad_up hκ hσ hs n0 n0 t.hD (by linarith [t.lD]) (by linarith [t.lK]) t.hKh (hd_nonneg fpos)
    (hd_nonneg fpos) len len hz hz ghd ghd
    (fun i hi => by unfold hd; rw [if_pos hi]; exact hhi i hi)
    (fun i hi => by unfold hd; rw [if_pos hi]; exact hhi i hi)
  rw [← hcl] at low; rw [← hch] at up
  let r : ℕ → ℝ := (2 : ℝ) • Q κ (hd n f) (tl n f) + Q κ (tl n f) (tl n f)
  have gr1 := (Q_main hκ hσ hs ghd gtl).2.1
  have gr2 := (Q_main hκ hσ hs gtl gtl).2.1
  have gr : Gd (pw σ) r := (gr1.smul 2).add p0 gr2
  have eQ : Q κ f f = Q κ (hd n f) (hd n f) + r := by
    conv_lhs => rw [← hd_tl n f]
    rw [Q_add_left hκ hσ hs ghd gtl (ghd.add p0 gtl), Q_add_right hκ hσ hs ghd ghd gtl,
      Q_add_right hκ hσ hs gtl ghd gtl, Q_comm (tl n f) (hd n f)]
    simp only [r]; rw [two_smul]; abel
  have rpos : ∀ m, 0 ≤ r m := by
    intro m
    have q0 : ∀ f g : ℕ → ℝ, (∀ i, 0 ≤ f i) → (∀ i, 0 ≤ g i) → 0 ≤ Q κ f g m := fun f g hf hg =>
      tsum_nonneg fun z => mul_nonneg (S_nonneg hκ.le _ _ _) (mul_nonneg (hf _) (hg _))
    have h1 := q0 _ _ (hd_nonneg (n := n) fpos) (tl_nonneg (n := n) fpos)
    have h2 := q0 _ _ (tl_nonneg (n := n) fpos) (tl_nonneg (n := n) fpos)
    simp only [r, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  -- the size of the error
  have T0 := nr_nonneg (f := tl n f) p0
  have rE : nr (pw σ) r * ONE ≤ E := by
    have w := Q_weight hκ hσ (c := fun k => (cf C k : ℝ) / ONE) gtl hz tz (fun k hk p hp s =>
      (S_sum_le hκ.le (by linarith) k p s).trans (t.hC k hk p hp)) (fun k => by positivity)
    have w2 := (Q_main hκ hσ hs gtl gtl).2.2
    have h1 := nr_add_le p0 (gr1.smul 2) gr2
    rw [nr_smul, abs_of_pos two_pos] at h1
    have h2 : (∑ k ∈ range n, (cf C k : ℝ) / ONE * |hd n f k|) * ONE ≤ (dot s.hi C / ONE + 1 : ℕ) := by
      refine le_trans ?_ (div_up _ _ one_pos)
      rw [dot_eq s.hi C n len.le, sum_mul]; push_cast; rw [sum_div]
      refine sum_le_sum fun k hk => ?_
      have hk := mem_range.1 hk
      have : hd n f k = f k := by unfold hd; rw [if_pos hk]
      rw [this, abs_of_nonneg (fpos k)]
      calc (cf C k : ℝ) / ONE * f k * ONE = cf C k * (f k * ONE) / ONE := by field_simp
        _ ≤ cf C k * (cf s.hi k) / ONE := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hhi k hk) (Nat.cast_nonneg _)) O.le
        _ = _ := by ring
    set X := ∑ k ∈ range n, (cf C k : ℝ) / ONE * |hd n f k| with hX
    have X0 : 0 ≤ X := sum_nonneg fun k _ => by positivity
    refine le_trans ?_ (div_up _ _ one_pos)
    rw [le_div_iff₀ O]
    push_cast at h2 ⊢
    have h3 : nr (pw σ) r ≤ 2 * (X * nr (pw σ) (tl n f)) + nr (pw σ) (tl n f) * nr (pw σ) (tl n f) := by
      refine h1.trans (add_le_add (mul_le_mul_of_nonneg_left w (by norm_num)) w2)
    calc nr (pw σ) r * ONE * ONE
        ≤ (2 * (X * nr (pw σ) (tl n f)) + nr (pw σ) (tl n f) * nr (pw σ) (tl n f)) * ONE * ONE := by gcongr
      _ = 2 * (X * ONE) * (nr (pw σ) (tl n f) * ONE) + (nr (pw σ) (tl n f) * ONE) * (nr (pw σ) (tl n f) * ONE) := by
          ring
      _ ≤ _ := by gcongr
  have rm : ∀ m, r m * ONE ≤ σ⁻¹ ^ m * E := by
    intro m
    have h1 := coord p0 gr m
    rw [abs_of_nonneg (rpos m)] at h1
    have h2 : (0 : ℝ) < pw σ m := p0 m
    have h3 : σ⁻¹ ^ m * pw σ m = 1 := by
      unfold pw; rw [← mul_pow, inv_mul_cancel₀ (by linarith), one_pow]
    have σi : (0 : ℝ) ≤ σ⁻¹ ^ m := by positivity
    calc r m * ONE = σ⁻¹ ^ m * (pw σ m * r m) * ONE := by rw [← mul_assoc, h3, one_mul]
      _ ≤ σ⁻¹ ^ m * nr (pw σ) r * ONE := by gcongr
      _ = σ⁻¹ ^ m * (nr (pw σ) r * ONE) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left rE σi
  -- the constant term
  set q := Q κ f f 0 with hq
  have ql : (cf cl 0 : ℝ) ≤ q * ONE := low 0
  have qpos : 0 < q := by
    have : (0 : ℝ) < cf cl 0 := by exact_mod_cast l0pos
    by_contra h0; push Not at h0
    nlinarith
  have qh : q * ONE ≤ ((cf ch 0 + E : ℕ) : ℝ) := by
    have h1 := congrFun eQ 0
    have h2 := rm 0
    rw [pow_zero, one_mul] at h2
    have h3 : q = Q κ (hd n f) (hd n f) 0 + r 0 := h1
    rw [h3, add_mul]; push_cast; linarith [up 0]
  have lcl : n ≤ ch.length := by
    have : ch.length = n + n - 1 := by
      have aux : ∀ l : List ℕ, (shift l).length = l.length := by
        intro l
        induction l with
        | nil => rfl
        | cons a l ih =>
          have g : ∀ (l : List ℕ) (a : ℕ), (go a l).length = l.length + 1 := by
            intro l
            induction l with
            | nil => intro a; rfl
            | cons b l ih => intro a; rw [go_cons, List.length_cons, ih, List.length_cons]
          rw [shift_cons, g, ih, List.length_cons]
      rw [hch]; unfold quad
      have := t.lD; have := t.lK
      rw [aux, length_mulL, length_conv _ (by rw [length_divL]; omega) _ (by rw [length_divL]; omega),
        length_divL]
      omega
    omega
  have sl : ∀ m, step κ f m = Q κ f f m / q := fun m => by
    change 1 / Q κ f f 0 * Q κ f f m = _; rw [← hq]; ring
  have lpos : (0 : ℝ) < cf cl 0 := by exact_mod_cast l0pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (ONE :: List.zipWith _ ((ch.take n).drop 1) (V.drop 1)).length = n
    simp only [List.length_cons, List.length_zipWith, List.length_drop, List.length_take]
    have := t.lV; omega
  · intro m
    change (cf (ONE :: ((cl.take n).drop 1).map fun c => c * ONE / (ch.headD 0 + E)) m : ℝ) ≤ _
    rw [headD_eq]
    cases m with
    | zero =>
      rw [cf_zero, sl, ← hq, div_self qpos.ne', one_mul]
    | succ m =>
      rw [cf_succ, cf_map _ (by simp), cf_drop, cf_take]
      have s0 : 0 ≤ step κ f (m + 1) * ONE := by
        rw [sl]
        have : 0 ≤ Q κ f f (m + 1) := tsum_nonneg fun z => mul_nonneg (S_nonneg hκ.le _ _ _) (mul_nonneg (fpos _) (fpos _))
        positivity
      split_ifs with hm
      · refine Nat.cast_div_le.trans ?_
        rw [show 1 + m = m + 1 by ring, sl]; push_cast at qh ⊢
        have h1 := low (m + 1)
        have hp : (0 : ℝ) < cf ch 0 + E := lt_of_lt_of_le (by positivity) qh
        rw [div_le_iff₀ hp, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ qpos]
        have h2 : (cf cl (m + 1) : ℝ) * (q * ONE) ≤ Q κ f f (m + 1) * ONE * (cf ch 0 + E) :=
          mul_le_mul h1 qh (by positivity) ((Nat.cast_nonneg _).trans h1)
        linarith
      · simpa using s0
  · intro m hm
    change _ ≤ (cf (ONE :: List.zipWith (fun c v => (c + (E * v / ONE + 1)) * ONE / cl.headD 0 + 1)
      ((ch.take n).drop 1) (V.drop 1)) m : ℝ)
    rw [headD_eq]
    cases m with
    | zero => rw [cf_zero, sl, ← hq, div_self qpos.ne', one_mul]
    | succ m =>
      have := t.lV
      rw [cf_succ, cf_zipWith _ _ _ _ (by simp only [List.length_drop, List.length_take]; omega)
        (by simp only [List.length_drop]; omega), cf_drop, cf_drop, cf_take, if_pos (by omega),
        show 1 + m = m + 1 by ring]
      refine le_trans ?_ (div_up _ _ l0pos)
      rw [sl, div_mul_eq_mul_div, div_le_div_iff₀ qpos lpos]
      have h1 := congrFun eQ (m + 1)
      have h2 := rm (m + 1)
      have h3 : σ⁻¹ ^ (m + 1) * E ≤ ((E * cf V (m + 1) / ONE + 1 : ℕ) : ℝ) := by
        refine le_trans ?_ (div_up _ _ one_pos)
        rw [le_div_iff₀ O]; push_cast
        have := t.hV (m + 1) (by omega)
        nlinarith [Nat.cast_nonneg (α := ℝ) E]
      have h4 : Q κ f f (m + 1) * ONE ≤ ((cf ch (m + 1) + (E * cf V (m + 1) / ONE + 1) : ℕ) : ℝ) := by
        rw [h1]; simp only [Pi.add_apply]; push_cast at h3 ⊢; rw [add_mul]
        linarith [up (m + 1)]
      have Q0 : 0 ≤ Q κ f f (m + 1) * ONE :=
        mul_nonneg (tsum_nonneg fun z => mul_nonneg (S_nonneg hκ.le _ _ _) (mul_nonneg (fpos _) (fpos _))) O.le
      calc Q κ f f (m + 1) * ONE * (cf cl 0) ≤ _ * (q * ONE) := mul_le_mul h4 ql lpos.le (Q0.trans h4)
        _ = _ := by push_cast; ring
  · change _ ≤ (((dot (ch.drop n) (W.drop n) / ONE + 1 + E) * ONE / cl.headD 0 + 1 : ℕ) : ℝ)
    rw [headD_eq]
    refine le_trans ?_ (div_up _ _ l0pos)
    have e1 : tl n (step κ f) = (1 / q) • (tl n (Q κ (hd n f) (hd n f)) + tl n r) := by
      funext m; simp only [tl, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      split_ifs
      · simp
      · rw [sl, eQ]; simp only [Pi.add_apply]; ring
    have ghh := (Q_main hκ hσ hs ghd ghd).2.1
    have b1 := nr_add_le p0 (Gd_mono p0 (tl_abs n _) ghh) (Gd_mono p0 (tl_abs n _) gr)
    have b2 : nr (pw σ) (tl n r) * ONE ≤ E := le_trans (mul_le_mul_of_nonneg_right (nr_mono p0 (tl_abs n _) gr) O.le) rE
    have b3 : nr (pw σ) (tl n (Q κ (hd n f) (hd n f))) * ONE ≤ ((dot (ch.drop n) (W.drop n) / ONE + 1 : ℕ) : ℝ) := by
      refine le_trans ?_ (div_up _ _ one_pos)
      have lc : ch.length ≤ 2 * n := by
        have hz : ∀ i, 2 * n ≤ i → cf ch i = 0 ∨ True := fun _ _ => Or.inr trivial
        have aux : ∀ l : List ℕ, (shift l).length = l.length := by
          intro l
          induction l with
          | nil => rfl
          | cons a l ih =>
            have g : ∀ (l : List ℕ) (a : ℕ), (go a l).length = l.length + 1 := by
              intro l
              induction l with
              | nil => intro a; rfl
              | cons b l ih => intro a; rw [go_cons, List.length_cons, ih, List.length_cons]
            rw [shift_cons, g, ih, List.length_cons]
        rw [hch]; unfold quad
        rw [aux, length_mulL, length_conv _ (by rw [length_divL]; have := t.lD; omega) _
          (by rw [length_divL]; have := t.lD; omega), length_divL]
        have := t.lD; omega
      have z1 : ∀ m ∉ range (2 * n), tl n (Q κ (hd n f) (hd n f)) m = 0 := by
        intro m hm
        have hm : 2 * n ≤ m := by simpa using hm
        have h1 := up m
        rw [cf_big (by omega)] at h1
        have h2 : 0 ≤ Q κ (hd n f) (hd n f) m := tsum_nonneg fun z =>
          mul_nonneg (S_nonneg hκ.le _ _ _) (mul_nonneg (hd_nonneg fpos _) (hd_nonneg fpos _))
        unfold tl; rw [if_neg (by omega)]
        push_cast at h1; nlinarith
      rw [(finite_size z1).2, sum_mul, dot_eq _ _ n (by simp only [List.length_drop]; omega)]
      rw [show 2 * n = n + n by ring, sum_range_add]
      have z2 : ∑ i ∈ range n, pw σ i * |tl n (Q κ (hd n f) (hd n f)) i| * ONE = 0 :=
        sum_eq_zero fun i hi => by unfold tl; rw [if_pos (mem_range.1 hi)]; simp
      rw [z2, zero_add]; push_cast; rw [sum_div]
      refine sum_le_sum fun i hi => ?_
      have hi := mem_range.1 hi
      rw [cf_drop, cf_drop]
      have h1 := up (n + i)
      have h2 : 0 ≤ Q κ (hd n f) (hd n f) (n + i) := tsum_nonneg fun z =>
        mul_nonneg (S_nonneg hκ.le _ _ _) (mul_nonneg (hd_nonneg fpos _) (hd_nonneg fpos _))
      have h3 := t.hW (n + i) (by have := t.lW; omega)
      unfold tl; rw [if_neg (by omega), abs_of_nonneg h2, le_div_iff₀ O]
      calc pw σ (n + i) * Q κ (hd n f) (hd n f) (n + i) * ONE * ONE
          = (Q κ (hd n f) (hd n f) (n + i) * ONE) * (ONE * σ ^ (n + i)) := by unfold pw; ring
        _ ≤ _ := mul_le_mul h1 h3 (by have := (p0 (n+i)).le; unfold pw at this; positivity) (Nat.cast_nonneg _)
    rw [e1, nr_smul, abs_of_pos (by positivity)]
    push_cast at b3 ⊢
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ qpos lpos]
    have b4 : nr (pw σ) (tl n (Q κ (hd n f) (hd n f)) + tl n r) * ONE
        ≤ (dot (ch.drop n) (W.drop n) / ONE : ℕ) + 1 + E := by
      calc _ ≤ (nr (pw σ) (tl n (Q κ (hd n f) (hd n f))) + nr (pw σ) (tl n r)) * ONE :=
            mul_le_mul_of_nonneg_right b1 O.le
        _ ≤ _ := by rw [add_mul]; linarith
    calc _ ≤ ((dot (ch.drop n) (W.drop n) / ONE : ℕ) + 1 + E : ℝ) * (q * ONE) :=
          mul_le_mul b4 ql lpos.le (by positivity)
      _ = _ := by ring

include hκ hσ hs in
/-- the bounds hold after any number of doublings -/
theorem iter_ok {n : ℕ} {D Kl Kh W V C : List ℕ} (t : Tab κ σ n D Kl Kh W V C) :
    ∀ (k : ℕ) (f : ℕ → ℕ → ℝ) (s : St), (∀ j, f j 0 = 1) → (∀ j i, 0 ≤ f j i) → (∀ j, Gd (pw σ) (f j)) →
      (∀ j, f (j + 1) = step κ (f j)) → Ok σ n (f 0) s → (iter n D Kl Kh W V C k s).ok ≠ 0 →
      Ok σ n (f k) (iter n D Kl Kh W V C k s)
  | 0, f, s, _, _, _, _, h, _ => h
  | k + 1, f, s, h1, h2, h3, h4, h, hok => by
      have aux : ∀ (k : ℕ) (s : St), (iter n D Kl Kh W V C k s).ok ≠ 0 → s.ok ≠ 0 := by
        intro k
        induction k with
        | zero => intro s h; exact h
        | succ k ih =>
          intro s h h0
          apply ih _ h
          change s.ok * _ = 0; rw [h0, zero_mul]
      have g1 := dbl_ok hκ hσ hs t (h1 0) (h2 0) (h3 0) h (aux k _ hok)
      rw [← h4 0] at g1
      exact iter_ok t k (fun j => f (j + 1)) _ (fun j => h1 _) (fun j => h2 _) (fun j => h3 _) (fun j => h4 _) g1 hok

end Dyson.Huge

end

/-! Its tables. -/

section

/-! ### The tables for 120 moments, in units of `2 ^ (-512)` -/

open Finset
open scoped BigOperators Nat

namespace Dyson.Huge
open Num (sumN sumN_eq σ hσ hs)

/-- `κ = 2 ^ (-5/3)`, multiplied by `2 ^ 512` and rounded down -/
def κN : ℕ := 4223194860970520740584574424491467313564310953613082247311516059932375457803223226062847204461879788242775073263735816584251704615411821763840136874349084

/-- influence of the higher moments on the lower ones -/
def tC : List ℕ := [6400494175570590872923553704019328341532710389964696554816900344462238619876923187693395291488515913543151699903535111, 1321547550040355991100210586567605176468695739624653283595758673920628133194088259006904625328785721324283533619280274587, 91710710374097249276456700197911465386496843516184960984141695703117112615977629162082269902299044592073300405656289821408, 3850067840299139590362028798883022204942768046701186968604463302120406002659024833262571771873844482419041253277675821714936, 116391037630582634264184587207743502577488952703878683329978113076551682579930521429835245864171598275781799299774075307010633, 2758853391742956047664923508795067080509730749065258940676318502852633624036946407574025530425753067786659799174881754773100511, 53933909639526007541321255666934745086815701650811273205715919695150643453555911296422872898988532424236694840916373307428558897, 899272508128312526465022052774767884346901344909541321342073208944223101211634697739898323738402048394751612294613350845154914092, 13097622912547935533511896591939429571036362417739167238338682832978954550464188340453754333160129138608302033242440196660179375921, 169640259952309337998706282719727645755043364586535473790187651893990459783865654698187146816817201946795945246602687615381720838879, 1981195519042999781558235885399529257704924617136586942673505365962067594699313858445893300738347762302376947465511709051351600484569, 21096032909720913960099381155827980067432139012575427499688112487715479339320146932868486612071992052976533639518492214323139296812061, 206671671239872221411257117920015097619147068309303219668622738072694812819025946635961982412357396770806898871853321003379544266519607, 1876891040955591556565915987172904586121276921937758500809903222383908696253976545817643959724752293980657722190849565854024584589409365, 15901525979947891470687335642657899816682873425118465515133722604688678898900495688775883722290065826261843031072836326286698713022203689, 126370391179638440243377183720352612673056693146164734220063574061414509708956330064876149974595897966919874959593329544524647778109490415, 946466335940422472224559426850793483336254304186694984026893379066908497161966569757534066413346068365997639811211070036004268538639176199, 6708201869311443961635039899980151361722147553522845298369728174925332173000934826038199804249541404325945796047898304706378899695074595578, 45156785340075273324022968802185826339637740496494978332768173609672486577775552527419319971678198198437867763290113600031734800437456943482, 289636510855109387894677840805753713921336830151026673564653851064268021662012407253211581354588133894228221694282419649534139548761831357015, 1775191247382234147810555062345090034510320831703327955998034905032703402617778414422338268450143807329824616727359285046598289725183767072934, 10423650847633691285787229409957392666859095050558697550280152134452696141246320236254972511277578027210505164975205237250607347121273892216488, 58774653886597181364217037582016503981863980899291432512015536102792955601490016945545141681115672530273900851494016830684902207228232251950636, 318914797801796757865022110147816712332979160403950820104177451356411335506034091197324479420722900370307047111153415314040596389457263544432632, 1668441388118419610425284129534549308658681996220769996560839012310343773048290495668145948817621455976499828268560544222979348652540124545466379, 8430725749291822972592744601229212990593508375104665603384474360353043496360018329829816644113471917333609695179974076996405678678313361828021466, 41213549492641986581447507361406660328514987197165176890030395900401049538602791631897104161328616806062001942472371566880918080956611550285956011, 195201888454727065900202557092401801373793143431208259793577676140365809848703723304456630632552069072725233863481037836259318783756423549315741663, 897006491522378873234180393263190749391226118014227123593238401768245917979146085866452542360964540170610343708381467648315700731992950730204043145, 4004325974702166550912151250694294817661223228124873193791348114093756919733883897654076867391833552647982050902129600949835145586091798884026648460, 17386046849920016841561281315779750520886541954690215354388905243565468300454333358906881311186024352370718388693549376251772640791063016771122444393, 73500408158422720865106401335997094420940107777017152492432924348621576105139778422980059006734887098271522827124762767342496871067222531342199673748, 302861503832840171888481469371639942959280503667854290979973804934293381771611768737388321114370675493413265632566951029693214321627666244974432540795, 1217538776979864927262427538032987804092120249244565868404364332064204837590216425768573120321885566782999134090283187140569086244065948129542156332123, 4779677773345927908888635992505524376862740133961316855696925348116229975008069784007764907876163634797590316732714211735050935852226012953737823017364, 18338349799367420514502472716342803580650993384880700729328447886633475134367000804063180844206505849786469431048394725404361073523714947181835071149069, 68819979270213529082799448740329778426116313157926214990876896905755682024057045181945461323127919662606514939868803995561240371575908665828939805964218, 252806513660200128408714130458581746491050905948357454420929681386331372672092465230393041570888695095978327549699996206902491240132855996757882261904876, 909682404680981855769268570350441172090339250161986878404128937719922016781377311063912076375852168756547095078778518935526301055084675631163468628998537, 3208563038147853943032344841990149110396485601879227961474621601530030707293902547608110058234623509981449698742076341861870932195355842300630146929268495, 11100087764786975514080524670157965610265559868741112775971620552761343689127792293999595456186451310810600086706396269473000253650312653331749626387321714, 37687616396247341057701913826177689010137568545179967572026049016992105141710058434965484315923751864025449906528705119929436104164771627547421679217370612, 125653718520369541462244496891174085315867416461851871541243729919940878933315114353550070262412927113266048088000799817851428435136930956610001277000418968, 411615788933929941574537016887609452190288868224449606835443188117285653121321673028706676956741983721511033414599596279102669190793705256036900848491242662, 1325478751203957410366412898509539703361352564643850098672988000047322277470636836591265004207470347871287284907707073478724712040977648229786637049730674575, 4197888565289822086473154737368924642848325172117960471813231148020550971403534304844262887384155170597692236399285277694735712561106254139527970250666765778, 13081867677694284946525834905216545773563152267104321831398244966004099900776936777626884435178309304405563012594922211875953187795989172217630459343132911241, 40131304914649528057902847543569885836377049611868490363217403816675178605661390373198666796544248892014583161517203386958094870831120945426827009872758519478, 121243015085769291593947657610781548639212030143892200246625217754697968283229880747455464485935931726360486135669165974075392176533695899701902959337712659393, 360883593958701051567726476326487357315708060274326921060368222541386507751049881569888303959916951905597485108022237636881402870132397775649658999482674403262, 1058726752924619598179358016202444616548643063279802857114747194375524246516667241520019156741177609360898760931465989805261030216583322149953630492651489085147, 3062450919777847397643397991310085898305573574681427607243439226075916120169174867022346949345155738358367633880430063794737299178732976016969692224401327424414, 8737320711676447540557450638961578666680202902690214287183826178299795731106269096541676846959690914173850478783478359656190578142769743754628063545619536483085, 24595764031598146198957158689121054019554837776284951544506035989932329418614188198192344439753245405406849330907463805840967779631854243626792659903478300107177, 68337369816894069868792623866669949729661929359232998418225992429333410519388034095659314195669297761729482061767220131660778532160255363305998815383668583180803, 187460354174114847722043522025019353238744503680580618242495865615186545173372007227153136257621407536653524986424926373079003489208455088936602966694910729346573, 507862113318850458644006860350649679997760078794144181970665958109402663647639786559174129558488020318886705648256630211331041438112985756337142763607771756795328, 1359234289760884330244630066159597759979701309242664647954277880129510855841855798431988229817148227999480011023492367311906862897497783723748241318730038260343881, 3594819421768184216675592715251418159893646635545153125033843487722658741476094255567627634204047448758400549071087311748449165652615461218383717433918113925418698, 9397485805188843067258081428571066331272404668092193516209252755634763169069312770162116293490617925563558002238856185107837780226184369285460607049899975367402826, 24289099289766117230885846309914297617863879755632541969580878838985789588700421991256121947584765103948712471600507718622182976033802273415413569821103481086823756, 62084828591456670482106233197231710632573498280249932120585348953186649396595183433408375188252208947407958166011015250523766089500283205061196295780678916586508206, 156978163760422683743344178244548221309585519787034772427084532922039435887066657423509884824657572445951223160305673788130897637948413909389429623700160978501549474, 392712152486273099066965712493576983270551449080323030298861841454317293291940342738087065836982541595349490025839286023301285422404941605925913556349158281850480405, 972274574029627493329398069267518813203688622678123139626729872358067856157936542829860341035874118768971805744568892219415902706601603088253952659133161924227683402, 2382746438883344843010968144025362815022407332977579381919462859163376982390672167316104071791255242834133067288715375422090372717539913260915549960629504520718777937, 5781395601918967640910275836916571870221635847220812751280947911032474313985088760302304846449929716010069720376182010658387686192647919866234676828193558982392881772, 13891275456026449595354230087553185730056544228822921269485475835704856909374349514956633779562532703887284732263974641896289635500340940740196592458368000115726287589, 33059164010303693825907022643941914314398175776727806545399672496600571525010849980796621834689134518221901849543436526205878098587001796451266283955741618207500195346, 77940806386681961205370515018655015391602969217798791862275500998085280135026237286186406246545482971131139794614072472068493618385758276114724469840567386072613116626, 182071323471722630022906751064236902378315775917388022360491223735685491685297095413230257319513988017268742092366824897028599986395924255872171217415197082626745603614, 421502016579287359698274659714469553267995405686160933967399048211532502523644759154346784756471732918401398258544562666689589128670108465040272219224788594292558557051, 967196325421921125779403316861544332120026559373299349917212456410180045777970323294380222122656102567983116501845524374762552825917978169381271088808102011333823397688, 2200187078531286458168552793128229859539299694656502770366652904937643856028976032415735917268713418133926246542880413614536993980356358022315176492406045516174497769006, 4962556732323101197267529402311938663962229080580380970589223700451647383289526003932283426337590055869532388560762792094070372383694984904667113869194987242072162376066, 11099951015441006210988521512526573621500059004055173132599162868758646530234544475738361515469195242977237182512658877203173682266949731642635740795513231333106003193737, 24624822967955754370097808887067795297433737885299014754229078918358958560458729762964505495364739198292246329340351713846558234577154910753469393661888854139081714525397, 54190914641206291764487457557545149832999184423800847527172091863027606911711390910470457397533910893642624019704927570225733731507893160975479145310678611490897827385115, 118316175590975087601413601405516185504257470283474503520305666427036945582132998385623703294105343774273818348755959516477484137766883776714596186070153178498184383705214, 256322790367423166582358388948251979908603752433219951933686342893483750754882032853417007516796186298763318045285905835071954135114793689081221891900525903147772611423096, 551080746734291301606350737963515062839178807495019875869224753055011238573445407305941996694812860720681681899305947014083311090469347965637287811938685074535639608028992, 1175942209881177736841334240809378757918937093549178973012956752423564523406372437061039657530425600237503138064316190026712225646805271392650938773466292212905000141741048, 2490896404775849704411797980387335717013557725616817803255386118207120780885516888061268809801207569137739204014199412678352344338893146644132548518841665786694875016891204, 5238162769125832111160502850986940230132876552282514981128453631850855770414967522313050162902681341400615634179672951161351585668304336012272257101407402839455463560193647, 10937276014037724509052555841602441843425114147118112033950622510841379684867078118531540849303811463738635257838816385363035485291650367479364119878377751222585371761373595, 22677648534219053175159756635946582841575841167776525141775335064585975309034908047472181423615510085934848227020312589417615025945576751075198156418867426412778907810724820, 46697752201535363239739862222470976154508025586948300144901322199644931941213360811914031543059560214939773883910965928653564561062009696737275497445790083260220988274358753, 95510731099538055128735069594228617660365864464044626691527039498591937560165115465808263833991631994798951964769468074841660333692622281937701650003401094525094164512607259, 194050364165967852978417800218950686853377198185499628980175997374438205933358232007354191852928074437892655690028053415071008452459617839162421637159627255469400585536403648, 391678285727246428426503706655098995820448899094802153515619283224296303302215011746206710881014392297757957659733388533458484695714566654908404954374567715635440601885390165, 785493746659806487827855384216397245448153905320132047953068129699218867084142300487392614353671463482014952898053670556619033521218129028247687229079412617509456846579293462, 1565303288192669765681305011530289181465913240117864858532835666914895860638471984736446104251478283839171307819174326574122107731054677698920016194357878547925913285425279612, 3099845294518230912178769658929519484197946855757108978308811724412896688880614211338446541640541615917476490773734665197203315826448717731017857662335003705477426162039591645, 6101118582544399807671664384301263657557044277789523991873036050862494849789406378046476807786741381191260688930390148806672487436363870897742146127904987565317587846903780633, 11935702330931908187664482100280453975795853379653063108731091743451837892578885514454694478601983178212504870890634646086930593563459657179326834875327013169884044635384847207, 23211099424045686270505064112114266592561796694108178280344577806046698291935330174276168407603037102005878062357006184321605401176724518282240350756244424367359498094844034599, 44873697855047457994857447523785587749455361712772557531953783352504735367917970748284505719590745261373420594906405881740162030193194488247527742755699866171561312834210139996, 86253095729684350770088030930510875285387907106711650062564402584095475142517949439629345692649574922213891933096403778938300585397026140436701626029487384490119519633899566969, 164847202560568463789763344361674022584032602826279901131295209057272332863115035228921801231066900464610313104997359829505441226071183599926378737241424875936223797546771416920, 313291806568373389762336083683224903811932561100530165953248423234929245759513601506532177854539640542238177096463814096292481869274698520930328736123401177550551753518379552378, 592124083479458778881179972578826797530313273580012574735806304560380406276184102220373776087332700620278698879152498873596699167609423664054213703601000728222391965695851785922, 1113031619625272040561860027838761898277499544172053067900702709877013337562636563398769461338317822420434708520331130201715510721778918830282012199240023095381044224841058403190, 2080977742381157801602926138181354249773845186391607807621621737737662850426268928952663597659382268396117239889108048314678873139741993725231243107218975669908684575570831832989, 3870132461385311442249582272795135673535511476518075915231625663787866921972977848661221833710299413436940492917790022770215079570661776661565040813354902767035249126270679294527, 7160036759805193099587154616786801012308508174436555146627302750841024365726206993292443398179353260557545869173250671711874172797069503980109768898943548739179589987733545401847, 13178547659465806426852434489073675869497155842918837580287422738907911499371923362881537315044325609483564568070568537960958603547770703464155745669776143638711894911980320988017, 24133142801589650456041438746770595398605295825397293702522482227230952799520492909781506741735900015904844415456081614876168635700280013140550769039101799491412486335930412301451, 43972861298804683403986622159301768150878980828628120616154139742209929787215093710643443766177545455140162549021237541079958898688340566393405686351006817976623141839499235513591, 79727823299403698260919268396898103990750762891519686728651385936700310416394780544651398240917185683291850748101531417779528634436486152746843167618505426409791026962004735267905, 143852898902757597490948998188631091289597390015662881901776518171256030968936540387162820373448435233779428954866715206228465375808236088315206352810645519794346217271922967608456, 258308937762360124125171630023228242708609462702887057252089648290843516003899357670163336010106790471343326973347402520222878021203433548553318102421168844161592937427358358125264, 461636702121418922241192429153552655833115944895461276717715073581491241784488242386043938380188840821365628977160666536928938527812032590478211950259600981783105263094105897345251, 821161732671229059565189819341936013287169655245406637690518640395708467310548196909369199024268937035454131563028959393365547094902500104576936538910729400041930032711355781251495, 1453956394505452999306469828891827809015784426289915998029802990341783776959596766110993056880294603922968390034238647246744657624845658651560536812188948976310533668674130549161604, 2562681594970186007031635356445893004869095380814286061058755695659651530667079077041072975510808256012151900805562351027632338063009099161447881155135937477372041672618577855835166, 4496599986459987418626136046505273109331141191671152435523450810354960017648957045538363969158767710891332647269469663960288284891175717984321055396595773915517973565220084945289206, 7854986205679622445648152848041951622380461724108037582271347342157301677894606058043685529327894480297059783312583207730505376388178960246378962578816211424224510216649664688000217, 13661641700455089755104724029230134731050168114612174345535811930716285213740813720155802052151426220457461820372525486903800043138532595849382128331698087007740324693122671248150253, 23658155556491299482369953715380082721538472845128924286297895245332937659176355512338096528084365265976356846765737769972535450158255006850360310094413702413821642590417506924685495, 40794645233935997432024050214815140075066010481788284799927311275014456793978351986363671770022581141799048873402761725195106213633279687503588104987347634353511399948097874858584937]

def tD : List ℕ := dTab 240 0 1
def tKl : List ℕ := pTab ONE κN 0 240 ONE
def tKh : List ℕ := pTab ONE (κN + 1) 1 240 ONE
def tW : List ℕ := pTab 25 43 1 240 ONE
def tV : List ℕ := pTab 43 25 1 120 ONE

theorem O : (0 : ℝ) < ONE := by exact_mod_cast one_pos

/-- `κ` lies between its two neighbours in the table -/
theorem κ_bounds {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) :
    (κN : ℝ) / ONE ≤ κ ∧ κ ≤ ((κN + 1 : ℕ) : ℝ) / ONE := by
  have O := O
  have h1 : κN ^ 3 * 32 ≤ ONE ^ 3 := by decide +kernel
  have h2 : ONE ^ 3 ≤ (κN + 1) ^ 3 * 32 := by decide +kernel
  constructor
  · by_contra hc; push Not at hc
    have h3 := pow_lt_pow_left₀ hc h0.le (n := 3) (by norm_num)
    rw [h, div_pow, div_lt_div_iff₀ (by norm_num) (by positivity)] at h3
    have h4 : (κN : ℝ) ^ 3 * 32 ≤ ONE ^ 3 := by exact_mod_cast h1
    linarith
  · by_contra hc; push Not at hc
    have h3 := pow_lt_pow_left₀ hc (by positivity) (n := 3) (by norm_num)
    rw [h, div_pow, div_lt_div_iff₀ (by positivity) (by norm_num)] at h3
    have h4 : (ONE : ℝ) ^ 3 ≤ ((κN + 1 : ℕ) : ℝ) ^ 3 * 32 := by exact_mod_cast h2
    linarith

theorem tD_eq : ∀ i < tD.length, (cf tD i : ℝ) = Dn i := by
  intro i hi
  have : (cf tD i : ℝ) = Dn (0 + i) := cf_dTab 240 0 1 i (by unfold Dn; simp) (by rwa [tD, length_dTab] at hi)
  rwa [zero_add] at this

theorem tKl_low {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) (i : ℕ) : (cf tKl i : ℝ) ≤ ONE * κ ^ i :=
  pTab_low one_pos (κ_bounds h0 h).1 240 ONE i ONE le_rfl

theorem tKh_up {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) : ∀ i < tKh.length, ONE * κ ^ i ≤ (cf tKh i : ℝ) := by
  intro i hi
  exact pTab_up one_pos h0.le (κ_bounds h0 h).2 240 ONE i ONE (by rwa [tKh, length_pTab] at hi) O.le le_rfl

theorem tW_up : ∀ i < tW.length, ONE * σ ^ i ≤ (cf tW i : ℝ) := by
  intro i hi
  exact pTab_up (M := 25) (k := 43) (by norm_num) (by norm_num) (by norm_num) 240 ONE i ONE
    (by rwa [tW, length_pTab] at hi) O.le le_rfl

theorem tV_up : ∀ i < tV.length, ONE * σ⁻¹ ^ i ≤ (cf tV i : ℝ) := by
  intro i hi
  exact pTab_up (M := 43) (k := 25) (by norm_num) (by norm_num) (by norm_num) 120 ONE i ONE
    (by rwa [tV, length_pTab] at hi) O.le le_rfl

theorem tC_check : ∀ k < 120, (3149802625 / 10000000000 * (68 / 25) : ℚ) ^ (k + 120) * Num.AQ k 120 * ONE
    ≤ cf tC k * (43 / 25) ^ 120 := by decide +kernel

theorem tab {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) : Tab κ σ 120 tD tKl tKh tW tV tC where
  n0 := by norm_num
  lD := by rw [tD, length_dTab]
  lK := by rw [tKh, length_pTab]
  lV := by rw [tV, length_pTab]
  lW := by rw [tW, length_pTab]
  hD := tD_eq
  hKl := tKl_low h0 h
  hKh := tKh_up h0 h
  hW := tW_up
  hV := tV_up
  hC := by
    intro k hk p hp
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hp
    have κl := Num.κ_le h0 h
    have y0 : 0 ≤ κ * (σ + 1) := by positivity
    have h1 := A_dec (σ := σ) (y := κ * (σ + 1)) y0 (by norm_num) (K := 119) (P := 120)
      (by norm_num; linarith) (by norm_num; linarith) (k := k) (by omega) d
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have c := tC_check k hk
    have c' : ((3149802625 / 10000000000 * (68 / 25) : ℝ)) ^ (k + 120) * A k 120 * ONE ≤ cf tC k * (43 / 25) ^ 120 := by
      rw [← Num.AQ_eq]; have c2 := (Rat.cast_le (K := ℝ)).2 c; push_cast at c2; exact c2
    rw [div_le_div_iff₀ (by positivity) O]
    refine le_trans ?_ c'
    have h2 : κ * (σ + 1) ≤ 3149802625 / 10000000000 * (68 / 25) := by norm_num; linarith
    gcongr
    exact A_nonneg _ _

end Dyson.Huge

end

end

/-! ## 67. The same in small portions, and the change to 60 moments -/

section

set_option maxRecDepth 20000
open Finset Filter Topology
open scoped BigOperators Nat
namespace Dyson.Huge
open Num (sumN sumN_eq σ hσ hs)

theorem cf_range (f : ℕ → ℕ) (n i : ℕ) : cf ((List.range n).map f) i = if i < n then f i else 0 := by
  unfold cf; rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  split_ifs with h
  · rw [List.getElem?_range h]; rfl
  · rw [List.getElem?_eq_none (by simpa using h)]; rfl


section calculation
open Lean Meta Elab Term

deriving instance DecidableEq, ToExpr for St

namespace Fast

def axpy (x : ℕ) : List ℕ → List ℕ → List ℕ
  | [], r => r
  | b :: l, [] => x * b :: axpy x l []
  | b :: l, c :: r => (x * b + c) :: axpy x l r

def conv (l r : List ℕ) : List ℕ := l.foldr (fun a s => axpy a r (0 :: s)) []

def shift (l : List ℕ) : List ℕ := l.foldr (fun a s => List.zipWith (· + ·) (a :: s) (s ++ [0])) []

def quad (e : ℕ) (D K f : List ℕ) : List ℕ :=
  let F := List.zipWith (fun a d => a * MM / d + e) f D
  shift (List.zipWith (fun c y => c * y / MO + e) (conv F F) (List.zipWith (· * ·) D K))

def dbl (s : St) : St :=
  let cl := quad 0 tD tKl s.lo
  let ch := quad 1 tD tKh s.hi
  let E := (2 * ((List.zipWith (· * ·) s.hi tC).sum / ONE + 1) * s.T + s.T * s.T) / ONE + 1
  let l0 := cl.headD 0
  let h0 := ch.headD 0 + E
  ⟨ONE :: ((cl.take 120).drop 1).map fun c => c * ONE / h0,
   ONE :: List.zipWith (fun c v => (c + (E * v / ONE + 1)) * ONE / l0 + 1) ((ch.take 120).drop 1) (tV.drop 1),
   ((List.zipWith (· * ·) (ch.drop 120) (tW.drop 120)).sum / ONE + 1 + E) * ONE / l0 + 1,
   s.ok * min 1 l0⟩

def iter : ℕ → St → St
  | 0, s => s
  | k + 1, s => iter k (dbl s)

end Fast

unsafe def evalStUnsafe (e : Expr) : MetaM St := evalExpr St (mkConst ``St) e
@[implemented_by evalStUnsafe] opaque evalSt (e : Expr) : MetaM St

elab "lit3% " t:term : term => do
  let e ← elabTermEnsuringType t (mkConst ``St)
  synthesizeSyntheticMVarsNoPostponing
  return toExpr (← evalSt (← instantiateMVars e))

/-- the calculation of the kernel, `n` doublings -/
noncomputable def it (n : ℕ) (s : St) : St := iter 120 tD tKl tKh tW tV tC n s

theorem it_add (i j : ℕ) (s : St) : it (i + j) s = it j (it i s) := by
  induction i generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.succ_add]; exact ih _

end calculation

/-- from here on 60 moments in units of `2 ^ (-256)` are enough -/
def middle (s : St) : Big.St := ⟨(List.range 60).map fun i => cf s.lo i / 2 ^ 256, (List.range 60).map fun i => cf s.hi i / 2 ^ 256 + 1,
  (sumN 120 (fun i => if i < 60 then 0 else cf s.hi i * cf tW i) / ONE + 1 + s.T) / 2 ^ 256 + 1, s.ok⟩

theorem middle_lo (s : St) : (middle s).lo = (List.range 60).map fun i => cf s.lo i / 2 ^ 256 := rfl
theorem middle_hi (s : St) : (middle s).hi = (List.range 60).map fun i => cf s.hi i / 2 ^ 256 + 1 := rfl
theorem middle_T (s : St) : (middle s).T
    = (sumN 120 (fun i => if i < 60 then 0 else cf s.hi i * cf tW i) / ONE + 1 + s.T) / 2 ^ 256 + 1 := rfl

theorem middle_ok {f : ℕ → ℝ} (fpos : ∀ i, 0 ≤ f i) (gf : Gd (pw σ) f) {s : St} (h : Ok σ 120 f s) : Big.Ok σ 60 f (middle s) := by
  obtain ⟨len, lo, hi, hT⟩ := h
  have O := O; have O6 := Big.O
  change nr (pw σ) (Big.tl 120 f) * ONE ≤ s.T at hT
  have OO : (0 : ℝ) < (ONE : ℝ) * ONE := mul_pos O O
  have e64 : (ONE : ℝ) = Big.ONE * 2 ^ 256 := by
    have : ONE = Big.ONE * 2 ^ 256 := by decide +kernel
    rw [this, Nat.cast_mul, Nat.cast_pow]; norm_num only
  have p64 : (0 : ℝ) < 2 ^ 256 := by positivity
  have p0 := fun l => pw_pos hσ l
  have dn : ∀ x : ℕ, ((x / 2 ^ 256 : ℕ) : ℝ) * 2 ^ 256 ≤ x := fun x => by exact_mod_cast Nat.div_mul_le_self x (2 ^ 256)
  have up : ∀ x : ℕ, (x : ℝ) ≤ ((x / 2 ^ 256 + 1 : ℕ) : ℝ) * 2 ^ 256 := fun x => by
    have := Nat.lt_div_mul_add (a := x) (b := 2 ^ 256) (by norm_num)
    have : x ≤ (x / 2 ^ 256 + 1) * 2 ^ 256 := by rw [add_mul]; omega
    exact_mod_cast this
  refine ⟨by rw [middle_hi, List.length_map, List.length_range], fun i => ?_, fun i hi' => ?_, ?_⟩
  · rw [middle_lo, Big.cf_range]; split_ifs
    · refine le_of_mul_le_mul_right ((dn _).trans ((lo i).trans_eq ?_)) p64
      rw [e64]; ring
    · have := fpos i; simp only [Nat.cast_zero]; positivity
  · rw [middle_hi, Big.cf_range, if_pos hi']
    refine le_of_mul_le_mul_right (le_trans ?_ ((hi i (by omega)).trans (up _))) p64
    rw [e64]; exact le_of_eq (by ring)
  · -- the rest
    have g60 := Big.Gd_mono p0 (Big.tl_abs 120 f) gf
    have split : Big.tl 60 f = Big.hd 120 (Big.tl 60 f) + Big.tl 120 f := by
      funext l; change Big.tl 60 f l = Big.hd 120 (Big.tl 60 f) l + Big.tl 120 f l
      unfold Big.hd Big.tl
      by_cases h1 : l < 120
      · rw [if_pos h1, if_pos h1, add_zero]
      · rw [if_neg h1, if_neg h1, if_neg (by omega), zero_add]
    set S := sumN 120 (fun i => if i < 60 then 0 else cf s.hi i * cf tW i) with hS
    have a1 := Num.size_fin (w := pw σ) (f := Big.hd 120 (Big.tl 60 f)) (n := 120)
      (r := fun i => if i < 60 then 0 else cf s.hi i * cf tW i) (c := (ONE : ℝ) * ONE) (b := (S : ℝ) / (ONE * ONE)) p0
      (fun m hm => by unfold Big.hd; rw [if_neg (by omega)]) OO (fun m hm => by
        unfold Big.hd Big.tl; rw [if_pos hm]
        split_ifs with h1
        · simp
        · rw [abs_of_nonneg (fpos m)]; push_cast
          have h3 := tW_up m (by rw [tW, length_pTab]; omega)
          calc pw σ m * f m * (ONE * ONE) = (f m * ONE) * (ONE * σ ^ m) := by unfold pw; ring
            _ ≤ _ := mul_le_mul (hi m hm) h3 (mul_nonneg O.le (by positivity)) (Nat.cast_nonneg _))
      (by rw [div_mul_cancel₀ _ OO.ne'])
    have a2 : nr (pw σ) (Big.tl 60 f) ≤ (S : ℝ) / (ONE * ONE) + nr (pw σ) (Big.tl 120 f) := by
      conv_lhs => rw [split]
      exact (nr_add_le p0 a1.1 g60).trans (by linarith [a1.2])
    have a3 : nr (pw σ) (Big.tl 60 f) * ONE ≤ ((S / ONE + 1 + s.T : ℕ) : ℝ) := by
      have t := mul_le_mul_of_nonneg_right a2 O.le
      have u : (S : ℝ) / ONE ≤ ((S / ONE + 1 : ℕ) : ℝ) := div_up _ _ one_pos
      rw [add_mul] at t
      have e : (S : ℝ) / (ONE * ONE) * ONE = S / ONE := by rw [← div_div, div_mul_cancel₀ _ O.ne']
      rw [e] at t; push_cast at u ⊢; linarith
    rw [middle_T, ← hS]
    refine le_of_mul_le_mul_right (le_trans ?_ (a3.trans (up _))) p64
    rw [e64]; exact le_of_eq (by ring)

end Dyson.Huge

end

/-! ## 68. The comparison magnet: weight, moments, start -/

section

/-!

The weight of the spin `s` is `(1 + s ^ 2 / 21) ^ 16 * exp (-(1.51 * s ^ 2 + 10 ^ (-50) * s ^ 4))`. -/

open Finset Filter Topology MeasureTheory
open scoped BigOperators Nat

namespace Dyson.W
open Dyson.Phi Dyson.GT Dyson.Ord
open Num (sumN sumN_eq σ hσ hs)

/-- `1 * 3 * 5 * ... * (2 * l - 1)` -/
def odd : ℕ → ℕ
  | 0 => 1
  | l + 1 => (2 * l + 1) * odd l

theorem odd_pos : ∀ l, 0 < odd l
  | 0 => one_pos
  | l + 1 => Nat.mul_pos (by omega) (odd_pos l)

theorem mo_up {q p : ℝ} (hq : 0 < q) (hp : 0 < p) : ∀ l, mo (ex p q) l ≤ odd l / (2 * p) ^ l * mo (ex p q) 0
  | 0 => by simp [odd]
  | l + 1 => by
      have h := parts hq p l
      have m2 := mo_pos hq p (l + 2)
      have i := mo_up hq hp l
      have : mo (ex p q) (l + 1) ≤ (2 * l + 1) / (2 * p) * mo (ex p q) l := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
      refine this.trans ((mul_le_mul_of_nonneg_left i (by positivity)).trans (le_of_eq ?_))
      rw [odd, pow_succ]; push_cast; field_simp

theorem mo_low {q p : ℝ} (hq : 0 < q) (hp : 0 < p) {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) (h1 : 4 * q * (2 * n + 1) ≤ δ * (2 * p) ^ 2) (h2 : (n : ℝ) * δ ≤ 1) :
    ∀ l ≤ n, odd l / (2 * p) ^ l * mo (ex p q) 0 * (1 - l * δ) ≤ mo (ex p q) l
  | 0, _ => by simp [odd]
  | l + 1, hl => by
      have h := parts hq p l
      have h' := parts hq p (l + 1)
      have m3 := mo_pos hq p (l + 3); have m1 := mo_pos hq p (l + 1); have m0 := mo_pos hq p l; have mz := mo_pos hq p 0
      have i := mo_low hq hp hδ n h1 h2 l (by omega)
      have ln : ((l : ℝ) + 1) ≤ n := by exact_mod_cast hl
      push_cast at h' ⊢
      have a : 2 * p * mo (ex p q) (l + 2) ≤ (2 * n + 1) * mo (ex p q) (l + 1) := by
        have : 0 < q * mo (ex p q) (l + 3) := mul_pos hq m3
        change (2 * ((l : ℝ) + 1) + 1) * mo (ex p q) (l + 1) = 2 * p * mo (ex p q) (l + 2) + 4 * q * mo (ex p q) (l + 3) at h'
        nlinarith
      have b : 2 * p * mo (ex p q) (l + 1) ≤ (2 * l + 1) * mo (ex p q) l := by
        have := mul_pos hq (mo_pos hq p (l + 2)); nlinarith
      -- the quartic term is small
      have c : 4 * q * mo (ex p q) (l + 2) ≤ δ * ((2 * l + 1) * mo (ex p q) l) := by
        have c1 : 4 * q * (2 * p * mo (ex p q) (l + 2)) ≤ 4 * q * ((2 * n + 1) * mo (ex p q) (l + 1)) := mul_le_mul_of_nonneg_left a (by positivity)
        have c2 : 4 * q * (2 * n + 1) * mo (ex p q) (l + 1) ≤ δ * (2 * p) ^ 2 * mo (ex p q) (l + 1) := mul_le_mul_of_nonneg_right h1 m1.le
        have c3 : δ * (2 * p) * (2 * p * mo (ex p q) (l + 1)) ≤ δ * (2 * p) * ((2 * l + 1) * mo (ex p q) l) := mul_le_mul_of_nonneg_left b (by positivity)
        have c4 : 2 * p * (4 * q * mo (ex p q) (l + 2)) ≤ 2 * p * (δ * ((2 * l + 1) * mo (ex p q) l)) := by nlinarith
        exact le_of_mul_le_mul_left c4 (by positivity)
      have d : (2 * l + 1) * mo (ex p q) l * (1 - δ) ≤ 2 * p * mo (ex p q) (l + 1) := by nlinarith
      have x0 : 0 ≤ δ * l := by positivity
      have dn : δ ≤ 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) l]
      have e : (1 - ((l : ℝ) + 1) * δ) ≤ (1 - l * δ) * (1 - δ) := by nlinarith [mul_nonneg x0 hδ]
      rw [odd, pow_succ]; push_cast
      have f : 0 ≤ (odd l : ℝ) / (2 * p) ^ l * mo (ex p q) 0 := by positivity
      have g : (2 * l + 1) * ((odd l : ℝ) / (2 * p) ^ l * mo (ex p q) 0 * (1 - l * δ)) * (1 - δ) ≤ 2 * p * mo (ex p q) (l + 1) :=
        le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left i (by positivity)) (by linarith)) d
      refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left e (mul_nonneg (by positivity : (0:ℝ) ≤ 2 * l + 1) f)) (le_trans (le_of_eq (by ring)) g))) (show 0 < 2 * p by positivity)
      field_simp

/-- the weight -/
noncomputable def wt (s : ℝ) : ℝ := (1 + s ^ 2 / 21) ^ 16 * ex (151 / 100) (1 / 10 ^ 50) s

theorem q0 : (0 : ℝ) < 1 / 10 ^ 50 := by positivity

theorem wt_sum (p s : ℝ) (l : ℕ) : s ^ (2 * l) * ((1 + s ^ 2 / 21) ^ 16 * ex p (1 / 10 ^ 50) s)
    = ∑ j ∈ range 17, ((Nat.choose 16 j : ℝ) / 21 ^ j) * (s ^ (2 * (l + j)) * ex p (1 / 10 ^ 50) s) := by
  rw [add_comm (1 : ℝ), add_pow, show 16 + 1 = 17 from rfl, sum_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [one_pow, div_pow, ← pow_mul, mul_add, pow_add]; ring

theorem wt_int (p : ℝ) (l : ℕ) : Integrable fun s => s ^ (2 * l) * ((1 + s ^ 2 / 21) ^ 16 * ex p (1 / 10 ^ 50) s) := by
  simp only [wt_sum]; exact integrable_finsetSum _ fun j _ => (int_pow q0 p (l + j)).const_mul _

theorem wt_mo (p : ℝ) (l : ℕ) : mo (fun s => (1 + s ^ 2 / 21) ^ 16 * ex p (1 / 10 ^ 50) s) l
    = ∑ j ∈ range 17, ((Nat.choose 16 j : ℝ) / 21 ^ j) * mo (ex p (1 / 10 ^ 50)) (l + j) := by
  unfold mo; simp only [wt_sum]
  rw [integral_finsetSum _ fun j _ => (int_pow q0 p (l + j)).const_mul _]
  exact sum_congr rfl fun j _ => integral_const_mul _ _

theorem ex_mul (p q s c : ℝ) : Real.exp (c * s ^ 2) * ex p q s = ex (p - c) q s := by
  unfold ex; rw [← Real.exp_add]; congr 1; ring

theorem wt_exp (c : ℝ) : Integrable fun s => Real.exp (c * s ^ 2) * wt s := by
  have := wt_int (151 / 100 - c) 0
  simp only [mul_zero, pow_zero, one_mul] at this
  refine this.congr (Eventually.of_forall fun s => ?_)
  change (1 + s ^ 2 / 21) ^ 16 * ex (151 / 100 - c) (1 / 10 ^ 50) s = Real.exp (c * s ^ 2) * ((1 + s ^ 2 / 21) ^ 16 * ex (151 / 100) (1 / 10 ^ 50) s)
  rw [← ex_mul]; ring

theorem wt_dens : Dens wt where
  cont := by unfold wt; have := ex_cont (151 / 100) (1 / 10 ^ 50); fun_prop
  pos s := mul_pos (by positivity) (ex_pos _ _ _)
  even s := by unfold wt; rw [ex_even, sq_abs]
  int t := by
    refine Integrable.mono' (wt_exp (t ^ 2 / 2)) ?_ (Eventually.of_forall fun s => ?_)
    · have := ex_cont (151 / 100) (1 / 10 ^ 50); unfold wt; exact (by fun_prop : Continuous _).aestronglyMeasurable
    · have w : 0 < wt s := mul_pos (by positivity) (ex_pos _ _ _)
      rw [norm_mul, Real.norm_of_nonneg w.le, Real.norm_of_nonneg (Real.cosh_pos _).le]
      refine mul_le_mul_of_nonneg_right ((Real.cosh_le_exp_half_sq _).trans (le_of_eq ?_)) w.le
      congr 1; ring

/-- the moments of the Gaussian weight `(1 + s ^ 2 / 21) ^ 16 * exp (-p * s ^ 2)`, divided by the integral of `exp (-p * s ^ 2)` -/
noncomputable def U (p : ℝ) (l : ℕ) : ℝ := ∑ j ∈ range 17, ((Nat.choose 16 j : ℝ) / 21 ^ j) * (odd (l + j) / (2 * p) ^ (l + j))

theorem U_up {p : ℝ} (hp : 0 < p) (l : ℕ) :
    mo (fun s => (1 + s ^ 2 / 21) ^ 16 * ex p (1 / 10 ^ 50) s) l ≤ U p l * mo (ex p (1 / 10 ^ 50)) 0 := by
  rw [wt_mo, U, sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mo_up q0 hp _) (by positivity)

theorem U_low {l : ℕ} (hl : l < 120) : U (151 / 100) l * mo (ex (151 / 100) (1 / 10 ^ 50)) 0 * (1 - 1 / 10 ^ 40) ≤ mo wt l := by
  unfold wt
  rw [wt_mo, U, sum_mul, sum_mul]
  refine sum_le_sum fun j hj => ?_
  have hj := mem_range.1 hj
  rw [mul_assoc, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h := mo_low (q := 1 / 10 ^ 50) (p := 151 / 100) (δ := 1 / 10 ^ 47) q0 (by norm_num) (by positivity) 140 (by norm_num) (by norm_num) (l + j) (by omega)
  refine le_trans ?_ h
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (mo_pos q0 _ 0).le)
  have : ((l + j : ℕ) : ℝ) ≤ 140 := by exact_mod_cast (by omega : l + j ≤ 140)
  nlinarith

/-- `W`, the comparison magnet -/
noncomputable def magnet : G.Law := (exists_law wt_dens wt_exp).choose

theorem magnet_m (l : ℕ) : magnet.m l = mo wt l / mo wt 0 := (exists_law wt_dens wt_exp).choose_spec l

/-- the whole numbers for the moments -/
def g (l : ℕ) : ℕ := sumN 17 fun j => Nat.choose 16 j * 21 ^ (16 - j) * odd (l + j) * 100 ^ (l + j) * 302 ^ (16 - j)

theorem U_g (l : ℕ) : U (151 / 100) l = g l / (21 ^ 16 * 302 ^ (l + 16)) := by
  unfold U g; rw [sumN_eq, eq_div_iff (by positivity), Nat.cast_sum, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  obtain ⟨i, hi⟩ : ∃ i, 16 = i + j := ⟨16 - j, by omega⟩
  have e1 : (21 : ℝ) ^ 16 = 21 ^ (16 - j) * 21 ^ j := by rw [← pow_add]; congr 1; omega
  have e2 : (302 : ℝ) ^ (l + 16) = 302 ^ (16 - j) * 302 ^ (l + j) := by rw [← pow_add]; congr 1; omega
  have e3 : (2 * (151 / 100) : ℝ) ^ (l + j) = 302 ^ (l + j) / 100 ^ (l + j) := by rw [← div_pow]; norm_num
  rw [e1, e2, e3]; push_cast; field_simp

theorem g_pos (l : ℕ) : 0 < g l := by
  have : 0 < U (151 / 100) l := by
    unfold U; refine sum_pos (fun j hj => ?_) ⟨0, by simp⟩
    have := Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hj)); have := odd_pos (l + j); positivity
  rw [U_g] at this
  by_contra h; push Not at h; rw [Nat.le_zero.1 h] at this; simp at this

/-- a quotient of two numbers that are known up to small errors -/
theorem quotient_bounds {x y A B D : ℝ} (x0 : 0 < x) (y0 : 0 < y) (A0 : 0 < A) (B0 : 0 < B) (hD : 0 ≤ D) (a1 : A * D ≤ x) (a2 : x ≤ A)
    (b1 : B * D ≤ y) (b2 : y ≤ B) : A / B * D ≤ x / y ∧ x / y * D ≤ A / B := by
  constructor
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ B0 y0]; exact mul_le_mul a1 b2 y0.le x0.le
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ y0 B0]
    calc x * D * B = x * (B * D) := by ring
      _ ≤ A * y := mul_le_mul a2 b1 (mul_nonneg B0.le hD) A0.le

theorem quotient_eq (G G0 m : ℝ) (l : ℕ) (h0 : 0 < G0) (hm : 0 < m) :
    G / (302 ^ l * G0) = (G / (21 ^ 16 * 302 ^ (l + 16)) * m) / (G0 / (21 ^ 16 * 302 ^ (0 + 16)) * m) := by
  rw [pow_add, zero_add]; field_simp

/-- the moments of `W` lie between neighbouring numbers -/
theorem m_bounds {l : ℕ} (hl : l < 120) : (g l : ℝ) / (302 ^ l * g 0) * (1 - 1 / 10 ^ 40) ≤ magnet.m l
    ∧ magnet.m l * (1 - 1 / 10 ^ 40) ≤ (g l : ℝ) / (302 ^ l * g 0) := by
  have z := mo_pos q0 (151 / 100) 0
  have a1 := U_low hl; have a2 : mo wt l ≤ _ := U_up (p := 151 / 100) (by norm_num) l
  have b1 := U_low (l := 0) (by norm_num); have b2 : mo wt 0 ≤ _ := U_up (p := 151 / 100) (by norm_num) 0
  have w0 := wt_dens.mo_pos 0; have wl := wt_dens.mo_pos l
  have g0' : (0 : ℝ) < g 0 := by exact_mod_cast g_pos 0
  have gl' : (0 : ℝ) < g l := by exact_mod_cast g_pos l
  rw [U_g] at a1 a2 b1 b2
  rw [magnet_m]
  generalize (g l : ℝ) = G at *
  generalize (g 0 : ℝ) = G0 at *
  rw [quotient_eq G G0 _ l g0' z]
  exact quotient_bounds wl w0 (by positivity) (by positivity) (by norm_num) a1 a2 b1 b2

/-- the start of the calculation at the inverse temperature `b / 10 ^ 20` -/
def start (b : ℕ) : Huge.St :=
  ⟨(List.range 120).map fun l => Huge.ONE * (b ^ l * g l) * (10 ^ 40 - 1) / (200000000000000000000 ^ l * l ! * 302 ^ l * g 0 * 10 ^ 40),
   (List.range 120).map fun l => Huge.ONE * (b ^ l * g l) * 10 ^ 40 / (200000000000000000000 ^ l * l ! * 302 ^ l * g 0 * (10 ^ 40 - 1)) + 1,
   Huge.ONE / 10 ^ 15 + 1, 1⟩

theorem U0_le : U (1 / 4) 0 ≤ 2100 := by
  unfold U; simp only [sum_range_succ, sum_range_zero, odd]; norm_num [Nat.choose]

theorem U0_ge : 1 ≤ U (151 / 100) 0 := by
  unfold U
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun j => ((Nat.choose 16 j : ℝ) / 21 ^ j) * (odd (0 + j) / (2 * (151 / 100)) ^ (0 + j)))
    (fun j _ => by positivity) (mem_range.2 (by norm_num : 0 < 17)))
  simp [odd]

/-- a wider weight has an integral that is at most 5 / 2 times as large -/
theorem stretch : mo (ex (1 / 4) (1 / 10 ^ 50)) 0 ≤ 5 / 2 * mo (ex (151 / 100) (1 / 10 ^ 50)) 0 := by
  have a1 := int_pow q0 (1 / 4) 0; have a2 := int_pow q0 (151 / 100) 0
  simp only [mul_zero, pow_zero, one_mul] at a1 a2
  have h := Measure.integral_comp_mul_left (ex (1 / 4) (1 / 10 ^ 50)) (5 / 2)
  have e : ∀ A : ℝ → ℝ, mo A 0 = ∫ v, A v := fun A => by unfold mo; simp
  rw [e, e]
  have h' : ∫ v, ex (1 / 4) (1 / 10 ^ 50) v = 5 / 2 * ∫ v, ex (1 / 4) (1 / 10 ^ 50) (5 / 2 * v) := by
    rw [h, smul_eq_mul, abs_of_pos (by norm_num)]; ring
  rw [h']
  refine mul_le_mul_of_nonneg_left (integral_mono (a1.comp_mul_left' (by norm_num)) a2 fun v => ?_) (by norm_num)
  unfold ex; refine Real.exp_le_exp.2 ?_
  have : 0 ≤ v ^ 2 := by positivity
  have : 0 ≤ v ^ 4 := by positivity
  nlinarith

/-- the moments of `W` do not grow too fast -/
theorem m_sum (t : Finset ℕ) : ∑ l ∈ t, (63 / 50 : ℝ) ^ l / l ! * magnet.m l ≤ 10500 := by
  have w0 := wt_dens.mo_pos 0
  have z := mo_pos q0 (151 / 100) 0
  have e : ∑ l ∈ t, (63 / 50 : ℝ) ^ l / l ! * mo wt l = ∫ x, ∑ l ∈ t, (63 / 50 : ℝ) ^ l / l ! * (x ^ (2 * l) * wt x) := by
    rw [integral_finsetSum _ fun l _ => (wt_dens.int_mo l).const_mul _]
    exact sum_congr rfl fun l _ => (integral_const_mul _ _).symm
  have h1 : ∑ l ∈ t, (63 / 50 : ℝ) ^ l / l ! * mo wt l ≤ ∫ x, Real.exp (63 / 50 * x ^ 2) * wt x := by
    rw [e]; refine integral_mono (integrable_finsetSum _ fun l _ => (wt_dens.int_mo l).const_mul _) (wt_exp _) fun x => ?_
    have s := (sum_le_hasSum t (fun l _ => by positivity) (hasSum_exp (63 / 50 * x ^ 2)))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right s (wt_dens.pos x).le)
    rw [sum_mul]; refine sum_congr rfl fun l _ => ?_
    rw [mul_pow, pow_mul]; ring
  have h2 : ∫ x, Real.exp (63 / 50 * x ^ 2) * wt x = mo (fun s => (1 + s ^ 2 / 21) ^ 16 * ex (1 / 4) (1 / 10 ^ 50) s) 0 := by
    unfold mo; refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    change Real.exp (63 / 50 * s ^ 2) * ((1 + s ^ 2 / 21) ^ 16 * ex (151 / 100) (1 / 10 ^ 50) s) = s ^ (2 * 0) * ((1 + s ^ 2 / 21) ^ 16 * ex (1 / 4) (1 / 10 ^ 50) s)
    rw [show (1 / 4 : ℝ) = 151 / 100 - 63 / 50 by norm_num, ← ex_mul]; ring
  have h3 := U_up (p := 1 / 4) (by norm_num) 0
  have h4 := U_low (l := 0) (by norm_num)
  have u1 := U0_le; have u2 := U0_ge; have s := stretch
  have z4 := mo_pos q0 (1 / 4) 0
  simp only [magnet_m, ← mul_div_assoc]
  rw [← sum_div, div_le_iff₀ w0]
  refine h1.trans (h2.trans_le (h3.trans ?_))
  calc _ ≤ 2100 * mo (ex (1 / 4) (1 / 10 ^ 50)) 0 := mul_le_mul_of_nonneg_right u1 z4.le
    _ ≤ 2100 * (5 / 2 * mo (ex (151 / 100) (1 / 10 ^ 50)) 0) := mul_le_mul_of_nonneg_left s (by norm_num)
    _ ≤ 10500 * (1 * mo (ex (151 / 100) (1 / 10 ^ 50)) 0 * (1 - 1 / 10 ^ 40)) := by nlinarith
    _ ≤ 10500 * (U (151 / 100) 0 * mo (ex (151 / 100) (1 / 10 ^ 50)) 0 * (1 - 1 / 10 ^ 40)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u2 z.le) (by norm_num)) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by norm_num)

theorem hz_eq (b l : ℕ) (κ : ℝ) : G.hh κ magnet ((b : ℝ) / 100000000000000000000) 0 l
    = (b : ℝ) ^ l / (200000000000000000000 ^ l * l !) * magnet.m l := by
  change (|(b : ℝ) / 100000000000000000000| / 2) ^ l * magnet.m l / l ! = _
  rw [abs_of_nonneg (by positivity), div_div, div_pow, show (100000000000000000000 * 2 : ℝ) = 200000000000000000000 by norm_num]
  field_simp

theorem start_ok (κ : ℝ) {b : ℕ} (hb : b ≤ 100000000000000000000) :
    Huge.Ok σ 120 (G.hh κ magnet ((b : ℝ) / 100000000000000000000) 0) (start b) := by
  have O := Huge.O
  set f := G.hh κ magnet ((b : ℝ) / 100000000000000000000) 0 with hf
  have fe : ∀ l, f l = (b : ℝ) ^ l / (200000000000000000000 ^ l * l !) * magnet.m l := fun l => hz_eq b l κ
  have fpos : ∀ l, 0 ≤ f l := fun l => by rw [fe]; have := G.Law.nonneg magnet l; positivity
  have E1 : ((10 ^ 40 - 1 : ℕ) : ℝ) = 10 ^ 40 - 1 := by norm_num
  have g0 : (0 : ℝ) < g 0 := by exact_mod_cast g_pos 0
  refine ⟨by simp [start], fun i => ?_, fun i hi => ?_, ?_⟩
  · change ((Huge.cf ((List.range 120).map fun l => Huge.ONE * (b ^ l * g l) * (10 ^ 40 - 1) / (200000000000000000000 ^ l * l ! * 302 ^ l * g 0 * 10 ^ 40)) i : ℕ) : ℝ) ≤ _
    rw [Huge.cf_range]; split_ifs with hi
    · refine Nat.cast_div_le.trans ?_
      have h := (m_bounds hi).1
      rw [fe]; push_cast [E1]
      have c : (0 : ℝ) ≤ (b : ℝ) ^ i / (200000000000000000000 ^ i * i !) * Huge.ONE := by positivity
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h c).trans (le_of_eq (by ring)))
      generalize (g 0 : ℝ) = G0 at *; generalize (Huge.ONE : ℝ) = O1 at *; generalize (g i : ℝ) = G1 at *
      field_simp; norm_num; ring
    · have := fpos i; simp only [Nat.cast_zero]; positivity
  · change _ ≤ ((Huge.cf ((List.range 120).map fun l => Huge.ONE * (b ^ l * g l) * 10 ^ 40 / (200000000000000000000 ^ l * l ! * 302 ^ l * g 0 * (10 ^ 40 - 1)) + 1) i : ℕ) : ℝ)
    rw [Huge.cf_range, if_pos hi]
    refine le_trans ?_ (Huge.div_up _ _ (Nat.mul_pos (Nat.mul_pos (by positivity) (g_pos 0)) (by norm_num)))
    have h := (m_bounds hi).2
    rw [fe]; push_cast [E1]
    have c : (0 : ℝ) ≤ (b : ℝ) ^ i / (200000000000000000000 ^ i * i !) * Huge.ONE * (10 ^ 40 / (10 ^ 40 - 1)) := by positivity
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h c).trans (le_of_eq ?_))
    · field_simp
    · generalize (g 0 : ℝ) = G0 at *; generalize (Huge.ONE : ℝ) = O1 at *; generalize (g i : ℝ) = G1 at *
      field_simp; norm_num; ring
  · change nr (pw σ) (Huge.tl 120 f) * Huge.ONE ≤ ((Huge.ONE / 10 ^ 15 + 1 : ℕ) : ℝ)
    refine le_trans ?_ (Huge.div_up _ _ (by positivity))
    have n0 : ∀ l, 0 ≤ pw σ l * |Huge.tl 120 f l| := fun l => mul_nonneg (pw_pos hσ l).le (abs_nonneg _)
    have bl : (b : ℝ) ≤ 100000000000000000000 := by exact_mod_cast hb
    have term : ∀ l, pw σ l * |Huge.tl 120 f l| ≤ (43 / 63) ^ 120 * ((63 / 50 : ℝ) ^ l / l ! * magnet.m l) := by
      intro l
      have ml := G.Law.nonneg magnet l
      unfold Huge.tl; split_ifs with hl
      · simp only [abs_zero, mul_zero]; positivity
      · rw [abs_of_nonneg (fpos l), fe]
        have x : (σ * (b / 200000000000000000000)) ^ l ≤ (43 / 50 : ℝ) ^ l := by
          refine pow_le_pow_left₀ (by positivity) ?_ l
          norm_num [σ]; linarith
        have y : (43 / 50 : ℝ) ^ l ≤ (43 / 63) ^ 120 * (63 / 50) ^ l := by
          have e : (43 / 50 : ℝ) ^ l = (43 / 63) ^ l * (63 / 50) ^ l := by rw [← mul_pow]; norm_num
          rw [e]; exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
        calc pw σ l * ((b : ℝ) ^ l / (200000000000000000000 ^ l * l !) * magnet.m l)
            = (σ * (b / 200000000000000000000)) ^ l * (magnet.m l / l !) := by unfold pw; rw [mul_pow, div_pow (b : ℝ)]; field_simp
          _ ≤ ((43 / 63) ^ 120 * (63 / 50) ^ l) * (magnet.m l / l !) := mul_le_mul_of_nonneg_right (x.trans y) (by positivity)
          _ = _ := by ring
    have h : nr (pw σ) (Huge.tl 120 f) ≤ (43 / 63) ^ 120 * 10500 := by
      refine Real.tsum_le_of_sum_le n0 fun t => (sum_le_sum fun l _ => term l).trans ?_
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (m_sum t) (by positivity)
    rw [div_eq_mul_inv, mul_comm (Huge.ONE : ℝ)]
    refine mul_le_mul_of_nonneg_right (h.trans ?_) O.le
    norm_num

end Dyson.W

end

/-! ## 69. The comparison magnet: the calculation of Lean's kernel -/

section

/-!

Six doublings with 120 moments in units of `2 ^ (-512)`, then 56 doublings with 60 moments in units of `2 ^ (-256)`. -/

set_option maxRecDepth 20000
namespace Dyson.W

def warm_1 : Huge.St := lit3% (Huge.Fast.iter 3 (start 99918686500535697408))
theorem warm_eq1 : Huge.it 3 (start 99918686500535697408) = warm_1 := by decide +kernel
def warm_2 : Huge.St := lit3% (Huge.Fast.iter 3 warm_1)
theorem warm_eq2 : Huge.it 3 warm_1 = warm_2 := by decide +kernel
def warm_3 : Big.St := lit2% (Huge.middle warm_2)
theorem warm_eq3 : Huge.middle warm_2 = warm_3 := by decide +kernel
def warm_4 : Big.St := lit2% (Big.Fast.iter 4 warm_3)
theorem warm_eq4 : Big.it 4 warm_3 = warm_4 := by decide +kernel
def warm_5 : Big.St := lit2% (Big.Fast.iter 4 warm_4)
theorem warm_eq5 : Big.it 4 warm_4 = warm_5 := by decide +kernel
def warm_6 : Big.St := lit2% (Big.Fast.iter 4 warm_5)
theorem warm_eq6 : Big.it 4 warm_5 = warm_6 := by decide +kernel
def warm_7 : Big.St := lit2% (Big.Fast.iter 4 warm_6)
theorem warm_eq7 : Big.it 4 warm_6 = warm_7 := by decide +kernel
def warm_8 : Big.St := lit2% (Big.Fast.iter 4 warm_7)
theorem warm_eq8 : Big.it 4 warm_7 = warm_8 := by decide +kernel
def warm_9 : Big.St := lit2% (Big.Fast.iter 4 warm_8)
theorem warm_eq9 : Big.it 4 warm_8 = warm_9 := by decide +kernel
def warm_10 : Big.St := lit2% (Big.Fast.iter 4 warm_9)
theorem warm_eq10 : Big.it 4 warm_9 = warm_10 := by decide +kernel
def warm_11 : Big.St := lit2% (Big.Fast.iter 4 warm_10)
theorem warm_eq11 : Big.it 4 warm_10 = warm_11 := by decide +kernel
def warm_12 : Big.St := lit2% (Big.Fast.iter 4 warm_11)
theorem warm_eq12 : Big.it 4 warm_11 = warm_12 := by decide +kernel
def warm_13 : Big.St := lit2% (Big.Fast.iter 4 warm_12)
theorem warm_eq13 : Big.it 4 warm_12 = warm_13 := by decide +kernel
def warm_14 : Big.St := lit2% (Big.Fast.iter 4 warm_13)
theorem warm_eq14 : Big.it 4 warm_13 = warm_14 := by decide +kernel
def warm_15 : Big.St := lit2% (Big.Fast.iter 4 warm_14)
theorem warm_eq15 : Big.it 4 warm_14 = warm_15 := by decide +kernel
def warm_16 : Big.St := lit2% (Big.Fast.iter 4 warm_15)
theorem warm_eq16 : Big.it 4 warm_15 = warm_16 := by decide +kernel
def warm_17 : Big.St := lit2% (Big.Fast.iter 4 warm_16)
theorem warm_eq17 : Big.it 4 warm_16 = warm_17 := by decide +kernel
theorem warm_first : Huge.it 6 (start 99918686500535697408) = warm_2 := by rw [show (6 : ℕ) = 3 + 3 from rfl, Huge.it_add, warm_eq1, warm_eq2]
theorem warm_then : Big.it 56 warm_3 = warm_17 := by
  rw [show (56 : ℕ) = 4 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + 4)))))))))))) from rfl]
  simp only [Big.it_add, warm_eq4, warm_eq5, warm_eq6, warm_eq7, warm_eq8, warm_eq9, warm_eq10, warm_eq11, warm_eq12, warm_eq13, warm_eq14, warm_eq15, warm_eq16, warm_eq17]

def cold_1 : Huge.St := lit3% (Huge.Fast.iter 3 (start 99918686500535762944))
theorem cold_eq1 : Huge.it 3 (start 99918686500535762944) = cold_1 := by decide +kernel
def cold_2 : Huge.St := lit3% (Huge.Fast.iter 3 cold_1)
theorem cold_eq2 : Huge.it 3 cold_1 = cold_2 := by decide +kernel
def cold_3 : Big.St := lit2% (Huge.middle cold_2)
theorem cold_eq3 : Huge.middle cold_2 = cold_3 := by decide +kernel
def cold_4 : Big.St := lit2% (Big.Fast.iter 4 cold_3)
theorem cold_eq4 : Big.it 4 cold_3 = cold_4 := by decide +kernel
def cold_5 : Big.St := lit2% (Big.Fast.iter 4 cold_4)
theorem cold_eq5 : Big.it 4 cold_4 = cold_5 := by decide +kernel
def cold_6 : Big.St := lit2% (Big.Fast.iter 4 cold_5)
theorem cold_eq6 : Big.it 4 cold_5 = cold_6 := by decide +kernel
def cold_7 : Big.St := lit2% (Big.Fast.iter 4 cold_6)
theorem cold_eq7 : Big.it 4 cold_6 = cold_7 := by decide +kernel
def cold_8 : Big.St := lit2% (Big.Fast.iter 4 cold_7)
theorem cold_eq8 : Big.it 4 cold_7 = cold_8 := by decide +kernel
def cold_9 : Big.St := lit2% (Big.Fast.iter 4 cold_8)
theorem cold_eq9 : Big.it 4 cold_8 = cold_9 := by decide +kernel
def cold_10 : Big.St := lit2% (Big.Fast.iter 4 cold_9)
theorem cold_eq10 : Big.it 4 cold_9 = cold_10 := by decide +kernel
def cold_11 : Big.St := lit2% (Big.Fast.iter 4 cold_10)
theorem cold_eq11 : Big.it 4 cold_10 = cold_11 := by decide +kernel
def cold_12 : Big.St := lit2% (Big.Fast.iter 4 cold_11)
theorem cold_eq12 : Big.it 4 cold_11 = cold_12 := by decide +kernel
def cold_13 : Big.St := lit2% (Big.Fast.iter 4 cold_12)
theorem cold_eq13 : Big.it 4 cold_12 = cold_13 := by decide +kernel
def cold_14 : Big.St := lit2% (Big.Fast.iter 4 cold_13)
theorem cold_eq14 : Big.it 4 cold_13 = cold_14 := by decide +kernel
def cold_15 : Big.St := lit2% (Big.Fast.iter 4 cold_14)
theorem cold_eq15 : Big.it 4 cold_14 = cold_15 := by decide +kernel
def cold_16 : Big.St := lit2% (Big.Fast.iter 4 cold_15)
theorem cold_eq16 : Big.it 4 cold_15 = cold_16 := by decide +kernel
def cold_17 : Big.St := lit2% (Big.Fast.iter 4 cold_16)
theorem cold_eq17 : Big.it 4 cold_16 = cold_17 := by decide +kernel
theorem cold_first : Huge.it 6 (start 99918686500535762944) = cold_2 := by rw [show (6 : ℕ) = 3 + 3 from rfl, Huge.it_add, cold_eq1, cold_eq2]
theorem cold_then : Big.it 56 cold_3 = cold_17 := by
  rw [show (56 : ℕ) = 4 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + (4 + 4)))))))))))) from rfl]
  simp only [Big.it_add, cold_eq4, cold_eq5, cold_eq6, cold_eq7, cold_eq8, cold_eq9, cold_eq10, cold_eq11, cold_eq12, cold_eq13, cold_eq14, cold_eq15, cold_eq16, cold_eq17]

theorem good : warm_2.ok ≠ 0 ∧ cold_2.ok ≠ 0 ∧ warm_17.ok ≠ 0 ∧ cold_17.ok ≠ 0 ∧ Num.Good (Big.small warm_17) (Big.small cold_17) := by
  decide +kernel

end Dyson.W

end

/-! ## 70. The comparison magnet reaches the region -/

section

set_option maxRecDepth 20000
open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson.W
section
open Num
variable {κ : ℝ} [kf : Fact (0 < κ ∧ κ ^ 3 = 1 / 32)]

/-- Between a magnet that is a little too warm and one that is a little too cold there is a critical one:
it stays in the region forever. -/
theorem critical (F : Frame κ) (a : G.Law) {β₁ β₂ : ℝ}
    (h1 : 0 < β₁) (h12 : β₁ ≤ β₂) (n₀ : ℕ) (hin : ∀ β ∈ Set.Icc β₁ β₂, F.In (G.hh κ a β n₀)) {ζ μ : ℝ} (hζ : 0 < ζ)
    (hζr : ζ ≤ F.rx) (hμ : 1 < μ) (hgrow : F.axy * F.ry + F.resx ≤ (F.lam - F.axx - μ) * ζ)
    (hlo : F.L (G.hh κ a β₁ n₀ - F.bb) ≤ -ζ) (hhi : ζ ≤ F.L (G.hh κ a β₂ n₀ - F.bb)) :
    ∃ β ∈ Set.Icc β₁ β₂, ∀ n, F.In (G.hh κ a β (n₀ + n)) := by
  let x : ℕ → Set.Icc β₁ β₂ → ℝ := fun n β => F.L (G.hh κ a β.1 (n₀ + n) - F.bb)
  have hc : ∀ n, Continuous (x n) := by
    intro n
    refine continuous_finsetSum _ fun m _ => continuous_const.mul ?_
    exact ((G.hh_continuous (κ := κ) a (n₀ + n) m).comp continuous_subtype_val).sub continuous_const
  have pos : ∀ β : Set.Icc β₁ β₂, 0 ≤ β.1 := fun β => h1.le.trans β.2.1
  have next : ∀ n (β : Set.Icc β₁ β₂), G.hh κ a β.1 (n₀ + (n + 1)) = step κ (G.hh κ a β.1 (n₀ + n)) :=
    fun n β => G.hh_succ (κ := κ) a β.1 (n₀ + n)
  have stay : ∀ n (β : Set.Icc β₁ β₂), (∀ k ≤ n, |x k β| ≤ F.rx) → F.In (G.hh κ a β.1 (n₀ + n)) := by
    intro n
    induction n with
    | zero => intro β _; exact hin β.1 β.2
    | succ n ih =>
      intro β hk
      have i1 := ih β fun k hk' => hk k (by omega)
      have i2 := hk (n + 1) le_rfl
      rw [next]; refine Frame.step_in i1 ?_
      have : x (n + 1) β = F.L (step κ (G.hh κ a β.1 (n₀ + n)) - F.bb) := by simp only [x]; rw [next]
      rwa [this] at i2
  -- growth of the unstable coordinate
  have axx0 := Frame.axx0 (F := F)
  have c0 : 0 < F.lam - F.axx - μ ∨ F.axy * F.ry + F.resx ≤ 0 := by
    by_contra! hcon
    nlinarith
  have est : ∀ n (β : Set.Icc β₁ β₂), (∀ k ≤ n, |x k β| ≤ F.rx) →
      |x (n + 1) β - F.lam * x n β| ≤ F.axx * |x n β| + F.axy * F.ry + F.resx := by
    intro n β hk
    have := (Frame.step_from (stay n β hk)).1
    simp only [x]; rw [next]; exact this
  have resx0 : 0 ≤ F.resx := le_trans (div_nonneg ((abs_nonneg _).trans F.res_l) F.q0.le) F.hresx
  have s0 : 0 ≤ F.axy * F.ry + F.resx := add_nonneg (mul_nonneg Frame.axy0 F.hry) resx0
  have c1 : 0 ≤ F.lam - F.axx - μ := by
    by_contra! hcon; nlinarith
  have up : ∀ n (β : Set.Icc β₁ β₂), (∀ k ≤ n, |x k β| ≤ F.rx) → ζ ≤ x n β → μ * x n β ≤ x (n + 1) β := by
    intro n β hk hx
    have e1 := (abs_le.1 (est n β hk)).1
    rw [abs_of_pos (hζ.trans_le hx)] at e1
    have e2 : (F.lam - F.axx - μ) * ζ ≤ (F.lam - F.axx - μ) * x n β := mul_le_mul_of_nonneg_left hx c1
    linarith
  have dn : ∀ n (β : Set.Icc β₁ β₂), (∀ k ≤ n, |x k β| ≤ F.rx) → ζ ≤ -x n β → μ * (-x n β) ≤ -x (n + 1) β := by
    intro n β hk hx
    have e1 := (abs_le.1 (est n β hk)).2
    rw [abs_of_neg (by linarith)] at e1
    have e2 : (F.lam - F.axx - μ) * ζ ≤ (F.lam - F.axx - μ) * (-x n β) := mul_le_mul_of_nonneg_left hx c1
    linarith
  have : PreconnectedSpace (Set.Icc β₁ β₂) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨β, hβ⟩ := survivor x hc F.rx F.hrx
    (fun n β hk hx => by
      have := up n β hk (by rw [hx]; exact hζr)
      rw [hx] at this; nlinarith)
    (fun n β hk hx => by
      have := dn n β hk (by rw [hx, neg_neg]; exact hζr)
      rw [hx, neg_neg] at this; nlinarith)
    (by
      refine ⟨⟨β₂, h12, le_rfl⟩, ?_⟩
      exact driven (x := fun n => x n ⟨β₂, h12, le_rfl⟩) hζ hμ hhi fun n hk hx => up n _ hk hx)
    (by
      refine ⟨⟨β₁, le_rfl, h12⟩, ?_⟩
      obtain ⟨n, hn1, hn2⟩ := driven (x := fun n => -x n ⟨β₁, le_rfl, h12⟩) (r := F.rx) hζ hμ
        (by change ζ ≤ -F.L (G.hh κ a β₁ n₀ - F.bb); linarith)
        fun n hk hx => dn n _ (fun k hk' => by simpa using hk k hk') hx
      exact ⟨n, fun k hk => by simpa using hn1 k hk, by linarith⟩)
  exact ⟨β.1, β.2, fun n => stay n β fun k _ => hβ k⟩

/-- The certificate of number 8 for any number `N` of doublings: only the bounds at the level `N` are used. -/
theorem certificate_of (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) (a : G.Law) {β₁ β₂ : ℝ} (p1 : 0 < β₁) (p12 : β₁ ≤ β₂) (N : ℕ) {s1 s2 : St}
    (O1 : Ok σ 37 (G.hh κ a β₁ N) s1) (O2 : Ok σ 37 (G.hh κ a β₂ N) s2) (good : Good s1 s2) :
    ∃ β : ℝ, β₁ ≤ β ∧ β ≤ β₂ ∧ ∀ n, (frame h0 h).In (G.hh κ a β (N + n)) := by
  have O := O
  obtain ⟨-, -, g1, g2, g3, g4, g5⟩ := good
  have p2 : 0 < β₂ := p1.trans_le p12
  obtain ⟨-, lo1, hi1, -⟩ := O1
  obtain ⟨-, lo2, hi2, T2⟩ := O2
  have eB : (∑ m ∈ range 16, ee m * bb m) * ONE ^ 2 = dot ellN bbN := by
    rw [dot_eq ellN bbN 16 lenEll, sum_mul]; push_cast
    refine sum_congr rfl fun m _ => ?_; unfold ee bb; field_simp
  have L_eq : ∀ f : ℕ → ℝ, (frame h0 h).L (f - bb) = ∑ m ∈ range 16, ee m * f m - ∑ m ∈ range 16, ee m * bb m := by
    intro f
    change ∑ m ∈ range 16, ee m * (f m - bb m) = _
    rw [← sum_sub_distrib]; refine sum_congr rfl fun m _ => ?_; ring
  have g1' : (dot ellN s2.hi : ℝ) * 10000000 ≤ dot ellN bbN * 10000000 + 18 * ONE ^ 2 := by exact_mod_cast g1
  have g2' : (dot ellN bbN : ℝ) * 10000000 ≤ dot ellN s1.lo * 10000000 + 18 * ONE ^ 2 := by exact_mod_cast g2
  have g3' : (dot ellN bbN : ℝ) * 10000000 + 8 * ONE ^ 2 ≤ dot ellN s2.lo * 10000000 := by exact_mod_cast g3
  have g4' : (dot ellN s1.hi : ℝ) * 10000000 + 8 * ONE ^ 2 ≤ dot ellN bbN * 10000000 := by exact_mod_cast g4
  have P := P2
  have g5' : (sumN 37 (fun m => wtN m * cf tW m * max (cf s2.hi m - cf bbN m) (cf bbN m - cf s1.lo m)) : ℝ)
      * 1000000 + 396 * s2.T * ONE * 1000000 ≤ 352 * (100 * ONE ^ 2) := by exact_mod_cast g5
  clear g1 g2 g3 g4 g5
  have inside : ∀ β ∈ Set.Icc β₁ β₂, (frame h0 h).In (G.hh κ a β N) := by
    intro β hβ
    have pβ : 0 < β := p1.trans_le hβ.1
    set f := G.hh κ a β N with hf
    have f1 : ∀ l, G.hh κ a β₁ N l ≤ f l := G.hh_mono (κ := κ) a p1.le hβ.1 N
    have f2 : ∀ l, f l ≤ G.hh κ a β₂ N l := G.hh_mono (κ := κ) a pβ.le hβ.2 N
    have fpos : ∀ l, 0 ≤ f l := G.hh_nonneg (κ := κ) a β N
    have gf : Gd (pw σ) f := G.hh_good (κ := κ) a (by norm_num) β N
    have up : ∀ i < 37, f i * ONE ≤ cf s2.hi i := fun i hi =>
      (mul_le_mul_of_nonneg_right (f2 i) O.le).trans (hi2 i hi)
    have dn : ∀ i, (cf s1.lo i : ℝ) ≤ f i * ONE := fun i =>
      (lo1 i).trans (mul_le_mul_of_nonneg_right (f1 i) O.le)
    have x1 := ell_bounds (f := f) (F := s2.hi) fun i hi => up i (by omega)
    have x2 := ell_bounds' (f := f) (F := s1.lo) dn
    have xL : |(frame h0 h).L (f - bb)| ≤ 0.0000018 := by
      rw [L_eq]
      refine abs_le.2 ⟨le_of_mul_le_mul_right ?_ P, le_of_mul_le_mul_right ?_ P⟩
      · have : (∑ m ∈ range 16, ee m * f m - ∑ m ∈ range 16, ee m * bb m) * (ONE ^ 2 * 10000000)
            = (∑ m ∈ range 16, ee m * f m) * ONE ^ 2 * 10000000 - (∑ m ∈ range 16, ee m * bb m) * ONE ^ 2 * 10000000 := by
          ring
        rw [this, eB]; linarith
      · have : (∑ m ∈ range 16, ee m * f m - ∑ m ∈ range 16, ee m * bb m) * (ONE ^ 2 * 10000000)
            = (∑ m ∈ range 16, ee m * f m) * ONE ^ 2 * 10000000 - (∑ m ∈ range 16, ee m * bb m) * ONE ^ 2 * 10000000 := by
          ring
        rw [this, eB]; linarith
    -- the size of everything else
    have gd : Gd (pw σ) (f - bb) := gf.sub (pw_pos hσ) (sq_good bbN)
    have gt := Gd_mono (pw_pos hσ) (tl_abs 37 f) gf
    have split : f - bb = hd 37 (f - bb) + tl 37 f := by
      funext l; change f l - bb l = hd 37 (f - bb) l + tl 37 f l
      unfold hd tl; split_ifs with hl
      · rw [add_zero]; rfl
      · rw [bb_zero (by omega)]; ring
    have gh := Gd_mono (pw_pos hσ) (hd_abs 37 (f - bb)) gd
    have T3 : nr (pw σ) (tl 37 f) * ONE ≤ s2.T := by
      refine le_trans (mul_le_mul_of_nonneg_right (nr_mono (pw_pos hσ) (fun l => ?_)
        (Gd_mono (pw_pos hσ) (tl_abs 37 _) (G.hh_good (κ := κ) a (by norm_num) β₂ N))) O.le) T2
      unfold tl; split_ifs
      · simp
      · rw [abs_of_nonneg (fpos l), abs_of_nonneg ((fpos l).trans (f2 l))]; exact f2 l
    have sz : nr uu (f - bb) ≤ 0.000352 := by
      have a1 := nr_add_le uu_pos ((frame h0 h).good_u gh) ((frame h0 h).good_u gt)
      have a2 := (frame h0 h).nr_u_le gt
      change nr uu (tl 37 f) ≤ 396 / 100 * nr (pw σ) (tl 37 f) at a2
      change nr uu (hd 37 (f - bb) + tl 37 f) ≤ nr uu (hd 37 (f - bb)) + nr uu (tl 37 f) at a1
      rw [← split] at a1
      set r : ℕ → ℕ := fun m => wtN m * cf tW m * max (cf s2.hi m - cf bbN m) (cf bbN m - cf s1.lo m)
        with hr
      have a3 : nr uu (hd 37 (f - bb)) ≤ (sumN 37 r : ℝ) / (100 * ONE * ONE) := by
        refine (size_fin (n := 37) (r := r) (c := 100 * ONE * ONE) uu_pos
          (fun m hm => by unfold hd; rw [if_neg (by omega)]) P3 (fun m hm => ?_)
          (by rw [div_mul_cancel₀ _ P3.ne'])).2
        have e1 : hd 37 (f - bb) m = f m - bb m := by unfold hd; rw [if_pos hm]; rfl
        rw [e1]
        have sub : ∀ a b : ℕ, (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := fun a b => by
          have : a ≤ (a - b) + b := by omega
          have : (a : ℝ) ≤ ((a - b : ℕ) : ℝ) + b := by exact_mod_cast this
          linarith
        have b1' : bb m * ONE = cf bbN m := by unfold bb; rw [div_mul_cancel₀ _ O.ne']
        have e2 : |f m - bb m| * ONE
            ≤ ((max (cf s2.hi m - cf bbN m) (cf bbN m - cf s1.lo m) : ℕ) : ℝ) := by
          rw [show |f m - bb m| * ONE = |f m - bb m| * |(ONE : ℝ)| by rw [abs_of_pos O], ← abs_mul, Nat.cast_max]
          refine abs_le'.2 ⟨le_max_of_le_left (le_trans ?_ (sub _ _)), le_max_of_le_right (le_trans ?_ (sub _ _))⟩
          · have := up m hm; linarith
          · have := dn m; linarith
        calc _ = uu m * (100 * ONE) * (|f m - bb m| * ONE) := by ring
          _ ≤ _ := by
            rw [hr]; push_cast at e2 ⊢
            exact mul_le_mul (uu_up (by omega)) e2 (mul_nonneg (abs_nonneg _) O.le)
              (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have a4 : nr (pw σ) (tl 37 f) ≤ (s2.T : ℝ) / ONE := by rw [le_div_iff₀ O]; exact T3
      have a5 : (sumN 37 r : ℝ) / (100 * ONE * ONE) + 396 / 100 * ((s2.T : ℝ) / ONE) ≤ 0.000352 := by
        rw [div_add' _ _ _ P3.ne', div_le_iff₀ P3]
        have : 396 / 100 * ((s2.T : ℝ) / ONE) * (100 * ONE * ONE) = 396 * s2.T * ONE := by
          field_simp
        rw [this]; linarith
      linarith
    refine ⟨gf, G.hh_zero (κ := κ) a β N, xL.trans ?_, ?_⟩
    · change (0.0000018 : ℝ) ≤ 0.000004; norm_num
    · change nr uu (f - bb - (frame h0 h).L (f - bb) • vv) ≤ 0.0004
      have a1 := nr_sub_le uu_pos ((frame h0 h).good_u gd) (((frame h0 h).good_u (sq_good vN)).smul ((frame h0 h).L (f - bb)))
      rw [nr_smul] at a1
      change nr uu (f - bb - (frame h0 h).L (f - bb) • vv) ≤ nr uu (f - bb) + |(frame h0 h).L (f - bb)| * nr uu vv at a1
      have a2 : nr uu vv ≤ 26.266 := (frame h0 h).hVu
      have a3 : |(frame h0 h).L (f - bb)| * nr uu vv ≤ 0.0000018 * 26.266 :=
        mul_le_mul xL a2 (nr_nonneg uu_pos) (by norm_num)
      norm_num at a3 sz ⊢; linarith
  have hlo : (frame h0 h).L (G.hh κ a β₁ N - bb) ≤ -0.0000008 := by
    rw [L_eq]
    have x1 := ell_bounds (f := G.hh κ a β₁ N) (F := s1.hi) fun i hi => hi1 i (by omega)
    refine le_of_mul_le_mul_right ?_ P
    have : (∑ m ∈ range 16, ee m * G.hh κ a β₁ N m - ∑ m ∈ range 16, ee m * bb m) * (ONE ^ 2 * 10000000)
        = (∑ m ∈ range 16, ee m * G.hh κ a β₁ N m) * ONE ^ 2 * 10000000
          - (∑ m ∈ range 16, ee m * bb m) * ONE ^ 2 * 10000000 := by ring
    rw [this, eB]; linarith
  have hhi : 0.0000008 ≤ (frame h0 h).L (G.hh κ a β₂ N - bb) := by
    rw [L_eq]
    have x1 := ell_bounds' (f := G.hh κ a β₂ N) (F := s2.lo) lo2
    refine le_of_mul_le_mul_right ?_ P
    have : (∑ m ∈ range 16, ee m * G.hh κ a β₂ N m - ∑ m ∈ range 16, ee m * bb m) * (ONE ^ 2 * 10000000)
        = (∑ m ∈ range 16, ee m * G.hh κ a β₂ N m) * ONE ^ 2 * 10000000
          - (∑ m ∈ range 16, ee m * bb m) * ONE ^ 2 * 10000000 := by ring
    rw [this, eB]; linarith
  obtain ⟨β, hβ, hin⟩ := critical (frame h0 h) a p1 p12 N inside (ζ := 0.0000008) (μ := 1.005)
    (by norm_num) (by change (0.0000008 : ℝ) ≤ 0.000004; norm_num) (by norm_num)
    (by
      change (0.000805 : ℝ) * 0.0004 + 0.000000000000754 ≤ (lam - 0.0111 - 1.005) * 0.0000008
      unfold lam; norm_num [lamN]) hlo hhi
  exact ⟨β, hβ.1, hβ.2, hin⟩

end

variable {κ : ℝ} [kf : Fact (0 < κ ∧ κ ^ 3 = 1 / 32)]
open Num (σ hσ hs)

theorem follow {b : ℕ} (hb : b ≤ 100000000000000000000) {s2 : Huge.St} {s3 s4 : Big.St} (e2 : Huge.it 6 (start b) = s2) (e3 : Huge.middle s2 = s3)
    (e4 : Big.it 56 s3 = s4) (k2 : s2.ok ≠ 0) (k4 : s4.ok ≠ 0) :
    Num.Ok σ 37 (G.hh κ magnet ((b : ℝ) / 100000000000000000000) 62) (Big.small s4) := by
  have h0 := kf.out.1; have h := kf.out.2
  set β : ℝ := (b : ℝ) / 100000000000000000000
  have n := G.hh_nonneg (κ := κ) magnet β
  have gd := G.hh_good (κ := κ) magnet (s := σ) (by norm_num) β
  have z := G.hh_zero (κ := κ) magnet β
  have r2 : Huge.Ok σ 120 (G.hh κ magnet β 6) s2 := by
    rw [← e2]
    exact Huge.iter_ok h0 hσ (hs h0 h) (Huge.tab h0 h) 6 (fun n => G.hh κ magnet β n) _ z n gd (fun _ => rfl) (start_ok κ hb) (by
      change (Huge.it 6 (start b)).ok ≠ 0; rw [e2]; exact k2)
  have r3 := Huge.middle_ok (n 6) (gd 6) r2
  rw [e3] at r3
  have r4 : Big.Ok σ 60 (G.hh κ magnet β (6 + 56)) s4 := by
    rw [← e4]
    exact Big.iter_ok h0 hσ (hs h0 h) (Big.tab h0 h) 56 (fun n => G.hh κ magnet β (6 + n)) _ (fun j => z _) (fun j => n _) (fun j => gd _) (fun _ => rfl) r3 (by
      change (Big.it 56 s3).ok ≠ 0; rw [e4]; exact k4)
  exact Big.small_ok (n 62) (gd 62) r4

/-- **The comparison magnet has a critical temperature, and its orbit reaches the region after 62 doublings.** -/
theorem magnet_critical (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) : ∃ β : ℝ, 0.99918686500535697408 ≤ β ∧ β ≤ 0.99918686500535762944
    ∧ ∀ n, (Num.frame h0 h).In (G.hh κ magnet β (62 + n)) := by
  obtain ⟨o1, o2, o3, o4, gd⟩ := good
  obtain ⟨β, h1, h2, h3⟩ := certificate_of h0 h magnet (β₁ := ((99918686500535697408 : ℕ) : ℝ) / 100000000000000000000)
    (β₂ := ((99918686500535762944 : ℕ) : ℝ) / 100000000000000000000) (by positivity) (by norm_num) 62
    (follow (by norm_num) warm_first warm_eq3 warm_then o1 o3) (follow (by norm_num) cold_first cold_eq3 cold_then o2 o4) gd
  exact ⟨β, le_trans (by norm_num) h1, h2.trans (by norm_num), h3⟩

end Dyson.W

end

/-! ## 71. The comparison magnet is wider than the φ⁴ laws of strength 0.0185 -/

section

open Finset Filter Topology MeasureTheory Set
open scoped BigOperators Nat

namespace Dyson.GT
open Dyson.Ord Dyson.Phi Dyson.G

variable {κ : ℝ} [kf : Fact (0 < κ ∧ κ ^ 3 = 1 / 32)]

/-- the exponential moments of an atom with a density -/
theorem Pn_density {ρ : ℝ → ℝ} (d : Dens ρ) {a : Law} (ha : ∀ l, a.m l = mo ρ l / mo ρ 0) {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) :
    Pn κ a β 0 t = (mo ρ 0)⁻¹ * ∫ v, Real.cosh (Real.sqrt β * t * v) * ρ v := by
  have s := (d.series (Real.sqrt β * t)).mul_left (mo ρ 0)⁻¹
  refine (Pn_series (κ := κ) a β 0 t).unique (s.congr_fun ?_)
  intro l
  change cw l * t ^ (2 * l) * ((|β| / 2) ^ l * a.m l / l !) = _
  have e : Real.sqrt β ^ (2 * l) = β ^ l := by rw [pow_mul, Real.sq_sqrt hβ]
  rw [ha, abs_of_nonneg hβ, mul_pow, e]; unfold cw
  have m0 := (d.mo_pos 0).ne'
  rw [div_pow]; field_simp

/-- a density that is narrower than all laws `exp (-(p v ^ 2 + q v ^ 4))` -/
theorem Narrow.of_density {ρ : ℝ → ℝ} (d : Dens ρ) {a : Law} (ha : ∀ l, a.m l = mo ρ l / mo ρ 0) {q : ℝ} (hq : 0 < q)
    (h : ∀ p, HumpOn ρ (ex p q)) : Narrow κ a 1 0 q := by
  intro p
  have s := (h p).smooth d (ex_dens hq p)
  have e : Pn κ a 1 0 = fun t => (mo ρ 0)⁻¹ * ∫ v, Real.cosh (t * v) * ρ v := by
    funext t; rw [Pn_density d ha zero_le_one, Real.sqrt_one, one_mul]
  rw [e]
  have := (G.HumpOn_scale (inv_pos.2 (d.mo_pos 0)) (show (0 : ℝ) < 1 by norm_num)).2 s
  simp only [one_mul] at this; exact this

/-- Narrower in the sense of the exponent: `ρ v = exp (-u (v ^ 2))`, where `u (w) - q * w ^ 2` is convex. -/
theorem hump_of_convex {ρ u : ℝ → ℝ} {q : ℝ} (hu : ConvexOn ℝ (Ici 0) fun w => u w - q * w ^ 2) (h : ∀ v, ρ v = Real.exp (-u (v ^ 2))) (p : ℝ) :
    HumpOn ρ (ex p q) := by
  refine hump_of_concave (g := fun w => -(u w - q * w ^ 2) + p * w) ?_ (ex_pos p q) fun v _ => ?_
  · refine hu.neg.add ⟨convex_Ici 0, fun x _ y _ a b _ _ _ => le_of_eq ?_⟩
    simp only [smul_eq_mul]; ring
  · rw [h]; unfold ex; rw [← Real.exp_add]; congr 1; ring

end Dyson.GT

namespace Dyson.W
open Dyson.Ord Dyson.Phi Dyson.G Dyson.GT

variable {κ : ℝ} [kf : Fact (0 < κ ∧ κ ^ 3 = 1 / 32)]

theorem concave_log {c : ℝ} (hc : 16 / 441 ≤ 2 * c) (A : ℝ) : ConcaveOn ℝ (Ici 0) fun w : ℝ => A * w - c * w ^ 2 - 16 * Real.log (1 + w / 21) := by
  have der : ∀ w : ℝ, 0 ≤ w → HasDerivAt (fun w : ℝ => A * w - c * w ^ 2 - 16 * Real.log (1 + w / 21)) (A - c * (2 * w) - 16 / (21 + w)) w := by
    intro w hw
    have p : 0 < 1 + w / 21 := by positivity
    have h1 := (hasDerivAt_id w).const_mul A
    have h2 := (hasDerivAt_pow 2 w).const_mul c
    have h3 := ((((hasDerivAt_id w).div_const 21).const_add 1).log p.ne').const_mul 16
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    have p' : (21 : ℝ) + w ≠ 0 := by positivity
    simp only [id_eq] at p ⊢
    push_cast; field_simp
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) (fun w hw => (der w hw).continuousAt.continuousWithinAt)
    (fun w hw => ?_) ?_
  · rw [interior_Ici] at hw; exact (der w (le_of_lt hw)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]; intro x hx y hy xy
    have hx : 0 < x := hx; have hy : 0 < y := hy
    rw [(der x hx.le).deriv, (der y hy.le).deriv]
    have e : 16 / (21 + x) - 16 / (21 + y) = 16 * (y - x) / ((21 + x) * (21 + y)) := by field_simp; ring
    have b : 16 * (y - x) / ((21 + x) * (21 + y)) ≤ 16 * (y - x) / 441 :=
      div_le_div_of_nonneg_left (by nlinarith) (by norm_num) (by nlinarith)
    nlinarith

/-- `W` is wider than every `φ ^ 4` law of strength 0.0185 -/
theorem wide {b : ℝ} (hb : 0.9905 ≤ b) (p : ℝ) : HumpOn (Fi p 0.0185) (Pn κ magnet b 0) := by
  have b0 : 0 < b := by norm_num at hb; linarith
  have s0 := Real.sqrt_pos.2 b0
  have s2 := Real.sq_sqrt b0.le
  have s4 : Real.sqrt b ^ 4 = b ^ 2 := by rw [show Real.sqrt b ^ 4 = (Real.sqrt b ^ 2) ^ 2 by ring, s2]
  have h1 : HumpOn (ex (b * p) (b ^ 2 * 0.0185)) wt := by
    refine hump_of_concave (g := fun w => (151 / 100 - b * p) * w - (b ^ 2 * 0.0185 - 1 / 10 ^ 50) * w ^ 2 - 16 * Real.log (1 + w / 21))
      (concave_log (by norm_num at hb ⊢; nlinarith) _) wt_dens.pos fun v _ => ?_
    have p0 : (0 : ℝ) < 1 + v ^ 2 / 21 := by positivity
    have e : (1 + v ^ 2 / 21) ^ 16 = Real.exp (16 * Real.log (1 + v ^ 2 / 21)) := by
      rw [show (16 : ℝ) * Real.log (1 + v ^ 2 / 21) = ((16 : ℕ) : ℝ) * Real.log (1 + v ^ 2 / 21) by norm_num, Real.exp_nat_mul, Real.exp_log p0]
    unfold wt; rw [e]; unfold ex; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h2 := HumpOn.stretch (h1.smooth (ex_dens (by positivity) _) wt_dens) s0
  have e1 : Fi p 0.0185 = fun t => Real.sqrt b * ∫ v, Real.cosh (Real.sqrt b * t * v) * ex (b * p) (b ^ 2 * 0.0185) v := by
    funext t
    have := Fi_scale s0 p 0.0185 t
    rw [s2, s4] at this
    change _ = Real.sqrt b * Fi (b * p) (b ^ 2 * 0.0185) (Real.sqrt b * t)
    rw [this]; field_simp
  have e2 : Pn κ magnet b 0 = fun t => (mo wt 0)⁻¹ * ∫ v, Real.cosh (Real.sqrt b * t * v) * wt v := funext fun t => Pn_density wt_dens magnet_m b0.le t
  rw [e1, e2]
  exact (G.HumpOn_scale s0 (inv_pos.2 (wt_dens.mo_pos 0))).2 h2

end Dyson.W

end

/-! ## 72. One critical behaviour for all general atoms of the class -/

section

open Finset Filter Topology MeasureTheory Set
open scoped BigOperators Nat

namespace Dyson.GT
open Dyson.Ord Dyson.Phi Dyson.G Dyson.Num

variable {κ : ℝ} [kf : Fact (0 < κ ∧ κ ^ 3 = 1 / 32)]

/-- **The main theorem.** There are one limit law and one exponent for all magnets whose atom is narrower than the `φ ^ 4` laws of some
strength `q > 0`. -/
theorem all_magnets (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) : ∃ (W : ℕ → ℝ) (γ : ℝ),
    (0.716 < W 1 ∧ W 1 < 0.719 ∧ 2.49 * W 1 ^ 2 < W 2 ∧ W 2 < 2.51 * W 1 ^ 2) ∧ (1.299140729 < γ ∧ γ < 1.299140731)
    ∧ (∃ βI, 0 < βI ∧ Transition κ one W γ βI)
    ∧ ∀ (a : Law) (q : ℝ), 0 < q → Narrow κ a 1 0 q → ∃ βc > 0, Transition κ a W γ βc ∧ βc * a.m 1 < 1.1791 := by
  obtain ⟨bW, w1, w2, inW⟩ := Dyson.W.magnet_critical (κ := κ) h0 h
  obtain ⟨W, γ, hW, hγ, ⟨bI, i1, i2, inI⟩, T⟩ := reference h0 h
  have hI : 0 < bI := lt_trans (by norm_num) i1
  have hB : 0 < bW := lt_of_lt_of_le (by norm_num) w1
  have inI' : ∀ n, (frame h0 h).In (hh κ one bI (58 + n)) := fun n => by unfold one; rw [hh_ofList _ _ _ _ _ hI.le]; exact inI n
  have TI := T one hI 58 inI'
  have TW := T Dyson.W.magnet hB 62 inW
  refine ⟨W, γ, hW, hγ, ⟨bI, hI, TI⟩, fun a q hq H => ?_⟩
  obtain ⟨N, ε, ε0, nar⟩ := narrow_eventually a hq H one hW.2.1 TI.1.1
  have near : ∀ b, |b - bW| < 0.008 → 0.9905 ≤ b := fun b hb => by
    have := (abs_lt.1 hb).1; norm_num at this w1 ⊢; linarith
  obtain ⟨βc, hβ, c1, c2, c3⟩ := caught h0 h a one Dyson.W.magnet hI hB inI' TI TW (fun b hb β hβ => hump_one a hb hβ) ε0
    (show (0 : ℝ) < 0.008 by norm_num) (fun β hβ hn b _ hb => (nar β hβ hn).trans hβ (by norm_num) fun p => Dyson.W.wide (near b hb) p)
  obtain ⟨N₀, reach⟩ := into_region h0 h a one Dyson.W.magnet hI hB inI' inW hβ N
    (fun b hb n => by have := hump_all (κ := κ) one a (hump_one a hb hβ) n; simpa using this)
    (show (0 : ℝ) < 0.008 by norm_num)
    (fun b b1 b2 n => by
      have := hump_all (κ := κ) a Dyson.W.magnet (c3 b (hB.trans b1) (by rw [abs_of_pos (by linarith)]; linarith)) n
      simpa using this) c1 c2
  refine ⟨βc, hβ, T a hβ N₀ reach, ?_⟩
  have s := c1 0
  have e1 := hh_start (κ := κ) a hβ; have e2 := hh_start (κ := κ) one hI
  have m : one.m 1 = 1 := by change (∑ i : Fin 2, ((![1, -1] : Fin 2 → ℝ) i ^ 2) ^ 1) / ((2 : ℕ) : ℝ) = 1; simp [Fin.sum_univ_two]
  rw [m] at e2
  norm_num at i2 ⊢; linarith

end Dyson.GT

end

/-! ## 73. Mean values as integrals -/

section

/-!

The spins of the atoms are independent random numbers with the law `μ`, weighted with `exp (β * bond)`. All mean values are honest
integrals over the states of the `2 ^ n` atoms.
-/

open Finset Filter Topology MeasureTheory
open scoped BigOperators Nat

namespace Dyson

namespace Gibbs

theorem spin_meas : ∀ n, Measurable (total n)
  | 0 => measurable_id
  | n + 1 => by
      have := spin_meas n
      exact (this.comp measurable_fst).add (this.comp measurable_snd)

theorem bond_meas (κ : ℝ) : ∀ n, Measurable (bond κ (fun s : ℝ => s) n)
  | 0 => measurable_const
  | n + 1 => by
      have := bond_meas κ n
      exact ((this.comp measurable_fst).add (this.comp measurable_snd)).add (((spin_meas (n + 1)).pow_const 2).const_mul _)

variable {κ : ℝ} {μ : Measure ℝ} (at' : Atom μ)

section
include at'

theorem prob_free : ∀ n, IsProbabilityMeasure (free μ n)
  | 0 => at'.prob
  | n + 1 => by have := prob_free n; exact inferInstanceAs (IsProbabilityMeasure ((free μ n).prod (free μ n)))

theorem flip_free : ∀ n, MeasurePreserving (flip (Equiv.neg ℝ) n) (free μ n) (free μ n)
  | 0 => by
      have h : MeasurePreserving (fun x : ℝ => -x) μ μ := ⟨measurable_neg, at'.symm⟩
      exact h
  | n + 1 => by have h := flip_free n; have := prob_free at' n; exact h.prod h

end

/-- the weight of a state -/
noncomputable def w (κ β : ℝ) (n : ℕ) (x : Conf ℝ n) : ℝ := Real.exp (β * bond κ (fun s : ℝ => s) n x)

theorem w_meas (κ β : ℝ) (n : ℕ) : Measurable (w κ β n) := ((bond_meas κ n).const_mul β).exp

theorem w_pos (κ β : ℝ) (n : ℕ) (x : Conf ℝ n) : 0 < w κ β n x := Real.exp_pos _

/-- the unnormalised moments -/
noncomputable def mI (κ : ℝ) (μ : Measure ℝ) (β : ℝ) (n l : ℕ) : ℝ := ∫ x, w κ β n x * ((β * κ ^ n * total n x ^ 2 / 2) ^ l / l !) ∂free μ n

section
variable (hκ : 0 < κ) {β : ℝ} (hβ : 0 ≤ β)
include at' hκ hβ

/-- everything is integrable -/
theorem int_exp : ∀ (n : ℕ) (s : ℝ), Integrable (fun x => w κ β n x * Real.exp (s * total n x ^ 2)) (free μ n)
  | 0, s => by
      refine (at'.exp s).congr (Eventually.of_forall fun x => ?_)
      change _ = Real.exp (β * 0) * Real.exp (s * x ^ 2); simp
  | n + 1, s => by
      have := prob_free at' n
      have h := int_exp n (β * κ ^ (n + 1) + 2 * |s|)
      refine Integrable.mono' (h.mul_prod h) (((w_meas κ β (n + 1)).mul (((spin_meas (n + 1)).pow_const 2).const_mul s).exp).aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (mul_pos (w_pos _ _ _ _) (Real.exp_pos _)).le]
      change Real.exp (β * (bond κ _ n x.1 + bond κ _ n x.2 + κ ^ (n + 1) / 2 * (total n x.1 + total n x.2) ^ 2))
        * Real.exp (s * (total n x.1 + total n x.2) ^ 2) ≤ (Real.exp (β * bond κ _ n x.1) * Real.exp ((β * κ ^ (n + 1) + 2 * |s|) * total n x.1 ^ 2))
          * (Real.exp (β * bond κ _ n x.2) * Real.exp ((β * κ ^ (n + 1) + 2 * |s|) * total n x.2 ^ 2))
      simp only [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      set a := total n x.1; set b := total n x.2
      have k : 0 ≤ β * κ ^ (n + 1) := by positivity
      have c : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
      have c0 : 0 ≤ (a + b) ^ 2 := sq_nonneg _
      have e1 : s * (a + b) ^ 2 ≤ |s| * (2 * (a ^ 2 + b ^ 2)) :=
        (mul_le_mul_of_nonneg_right (le_abs_self s) c0).trans (mul_le_mul_of_nonneg_left c (abs_nonneg s))
      have e2 := mul_le_mul_of_nonneg_left c k
      nlinarith

theorem int_pow (n i : ℕ) : Integrable (fun x => w κ β n x * total n x ^ i) (free μ n) := by
  refine Integrable.mono' ((int_exp at' hκ hβ n 1).const_mul (1 + i ! : ℝ)) (((w_meas κ β n).mul ((spin_meas n).pow_const i)).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  have p := w_pos κ β n x
  rw [norm_mul, Real.norm_of_nonneg p.le, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ p.le
  rw [one_mul]
  set a := total n x
  have e := Real.pow_div_factorial_le_exp (a ^ 2) (sq_nonneg a) i
  have f0 : (0 : ℝ) < i ! := by positivity
  rw [div_le_iff₀ f0] at e
  have o : 1 ≤ Real.exp (a ^ 2) := Real.one_le_exp (sq_nonneg a)
  have c : ‖a ^ i‖ ≤ 1 + (a ^ 2) ^ i := by
    rw [Real.norm_eq_abs, ← pow_mul, mul_comm 2 i, pow_mul]
    nlinarith [sq_nonneg (|a ^ i| - 1), sq_abs (a ^ i), abs_nonneg (a ^ i)]
  nlinarith

omit hκ hβ in
theorem odd_zero (n : ℕ) {i : ℕ} (hi : Odd i) : ∫ x, w κ β n x * total n x ^ i ∂free μ n = 0 := by
  have h := flip_free at' n
  have m : AEStronglyMeasurable (fun x => w κ β n x * total n x ^ i) ((free μ n).map (flip (Equiv.neg ℝ) n)) :=
    ((w_meas κ β n).mul ((spin_meas n).pow_const i)).aestronglyMeasurable
  have e := integral_map h.measurable.aemeasurable m
  rw [h.map_eq] at e
  have f : ∀ x, w κ β n (flip (Equiv.neg ℝ) n x) * total n (flip (Equiv.neg ℝ) n x) ^ i = -(w κ β n x * total n x ^ i) := by
    intro x
    have h1 : bond κ (fun s : ℝ => s) n (flip (Equiv.neg ℝ) n x) = bond κ (fun s : ℝ => s) n x := bond_flip κ (fun s : ℝ => s) (Equiv.neg ℝ) (fun _ => rfl) n x
    have h2 : total n (flip (Equiv.neg ℝ) n x) = -total n x := spin_flip (fun s : ℝ => s) (Equiv.neg ℝ) (fun _ => rfl) n x
    unfold w; rw [h1, h2, hi.neg_pow]; ring
  simp only [f, integral_neg] at e
  linarith

omit at' hκ hβ in
theorem mI_eq (n l : ℕ) : mI κ μ β n l = (β * κ ^ n / 2) ^ l / l ! * ∫ x, w κ β n x * total n x ^ (2 * l) ∂free μ n := by
  unfold mI; rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only []
  rw [show β * κ ^ n * total n x ^ 2 / 2 = β * κ ^ n / 2 * total n x ^ 2 by ring, mul_pow, pow_mul]; ring

omit at' in
theorem mI_nonneg (n l : ℕ) : 0 ≤ mI κ μ β n l :=
  integral_nonneg fun x => mul_nonneg (w_pos _ _ _ _).le (by positivity)

/-- the exact recursion -/
theorem mI_succ (n m : ℕ) : HasSum (fun q : ℕ => (q.choose m : ℝ) * (κ ^ q
      * ∑ z ∈ antidiagonal q, A z.1 z.2 * (mI κ μ β n z.1 * mI κ μ β n z.2))) (mI κ μ β (n + 1) m) := by
  have := prob_free at' n
  let s := total n
  let v := w κ β n
  let t : Conf ℝ n × Conf ℝ n → ℝ := fun x => β * κ ^ (n + 1) / 2 * (s x.1 + s x.2) ^ 2
  let P : Measure (Conf ℝ n × Conf ℝ n) := (free μ n).prod (free μ n)
  have sm : Measurable s := spin_meas n
  have vm : Measurable v := w_meas κ β n
  have tm : Measurable t := (((sm.comp measurable_fst).add (sm.comp measurable_snd)).pow_const 2).const_mul _
  have t0 : ∀ x, 0 ≤ t x := fun x => by change 0 ≤ β * κ ^ (n + 1) / 2 * (s x.1 + s x.2) ^ 2; positivity
  have v0 : ∀ x, 0 < v x := w_pos κ β n
  have e1 : ∀ x : Conf ℝ n × Conf ℝ n, v x.1 * v x.2 * (Real.exp (t x) * (t x ^ m / m !))
      = w κ β (n + 1) x * ((β * κ ^ (n + 1) * total (n + 1) x ^ 2 / 2) ^ m / m !) := by
    intro x
    have h1 : w κ β (n + 1) x = v x.1 * v x.2 * Real.exp (t x) := by
      change Real.exp (β * (bond κ _ n x.1 + bond κ _ n x.2 + κ ^ (n + 1) / 2 * (s x.1 + s x.2) ^ 2)) = Real.exp (β * bond κ _ n x.1) * Real.exp (β * bond κ _ n x.2) * Real.exp (t x)
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h2 : β * κ ^ (n + 1) * total (n + 1) x ^ 2 / 2 = t x := by
      change β * κ ^ (n + 1) * (s x.1 + s x.2) ^ 2 / 2 = β * κ ^ (n + 1) / 2 * (s x.1 + s x.2) ^ 2
      ring
    rw [h1, h2]; ring
  have pt : ∀ x, HasSum (fun q : ℕ => v x.1 * v x.2 * ((q.choose m : ℝ) * (t x ^ q / q !))) (v x.1 * v x.2 * (Real.exp (t x) * (t x ^ m / m !))) :=
    fun x => (mul_exp (t x) m).mul_left _
  have H := hasSum_integral_of_dominated_convergence (μ := P)
    (F := fun (q : ℕ) x => v x.1 * v x.2 * ((q.choose m : ℝ) * (t x ^ q / q !))) (f := fun x => v x.1 * v x.2 * (Real.exp (t x) * (t x ^ m / m !)))
    (fun q x => v x.1 * v x.2 * ((q.choose m : ℝ) * (t x ^ q / q !)))
    (fun q => (((vm.comp measurable_fst).mul (vm.comp measurable_snd)).mul (((tm.pow_const q).div_const _).const_mul _)).aestronglyMeasurable)
    (fun q => Eventually.of_forall fun x => by
      have := v0 x.1; have := v0 x.2; have := t0 x
      rw [Real.norm_of_nonneg (by positivity)])
    (Eventually.of_forall fun x => (pt x).summable)
    (by
      simp only [(pt _).tsum_eq, e1]
      have h := int_exp at' hκ hβ (n + 1) (β * κ ^ (n + 1) / 2)
      refine Integrable.mono' h (((w_meas κ β (n + 1)).mul (((((spin_meas (n + 1)).pow_const 2).const_mul _).div_const _).pow_const m |>.div_const _)).aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      have p := w_pos κ β (n + 1) x
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ p.le
      refine (Real.pow_div_factorial_le_exp _ (by positivity) m).trans (le_of_eq ?_)
      congr 1; ring)
    (Eventually.of_forall pt)
  simp only [e1] at H
  change HasSum _ (∫ x, w κ β (n + 1) x * ((β * κ ^ (n + 1) * total (n + 1) x ^ 2 / 2) ^ m / m !) ∂P)
  suffices e0 : ∀ q : ℕ, ∫ x, v x.1 * v x.2 * ((q.choose m : ℝ) * (t x ^ q / q !)) ∂P
      = (q.choose m : ℝ) * (κ ^ q * ∑ z ∈ antidiagonal q, A z.1 z.2 * (mI κ μ β n z.1 * mI κ μ β n z.2)) by
    simp only [e0] at H; exact H
  intro q
  let M : ℕ → ℝ := fun i => ∫ x, v x * s x ^ i ∂free μ n
  have hM : ∀ i, Odd i → M i = 0 := fun i hi => odd_zero at' n hi
  have iM : ∀ i, Integrable (fun x => v x * s x ^ i) (free μ n) := int_pow at' hκ hβ n
  have e2 : ∫ x, v x.1 * v x.2 * (s x.1 + s x.2) ^ (2 * q) ∂P
      = ∑ k ∈ range (q + 1), ((2 * q).choose (2 * k) : ℝ) * (M (2 * k) * M (2 * q - 2 * k)) := by
    have e3 : ∀ x : Conf ℝ n × Conf ℝ n, v x.1 * v x.2 * (s x.1 + s x.2) ^ (2 * q)
        = ∑ i ∈ range (2 * q + 1), ((2 * q).choose i : ℝ)
          * ((v x.1 * s x.1 ^ i) * (v x.2 * s x.2 ^ (2 * q - i))) := by
      intro x; rw [add_pow, mul_sum]; refine sum_congr rfl fun i _ => ?_; ring
    simp only [e3]
    rw [integral_finsetSum _ fun i _ => ((iM i).mul_prod (iM _)).const_mul _]
    rw [← even_sum (fun i => ((2 * q).choose i : ℝ) * (M i * M (2 * q - i)))
      (fun i hi => by simp [hM i hi]) q]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]; congr 1
    exact integral_prod_mul (fun x => v x * s x ^ i) fun x => v x * s x ^ (2 * q - i)
  have e4 : ∫ x, v x.1 * v x.2 * ((q.choose m : ℝ) * (t x ^ q / q !)) ∂P
      = (q.choose m : ℝ) * ((β * κ ^ (n + 1) / 2) ^ q / q ! * ∫ x, v x.1 * v x.2 * (s x.1 + s x.2) ^ (2 * q) ∂P) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change v x.1 * v x.2 * ((q.choose m : ℝ) * ((β * κ ^ (n + 1) / 2 * (s x.1 + s x.2) ^ 2) ^ q / q !))
      = (q.choose m : ℝ) * ((β * κ ^ (n + 1) / 2) ^ q / q ! * (v x.1 * v x.2 * (s x.1 + s x.2) ^ (2 * q)))
    rw [mul_pow, pow_mul (s x.1 + s x.2)]; ring
  rw [e4, e2]; congr 1; symm
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k p => A k p * (mI κ μ β n k * mI κ μ β n p)) q, mul_sum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk : k ≤ q := Nat.lt_succ_iff.1 (mem_range.1 hk)
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show k + p - k = p by omega, show 2 * (k + p) - 2 * k = 2 * p by omega, mI_eq, mI_eq]
  change _ * (A k p * (_ * M (2 * k) * (_ * M (2 * p)))) = _
  unfold A
  have h1 : (k ! : ℝ) ≠ 0 := by positivity
  have h2 : (p ! : ℝ) ≠ 0 := by positivity
  rw [show β * κ ^ (n + 1) / 2 = κ * (β * κ ^ n / 2) by ring, mul_pow, pow_add (β * κ ^ n / 2)]
  field_simp

theorem mI_good {σ : ℝ} (hσ : 1 ≤ σ) (n : ℕ) : Gd (pw σ) (mI κ μ β n) := by
  have i1 := int_exp at' hκ hβ n (σ * (β * κ ^ n / 2))
  have s0 : 0 ≤ σ := by linarith
  refine summable_of_sum_le (c := ∫ x, w κ β n x * Real.exp (σ * (β * κ ^ n / 2) * total n x ^ 2) ∂free μ n)
    (fun l => mul_nonneg (pw_pos hσ l).le (abs_nonneg _)) fun u => ?_
  have il : ∀ l, Integrable (fun x => pw σ l * (w κ β n x * ((β * κ ^ n * total n x ^ 2 / 2) ^ l / l !))) (free μ n) := fun l => by
    refine ((int_pow at' hκ hβ n (2 * l)).const_mul (pw σ l * ((β * κ ^ n / 2) ^ l / l !))).congr (Eventually.of_forall fun x => ?_)
    simp only []
    rw [show β * κ ^ n * total n x ^ 2 / 2 = β * κ ^ n / 2 * total n x ^ 2 by ring, mul_pow, pow_mul]; ring
  have e : ∀ l, pw σ l * |mI κ μ β n l| = ∫ x, pw σ l * (w κ β n x * ((β * κ ^ n * total n x ^ 2 / 2) ^ l / l !)) ∂free μ n := fun l => by
    rw [abs_of_nonneg (mI_nonneg hκ hβ n l), integral_const_mul]; rfl
  simp only [e]
  rw [← integral_finsetSum _ fun l _ => il l]
  refine integral_mono (integrable_finsetSum _ fun l _ => il l) i1 fun x => ?_
  have h := sum_le_hasSum u (fun l _ => by positivity) (hasSum_exp (σ * (β * κ ^ n / 2) * total n x ^ 2))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (w_pos κ β n x).le)
  rw [mul_sum]; refine sum_congr rfl fun l _ => ?_
  rw [show σ * (β * κ ^ n / 2) * total n x ^ 2 = σ * (β * κ ^ n * total n x ^ 2 / 2) by ring, mul_pow]; unfold pw; ring

theorem mI_rec {σ : ℝ} (hσ : 1 ≤ σ) (hs : 2 * (κ * (σ + 1)) ≤ σ) (n : ℕ) :
    mI κ μ β (n + 1) = Q κ (mI κ μ β n) (mI κ μ β n) := by
  funext m
  have g := mI_good at' hκ hβ hσ n
  have h1 := hasSum_antidiagonal ((Q_main hκ hσ hs g g).1 m)
  refine (mI_succ at' hκ hβ n m).unique ?_
  change HasSum _ (∑' z : ℕ × ℕ, S κ m z.1 z.2 * (mI κ μ β n z.1 * mI κ μ β n z.2))
  convert h1 using 2 with q
  rw [mul_sum, mul_sum]; refine sum_congr rfl fun z hz => ?_
  have hz : z.1 + z.2 = q := mem_antidiagonal.1 hz
  unfold S; rw [hz]; ring

theorem mI_zero_pos (n : ℕ) : 0 < mI κ μ β n 0 := by
  have p := prob_free at' n
  have i := int_pow at' hκ hβ n 0
  simp only [pow_zero, mul_one] at i
  have e : mI κ μ β n 0 = ∫ x, w κ β n x ∂free μ n := by unfold mI; simp
  rw [e]; exact integral_exp_pos i

/-- **The recursion with integrals and the sequence of the general atom agree.** -/
theorem hh_eq [kf : Fact (0 < κ ∧ κ ^ 3 = 1 / 32)] {a : G.Law} (ha : ∀ l, a.m l = ∫ x, (x ^ 2) ^ l ∂μ) :
    ∀ n, G.hh κ a β n = (1 / mI κ μ β n 0) • mI κ μ β n
  | 0 => by
      funext l
      have w0 : ∀ x : ℝ, w κ β 0 x = 1 := fun x => by change Real.exp (β * 0) = 1; simp
      have p := at'.prob
      have e : ∀ l, mI κ μ β 0 l = (β / 2) ^ l / l ! * ∫ x, (x ^ 2) ^ l ∂μ := fun l => by
        rw [mI_eq, pow_zero, mul_one]
        congr 1; refine integral_congr_ae (Eventually.of_forall fun x : ℝ => ?_)
        change w κ β 0 x * x ^ (2 * l) = (x ^ 2) ^ l
        rw [w0, one_mul, pow_mul]
      change (|β| / 2) ^ l * a.m l / l ! = 1 / mI κ μ β 0 0 * mI κ μ β 0 l
      rw [e, e, ha, abs_of_nonneg hβ]; simp; ring
  | n + 1 => by
      have p := mI_zero_pos at' hκ hβ n
      have hs := Num.hs kf.out.1 kf.out.2
      change step κ (G.hh κ a β n) = _
      rw [hh_eq ha n, step_smul κ (by positivity)]
      unfold step; rw [← mI_rec at' hκ hβ Num.hσ hs n]

theorem gibbs_eq [kf : Fact (0 < κ ∧ κ ^ 3 = 1 / 32)] {a : G.Law} (ha : ∀ l, a.m l = ∫ x, (x ^ 2) ^ l ∂μ) (n l : ℕ) :
    gibbs κ μ β n (fun x => (β * κ ^ n * total n x ^ 2) ^ l) = GT.av κ a β n l := by
  have p := mI_zero_pos at' hκ hβ n
  have e0 : mI κ μ β n 0 = ∫ x, w κ β n x ∂free μ n := by unfold mI; simp
  unfold GT.av; rw [hh_eq at' hκ hβ ha n]
  change (∫ x, w κ β n x * (β * κ ^ n * total n x ^ 2) ^ l ∂free μ n) / (∫ x, w κ β n x ∂free μ n) = 2 ^ l * l ! * (1 / mI κ μ β n 0 * mI κ μ β n l)
  rw [← e0]
  have e1 : ∫ x, w κ β n x * (β * κ ^ n * total n x ^ 2) ^ l ∂free μ n = 2 ^ l * l ! * mI κ μ β n l := by
    unfold mI; rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only []; rw [div_pow]; field_simp
  rw [e1]; ring

end
end Gibbs
end Dyson

end

/-! ## 74. The theorem for atoms with any law -/

section

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators Nat

namespace Dyson

namespace Gibbs
open Dyson.GT Dyson.Ord Dyson.Phi

theorem pow_int {μ : Measure ℝ} (at' : Atom μ) (l : ℕ) : Integrable (fun x => (x ^ 2) ^ l) μ := by
  refine Integrable.mono' ((at'.exp 1).const_mul (l ! : ℝ)) (by fun_prop : Measurable fun x : ℝ => (x ^ 2) ^ l).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have e := Real.pow_div_factorial_le_exp (x ^ 2) (sq_nonneg x) l
  rw [Real.norm_of_nonneg (by positivity), one_mul]
  rwa [div_le_iff₀ (by positivity), mul_comm] at e

/-- **Every law is a limit of finite lists.** -/
theorem exists_law {μ : Measure ℝ} (at' : Atom μ) : ∃ a : G.Law, ∀ l, a.m l = ∫ x, (x ^ 2) ^ l ∂μ := by
  have := at'.prob
  obtain ⟨Ω, _, P, X, mX, lX, iX, pP⟩ := exists_iid ℕ μ
  have slln : ∀ f : ℝ → ℝ, Measurable f → Integrable f μ → ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ range n, f (X i ω)) / n) atTop (𝓝 (∫ x, f x ∂μ)) := by
    intro f mf i1
    have id0 : ∀ i, IdentDistrib (X i) (X 0) P P := fun i => ⟨(mX i).aemeasurable, (mX 0).aemeasurable, by rw [(lX i).map_eq, (lX 0).map_eq]⟩
    have s := strong_law_ae_real (fun i ω => f (X i ω)) (by
        have : Integrable f (P.map (X 0)) := by rw [(lX 0).map_eq]; exact i1
        exact this.comp_measurable (mX 0))
      (fun i j hij => (iX.indepFun hij).comp mf mf) fun i => (id0 i).comp mf
    have e : ∫ ω, f (X 0 ω) ∂P = ∫ x, f x ∂μ := by rw [← (lX 0).map_eq, integral_map (mX 0).aemeasurable mf.aestronglyMeasurable]
    rw [e] at s; exact s
  have A1 := ae_all_iff.2 fun l : ℕ => slln (fun x => (x ^ 2) ^ l) (by fun_prop) (pow_int at' l)
  have A2 := ae_all_iff.2 fun s : ℕ => slln (fun x => Real.exp (s * x ^ 2)) (by fun_prop) (at'.exp s)
  obtain ⟨ω, h1, h2⟩ := (A1.and A2).exists
  set x : ℕ → ℝ := fun i => X i ω
  have avg : ∀ (g : ℝ → ℝ) (R : ℕ), (∑ i : Fin (2 * (R + 1)), g (both x i ^ 2)) / ((2 * (R + 1) : ℕ) : ℝ) = (∑ i ∈ range (R + 1), g (x i ^ 2)) / ((R + 1 : ℕ) : ℝ) := by
    intro g R; rw [sum_both]; push_cast; field_simp
  refine ⟨{ k := fun R => 2 * (R + 1), kp := fun R => by omega, a := fun R i => both x i, τ := fun R => partner (R + 1),
            sym := fun R i => both_partner x _ i, m := fun l => ∫ x, (x ^ 2) ^ l ∂μ, lim := fun l => ?_, bd := fun s => ?_,
            m1 := by simpa using at'.pos }, fun l => rfl⟩
  · simp only [avg (fun y => y ^ l)]
    exact (tendsto_add_atTop_iff_nat 1).2 (h1 l)
  · obtain ⟨m, hm⟩ := exists_nat_ge s
    obtain ⟨B, hB⟩ := ((tendsto_add_atTop_iff_nat 1).2 (h2 m)).bddAbove_range
    refine ⟨B, fun R => ?_⟩
    rw [avg (fun y => Real.exp (s * y)) R]
    refine le_trans ?_ (hB ⟨R, rfl⟩)
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)

theorem cosh_int {μ : Measure ℝ} (at' : Atom μ) (t : ℝ) : Integrable (fun s => Real.cosh (t * s)) μ := by
  refine Integrable.mono' (at'.exp (t ^ 2 / 2)) (by fun_prop : Measurable fun s : ℝ => Real.cosh (t * s)).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (Real.cosh_pos _).le]
  refine (Real.cosh_le_exp_half_sq _).trans (le_of_eq ?_); congr 1; ring

/-- the series of the exponential moments -/
theorem cosh_series {μ : Measure ℝ} (at' : Atom μ) (t : ℝ) :
    HasSum (fun l : ℕ => 1 / (2 * l)! * t ^ (2 * l) * ∫ x, (x ^ 2) ^ l ∂μ) (∫ s, Real.cosh (t * s) ∂μ) := by
  have H := hasSum_integral_of_dominated_convergence (μ := μ)
    (F := fun (l : ℕ) (v : ℝ) => (t * v) ^ (2 * l) / (2 * l)!) (f := fun v => Real.cosh (t * v))
    (fun l v => (t * v) ^ (2 * l) / (2 * l)!)
    (fun l => (by fun_prop : Measurable fun v : ℝ => (t * v) ^ (2 * l) / (2 * l)!).aestronglyMeasurable)
    (fun l => Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg]; rw [pow_mul]; positivity)
    (Eventually.of_forall fun v => (Real.hasSum_cosh (t * v)).summable)
    (by simp only [(Real.hasSum_cosh _).tsum_eq]; exact cosh_int at' t)
    (Eventually.of_forall fun v => Real.hasSum_cosh (t * v))
  refine H.congr_fun ?_
  intro l
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only []; rw [mul_pow, pow_mul v]; ring

variable {κ : ℝ} [kf : Fact (0 < κ ∧ κ ^ 3 = 1 / 32)]

theorem Pn_atom {μ : Measure ℝ} (at' : Atom μ) {a : G.Law} (ha : ∀ l, a.m l = ∫ x, (x ^ 2) ^ l ∂μ) (t : ℝ) : G.Pn κ a 1 0 t = ∫ s, Real.cosh (t * s) ∂μ := by
  refine (G.Pn_series (κ := κ) a 1 0 t).unique ((cosh_series at' t).congr_fun ?_)
  intro l
  change G.cw l * t ^ (2 * l) * ((|1| / 2) ^ l * a.m l / l !) = _
  rw [ha, abs_one, div_pow, one_pow]; unfold G.cw; field_simp

theorem narrow_of {μ : Measure ℝ} (at' : Atom μ) {a : G.Law} (ha : ∀ l, a.m l = ∫ x, (x ^ 2) ^ l ∂μ) {q : ℝ} (h : Narrower μ q) : GT.Narrow κ a 1 0 q := by
  intro p x y z x0 xy yz C c1 c3
  rw [Pn_atom at' ha] at c1 c3 ⊢
  exact h p x0 xy yz C c1 c3

/-- the two notions of a phase transition agree -/
theorem transition_of {μ : Measure ℝ} (at' : Atom μ) {a : G.Law} (ha : ∀ l, a.m l = ∫ x, (x ^ 2) ^ l ∂μ) {W : ℕ → ℝ} {γ βc : ℝ} (hβ : 0 < βc)
    (T : GT.Transition κ a W γ βc) : PhaseTransition κ μ W γ βc := by
  have h0 := kf.out.1
  have L : ∀ β, 0 < β → (GT.HasLimit κ a β W ↔ LimitLaw κ μ β W) := fun β hb => by
    refine forall_congr' fun l => ?_
    simp only [gibbs_eq at' h0 hb.le ha]
  have sq : ∀ β, 0 < β → ∀ n, gibbs κ μ β n (fun x => total n x ^ 2) = G.ms κ a β n := fun β hb n => by
    have e := gibbs_eq at' h0 hb.le ha n 1
    unfold GT.av at e
    have k : 0 < β * κ ^ n := by positivity
    have e2 : gibbs κ μ β n (fun x => (β * κ ^ n * total n x ^ 2) ^ 1) = β * κ ^ n * gibbs κ μ β n (fun x => total n x ^ 2) := by
      unfold gibbs; rw [mul_div_assoc', ← integral_const_mul]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun x => ?_); simp only [pow_one]; ring
    rw [e2] at e
    unfold G.ms; rw [eq_div_iff k.ne', mul_comm]
    rw [e]; simp
  have sq4 : ∀ β, 0 < β → ∀ n, gibbs κ μ β n (fun x => (total n x / 2 ^ n) ^ 2) = G.ms κ a β n / 4 ^ n := fun β hb n => by
    rw [← sq β hb n]; unfold gibbs; rw [div_right_comm, ← integral_div (4 ^ n : ℝ)]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only []; rw [div_pow, ← pow_mul, mul_comm n 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]; ring
  have X : ∀ β, 0 < β → ∀ χ, GT.Susceptibility κ a β χ → Chi κ μ β χ := fun β hb χ h => by
    unfold Chi; simp only [sq β hb]; exact h
  have M : ∀ β, 0 < β → ∀ M, GT.Magnetization κ a β M → Mag κ μ β M := fun β hb M h => by
    refine ⟨h.1, ?_⟩; simp only [sq4 β hb]; exact h.2
  obtain ⟨⟨t1, t2⟩, t3, ⟨t4, t5⟩, t6, C₁, C₂, t₀, c1, c2, c3, c4, t7⟩ := T
  refine ⟨⟨(L _ hβ).1 t1, fun β hb h => t2 β hb ((L β hb).2 h)⟩, fun β hb hc => ?_, ⟨?_, M _ hβ 0 t5⟩, fun β hb => ?_, C₁, C₂, t₀, c1, c2, c3, c4, fun t p1 p2 => ?_⟩
  · obtain ⟨⟨χ, hχ⟩, m⟩ := t3 β hb hc
    exact ⟨⟨χ, X β hb χ hχ⟩, M β hb 0 m⟩
  · simp only [sq βc hβ]; exact t4
  · obtain ⟨m, m0, hm⟩ := t6 β hb; exact ⟨m, m0, M β (hβ.trans hb) m hm⟩
  · obtain ⟨⟨χ, x1, x2⟩, m, m1, m2⟩ := t7 t p1 p2
    exact ⟨⟨χ, X _ (by linarith) χ x1, x2⟩, m, M _ (by linarith) m m1, m2⟩

end Gibbs
end Dyson

end

/-! ## 75. When is an atom narrower than the φ⁴ laws? -/

section

open Finset Filter Topology MeasureTheory
open scoped BigOperators Nat

namespace Dyson

/-! ### Densities -/



namespace Gibbs
open Dyson.GT Dyson.Ord Dyson.Phi

/-- a convex function on the positive half-line lies above a straight line -/
theorem convex_low {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) : ∃ A B : ℝ, ∀ w, 0 ≤ w → A + B * w ≤ f w := by
  refine ⟨f 1 - |f 1 - f 0| - |f 2 - f 1|, -(|f 1 - f 0| + |f 2 - f 1|), fun w hw => ?_⟩
  have a1 := abs_nonneg (f 1 - f 0); have a2 := abs_nonneg (f 2 - f 1)
  have b1 := neg_abs_le (f 1 - f 0); have b2 := le_abs_self (f 2 - f 1)
  rcases le_or_gt 1 w with h | h
  · -- the point 1 lies between 0 and w
    have w0 : 0 < w := by linarith
    have c := hf.2 (Set.mem_Ici.2 le_rfl : (0 : ℝ) ∈ Set.Ici 0) (Set.mem_Ici.2 hw : w ∈ Set.Ici 0) (show 0 ≤ 1 - 1 / w by rw [sub_nonneg, div_le_one w0]; exact h)
      (show 0 ≤ 1 / w by positivity) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at c
    rw [one_div_mul_cancel w0.ne'] at c
    have c2 : w * f 1 ≤ (w - 1) * f 0 + f w := by
      have := mul_le_mul_of_nonneg_left c w0.le
      have e : w * ((1 - 1 / w) * f 0 + 1 / w * f w) = (w - 1) * f 0 + f w := by field_simp
      linarith
    nlinarith
  · -- the point 1 lies between w and 2
    have p : 0 < 2 - w := by linarith
    have c := hf.2 (Set.mem_Ici.2 hw : w ∈ Set.Ici 0) (Set.mem_Ici.2 (by norm_num) : (2 : ℝ) ∈ Set.Ici 0) (show 0 ≤ 1 / (2 - w) by positivity)
      (show 0 ≤ 1 - 1 / (2 - w) by rw [sub_nonneg, div_le_one p]; linarith) (by ring)
    simp only [smul_eq_mul] at c
    have e1 : 1 / (2 - w) * w + (1 - 1 / (2 - w)) * 2 = 1 := by field_simp; ring
    rw [e1] at c
    have c2 : (2 - w) * f 1 ≤ f w + (1 - w) * f 2 := by
      have := mul_le_mul_of_nonneg_left c p.le
      have e : (2 - w) * (1 / (2 - w) * f w + (1 - 1 / (2 - w)) * f 2) = f w + (1 - w) * f 2 := by field_simp; ring
      linarith
    nlinarith

section
variable {v : ℝ → ℝ} (hv : Continuous v) {q : ℝ} (hq : 0 < q) (hc : ConvexOn ℝ (Set.Ici 0) fun w => v w - q * w ^ 2)
include hv hq hc

theorem dens_v : Dens (fun s => Real.exp (-v (s ^ 2))) ∧ ∀ c : ℝ, Integrable fun s => Real.exp (c * s ^ 2) * Real.exp (-v (s ^ 2)) := by
  obtain ⟨A, B, h⟩ := convex_low hc
  have le : ∀ s c, Real.exp (c * s ^ 2) * Real.exp (-v (s ^ 2)) ≤ Real.exp (-A) * ex (B - c) q s := fun s c => by
    unfold ex; rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    have := h (s ^ 2) (sq_nonneg s); nlinarith
  have I : ∀ c : ℝ, Integrable fun s => Real.exp (c * s ^ 2) * Real.exp (-v (s ^ 2)) := fun c => by
    have i := Phi.int_pow hq (B - c) 0
    simp only [mul_zero, pow_zero, one_mul] at i
    refine Integrable.mono' (i.const_mul (Real.exp (-A))) (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (by positivity)]; exact le s c
  refine ⟨⟨by fun_prop, fun s => Real.exp_pos _, fun s => by rw [sq_abs], fun t => ?_⟩, I⟩
  refine Integrable.mono' (I (t ^ 2 / 2)) (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (mul_pos (Real.cosh_pos _) (Real.exp_pos _)).le]
  refine mul_le_mul_of_nonneg_right ((Real.cosh_le_exp_half_sq _).trans (le_of_eq ?_)) (Real.exp_pos _).le
  congr 1; ring

theorem density_facts : 0 < ∫ t, Real.exp (-v (t ^ 2))
    ∧ (∀ f : ℝ → ℝ, (Integrable fun s => f s * Real.exp (-v (s ^ 2))) → Integrable f (densityLaw v)
      ∧ ∫ s, f s ∂densityLaw v = (∫ s, f s * Real.exp (-v (s ^ 2))) / ∫ t, Real.exp (-v (t ^ 2))) := by
  obtain ⟨d, I⟩ := dens_v hv hq hc
  have e0 : mo (fun s => Real.exp (-v (s ^ 2))) 0 = ∫ t, Real.exp (-v (t ^ 2)) := by unfold mo; simp
  have Z0 : 0 < ∫ t, Real.exp (-v (t ^ 2)) := e0 ▸ d.mo_pos 0
  refine ⟨Z0, fun f hf => ?_⟩
  unfold densityLaw
  set Z := ∫ t, Real.exp (-v (t ^ 2))
  have meas : Measurable fun s => ENNReal.ofReal (Real.exp (-v (s ^ 2)) / Z) := (d.cont.measurable.div_const _).ennreal_ofReal
  have e : ∀ x, (ENNReal.ofReal (Real.exp (-v (x ^ 2)) / Z)).toReal • f x = f x * Real.exp (-v (x ^ 2)) / Z := fun x => by
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]; ring
  constructor
  · rw [integrable_withDensity_iff_integrable_smul' meas (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    simp only [e]; exact hf.div_const _
  · rw [integral_withDensity_eq_integral_toReal_smul meas (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    simp only [e]; rw [integral_div]

/-- **Densities.** If `v w - q * w ^ 2` is a convex function of `w = s ^ 2 ≥ 0`, then the atom with the density `exp (-v (s ^ 2))` is narrower
than the `φ ^ 4` laws of strength `q`. -/
theorem density_atom : Atom (densityLaw v) ∧ Narrower (densityLaw v) q := by
  obtain ⟨d, I⟩ := dens_v hv hq hc
  obtain ⟨Z0, T⟩ := density_facts hv hq hc
  have i1 : Integrable fun s => (1 : ℝ) * Real.exp (-v (s ^ 2)) := by simpa using I 0
  have meas : Measurable fun s => ENNReal.ofReal (Real.exp (-v (s ^ 2)) / ∫ t, Real.exp (-v (t ^ 2))) := (d.cont.measurable.div_const _).ennreal_ofReal
  refine ⟨⟨⟨?_⟩, ?_, fun s => (T _ (I s)).1, ?_⟩, ?_⟩
  · simp only [one_mul] at i1
    unfold densityLaw
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (i1.div_const _) (Eventually.of_forall fun x => by positivity), integral_div, div_self Z0.ne', ENNReal.ofReal_one]
  · unfold densityLaw
    have m : MeasurePreserving (fun x : ℝ => -x) volume volume := Measure.measurePreserving_neg volume
    refine Measure.ext fun u hu => ?_
    rw [Measure.map_apply measurable_neg hu, withDensity_apply _ (measurable_neg hu), withDensity_apply _ hu]
    rw [← m.setLIntegral_comp_preimage hu meas]
    refine setLIntegral_congr_fun (measurable_neg hu) fun x _ => ?_
    simp only [neg_sq]
  · have := (T (fun s => s ^ 2) (by have := d.int_mo 1; simpa using this)).2
    rw [this]; exact div_pos (by have := d.mo_pos 1; unfold mo at this; simpa using this) Z0
  · intro p
    have s := ((hump_of_convex (ρ := fun s => Real.exp (-v (s ^ 2))) hc (fun _ => rfl) p).smooth d (ex_dens hq p))
    have t := (G.HumpOn_scale (inv_pos.2 Z0) (show (0 : ℝ) < 1 by norm_num)).2 s
    simp only [one_mul] at t
    have e : ∀ t : ℝ, ∫ s, Real.cosh (t * s) ∂densityLaw v = (∫ t, Real.exp (-v (t ^ 2)))⁻¹ * ∫ s, Real.cosh (t * s) * Real.exp (-v (s ^ 2)) := fun t => by
      rw [(T _ (d.int t)).2, div_eq_inv_mul]
    intro x y z x0 xy yz C c1 c3
    rw [e] at c1 c3 ⊢
    exact t x0 xy yz C c1 c3

end

/-! ### Moments -/

/-- a quotient that never rises again once it has fallen -/
theorem hump_of_steps {A B : ℕ → ℝ} (B0 : ∀ l, 0 < B l)
    (h : ∀ l, A (l + 1) * B l ≤ A l * B (l + 1) → A (l + 2) * B (l + 1) ≤ A (l + 1) * B (l + 2)) : Hump A B := by
  intro i j k ij jk C c1 c3
  by_contra! hj
  -- somewhere between i and j the quotient falls
  have ex : ∃ l, i ≤ l ∧ l < j ∧ A (l + 1) * B l ≤ A l * B (l + 1) := by
    by_contra! hn
    have up : ∀ d, i + d ≤ j → C * B (i + d) ≤ A (i + d) := by
      intro d; induction d with
      | zero => exact fun _ => c1
      | succ d ih =>
        intro hd
        have t := hn (i + d) (by omega) (by omega)
        have t' := ih (by omega)
        have b0 := B0 (i + d); have b1 := B0 (i + d + 1)
        change C * B (i + d + 1) ≤ A (i + d + 1)
        by_contra! hc
        have := mul_lt_mul_of_pos_right hc b0
        have := mul_le_mul_of_nonneg_right t' b1.le
        nlinarith
    have := up (j - i) (by omega)
    rw [show i + (j - i) = j by omega] at this; linarith
  obtain ⟨l, -, lj, hl⟩ := ex
  have dn : ∀ d, A (l + d + 1) * B (l + d) ≤ A (l + d) * B (l + d + 1) := by
    intro d; induction d with
    | zero => exact hl
    | succ d ih => exact h (l + d) ih
  have low : ∀ d, A (j + d) < C * B (j + d) := by
    intro d; induction d with
    | zero => exact hj
    | succ d ih =>
      have t := dn (j - l + d)
      rw [show l + (j - l + d) = j + d by omega] at t
      have b0 := B0 (j + d); have b1 := B0 (j + d + 1)
      change A (j + d + 1) < C * B (j + d + 1)
      by_contra! hc
      have := mul_lt_mul_of_pos_right ih b1
      have := mul_le_mul_of_nonneg_right hc b0.le
      nlinarith
  have := low (k - j)
  rw [show j + (k - j) = k by omega] at this; linarith

/-- the criterion for the moments `A l` of the squares -/
theorem hump_moments {A : ℕ → ℝ} (A0 : ∀ l, 0 < A l) {q : ℝ} (hq : 0 < q)
    (crit : ∀ l : ℕ, 8 * q * (A (l + 1) / A l) / (2 * l + 1) ≤ (2 * l + 3) * (A (l + 1) / A (l + 2)) - (2 * l + 1) * (A l / A (l + 1))) (p : ℝ) :
    Hump A (mo (ex p q)) := by
  have B0 := mo_pos hq p
  set B := mo (ex p q) with hB
  refine hump_of_steps B0 fun l hl => ?_
  by_contra! hc
  have a0 := A0 l; have a1 := A0 (l + 1); have a2 := A0 (l + 2)
  have b0 := B0 l; have b1 := B0 (l + 1); have b2 := B0 (l + 2); have b3 := B0 (l + 3)
  have n0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  -- the quotients of neighbours
  have p1 := parts hq p l
  have p2 := parts hq p (l + 1)
  change (2 * ((l : ℕ) : ℝ) + 1) * B l = 2 * p * B (l + 1) + 4 * q * B (l + 2) at p1
  have p2 : (2 * (l : ℝ) + 3) * B (l + 1) = 2 * p * B (l + 2) + 4 * q * B (l + 3) := by
    have : (2 * ((l + 1 : ℕ) : ℝ) + 1) * B (l + 1) = 2 * p * B (l + 2) + 4 * q * B (l + 3) := p2
    rw [← this]; push_cast; ring
  -- x = B (l+1) / B l and so on
  set x := B (l + 1) / B l with hx
  set y := B (l + 2) / B (l + 1) with hy
  set z := B (l + 3) / B (l + 2) with hz
  set X := A (l + 1) / A l with hX
  set Y := A (l + 2) / A (l + 1) with hY
  have x0 : 0 < x := div_pos b1 b0
  have y0 : 0 < y := div_pos b2 b1
  have z0 : 0 < z := div_pos b3 b2
  have X0 : 0 < X := div_pos a1 a0
  have Y0 : 0 < Y := div_pos a2 a1
  have e1 : (2 * (l : ℝ) + 1) * x⁻¹ = 2 * p + 4 * q * y := by
    rw [hx, hy, inv_div]; field_simp; linarith
  have e2 : (2 * (l : ℝ) + 3) * y⁻¹ = 2 * p + 4 * q * z := by
    rw [hy, hz, inv_div]; field_simp; linarith
  have s2 := schwarz hq p (l + 1)
  have yz : y ≤ z := by rw [hy, hz, div_le_div_iff₀ b1 b2, ← sq, mul_comm]; exact s2
  have h1 : X ≤ x := by rw [hX, hx, div_le_div_iff₀ a0 b0]; linarith
  have h2 : y < Y := by rw [hY, hy, div_lt_div_iff₀ b1 a1]; linarith
  have c := crit l
  have c1 : A (l + 1) / A (l + 2) = Y⁻¹ := by rw [hY, inv_div]
  have c2 : A l / A (l + 1) = X⁻¹ := by rw [hX, inv_div]
  rw [c1, c2, ← hX] at c
  have i1 : x⁻¹ ≤ X⁻¹ := inv_anti₀ X0 h1
  have i2 : Y⁻¹ < y⁻¹ := inv_strictAnti₀ y0 h2
  have m1 : (2 * (l : ℝ) + 1) * x⁻¹ ≤ (2 * l + 1) * X⁻¹ := mul_le_mul_of_nonneg_left i1 (by positivity)
  have m2 : (2 * (l : ℝ) + 3) * Y⁻¹ < (2 * l + 3) * y⁻¹ := mul_lt_mul_of_pos_left i2 (by positivity)
  have big : 8 * q * X / (2 * l + 1) < 4 * q * (z - y) := by linarith
  -- but the ratios of the φ ^ 4 law grow slowly
  have b4 := B0 (l + 4)
  have p3 : (2 * (l : ℝ) + 5) * B (l + 2) = 2 * p * B (l + 3) + 4 * q * B (l + 4) := by
    have : (2 * ((l + 2 : ℕ) : ℝ) + 1) * B (l + 2) = 2 * p * B (l + 3) + 4 * q * B (l + 4) := parts hq p (l + 2)
    rw [← this]; push_cast; ring
  set u := B (l + 4) / B (l + 3) with hu
  have e3 : (2 * (l : ℝ) + 5) * z⁻¹ = 2 * p + 4 * q * u := by
    rw [hz, hu, inv_div]; field_simp; linarith
  have s3 := schwarz hq p (l + 2)
  have zu : z ≤ u := by rw [hz, hu, div_le_div_iff₀ b2 b3, ← sq, mul_comm]; exact s3
  have g1 : (2 * (l : ℝ) + 3) * y⁻¹ ≤ (2 * l + 5) * z⁻¹ := by rw [e2, e3]; nlinarith
  have g2 : (2 * (l : ℝ) + 3) * z ≤ (2 * l + 5) * y := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ y0 z0] at g1; exact g1
  have g3 : z - y ≤ 2 * y / (2 * l + 3) := by rw [le_div_iff₀ (by positivity)]; linarith
  have g4 : (2 * (l : ℝ) + 1) * X⁻¹ < (2 * l + 3) * Y⁻¹ := by
    have : 0 < 8 * q * X / (2 * l + 1) := by positivity
    linarith
  have g5 : Y / (2 * l + 3) < X / (2 * l + 1) := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_lt_div_iff₀ X0 Y0] at g4
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  have g6 : y / (2 * l + 3) < Y / (2 * l + 3) := div_lt_div_of_pos_right h2 (by positivity)
  have g7 : z - y < 2 * (X / (2 * l + 1)) := by rw [mul_div_assoc] at g3; linarith
  have g8 : 4 * q * (z - y) < 8 * q * X / (2 * l + 1) := by
    calc 4 * q * (z - y) < 4 * q * (2 * (X / (2 * l + 1))) := mul_lt_mul_of_pos_left g7 (by positivity)
      _ = _ := by ring
  linarith

/-- **Moments.** With `R l`, the quotient of the mean values of `s ^ (2 l + 2)` and `s ^ (2 l)`: if `(2 l + 3) / R (l + 1) - (2 l + 1) / R l`
is at least `8 q R l / (2 l + 1)` for all `l`, then the atom is narrower than the `φ ^ 4` laws of strength `q`. -/
theorem moments_atom {μ : Measure ℝ} (at' : Atom μ) (M0 : ∀ l : ℕ, 0 < ∫ x, (x ^ 2) ^ l ∂μ) {q : ℝ} (hq : 0 < q)
    (crit : ∀ l : ℕ, 8 * q * ((∫ x, (x ^ 2) ^ (l + 1) ∂μ) / ∫ x, (x ^ 2) ^ l ∂μ) / (2 * l + 1)
      ≤ (2 * l + 3) * ((∫ x, (x ^ 2) ^ (l + 1) ∂μ) / ∫ x, (x ^ 2) ^ (l + 2) ∂μ) - (2 * l + 1) * ((∫ x, (x ^ 2) ^ l ∂μ) / ∫ x, (x ^ 2) ^ (l + 1) ∂μ)) :
    Narrower μ q := by
  intro p
  exact (hump_moments M0 hq crit p).series (w := fun l => 1 / (2 * l)!) (fun l => by positivity) (fun t _ => cosh_series at' t)
    (fun t _ => (ex_dens hq p).series t)

end Gibbs

/-! ### Finite lists -/

namespace GT
open Dyson.Ord Dyson.Phi

/-- the sums of the powers of the squares -/
noncomputable def pows {m : ℕ} (a : Fin m → ℝ) (l : ℕ) : ℝ := ∑ i, (a i ^ 2) ^ l

theorem pows_pos {m : ℕ} {a : Fin m → ℝ} (hne : ∃ i, a i ≠ 0) (l : ℕ) : 0 < pows a l := by
  obtain ⟨i, hi⟩ := hne
  exact sum_pos' (fun j _ => by positivity) ⟨i, mem_univ i, by positivity⟩

theorem pows_det {m : ℕ} (a : Fin m → ℝ) (l : ℕ) : 2 * (pows a l * pows a (l + 2) - pows a (l + 1) ^ 2)
    = ∑ i, ∑ j, (a i ^ 2 * a j ^ 2) ^ l * (a i ^ 2 - a j ^ 2) ^ 2 := by
  have e : ∀ i j : Fin m, (a i ^ 2 * a j ^ 2) ^ l * (a i ^ 2 - a j ^ 2) ^ 2
      = (a i ^ 2) ^ (l + 2) * (a j ^ 2) ^ l + (a i ^ 2) ^ l * (a j ^ 2) ^ (l + 2) - 2 * ((a i ^ 2) ^ (l + 1) * (a j ^ 2) ^ (l + 1)) := fun i j => by
    rw [mul_pow]; ring
  simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
  unfold pows; ring

/-- Finitely many spins: the strict inequalities of Turán's kind are enough. -/
theorem strength_of_list {m : ℕ} (a : Fin m → ℝ) (hne : ∃ i, a i ≠ 0)
    (turan : ∀ l : ℕ, (2 * l + 1) * (pows a l * pows a (l + 2)) < (2 * l + 3) * pows a (l + 1) ^ 2) :
    ∃ q > 0, ∀ l : ℕ, 8 * q * (pows a (l + 1) / pows a l) / (2 * l + 1)
      ≤ (2 * l + 3) * (pows a (l + 1) / pows a (l + 2)) - (2 * l + 1) * (pows a l / pows a (l + 1)) := by
  have P := fun l => pows_pos hne l
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun i => a i ^ 2) ⟨i₀, mem_univ i₀⟩
  set M := a j ^ 2 with hM
  have mx : ∀ i, a i ^ 2 ≤ M := fun i => hj i (mem_univ i)
  have M0 : 0 < M := lt_of_lt_of_le (by positivity) (mx i₀)
  -- the numbers in question
  set D : ℕ → ℝ := fun l => (2 * l + 3) * (pows a (l + 1) / pows a (l + 2)) - (2 * l + 1) * (pows a l / pows a (l + 1)) with hD
  have D0 : ∀ l, 0 < D l := fun l => by
    have p0 := P l; have p1 := P (l + 1); have p2 := P (l + 2)
    rw [hD]; simp only []
    rw [mul_div_assoc', mul_div_assoc', sub_pos, div_lt_div_iff₀ p1 p2]
    have := turan l; nlinarith
  have step : ∀ l, pows a (l + 1) ≤ M * pows a l := fun l => by
    unfold pows; rw [mul_sum]; refine sum_le_sum fun i _ => ?_
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_right (mx i) (by positivity)
  have top : ∀ l, M ^ l ≤ pows a l := fun l => single_le_sum (f := fun i => (a i ^ 2) ^ l) (fun i _ => by positivity) (mem_univ j)
  -- they are at least 1 / M for large l
  have small : Tendsto (fun l : ℕ => (2 * (l : ℝ) + 1) * (∑ i, ∑ k, (a i ^ 2 / M * (a k ^ 2 / M)) ^ l * (a i ^ 2 / M - a k ^ 2 / M) ^ 2)) atTop (𝓝 0) := by
    have e : (0 : ℝ) = ∑ i : Fin m, ∑ k : Fin m, 0 := by simp
    simp only [mul_sum]
    rw [e]; refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ => ?_
    set x := a i ^ 2 / M; set y := a k ^ 2 / M
    have x1 : x ≤ 1 := (div_le_one M0).2 (mx i)
    have y1 : y ≤ 1 := (div_le_one M0).2 (mx k)
    have x0 : 0 ≤ x := by positivity
    have y0 : 0 ≤ y := by positivity
    by_cases h : x = y
    · rw [h]; simp
    · have xy : x * y < 1 := by
        rcases lt_or_eq_of_le x1 with h1 | h1
        · nlinarith
        · rcases lt_or_eq_of_le y1 with h2 | h2
          · nlinarith
          · exact absurd (h1.trans h2.symm) h
      have t1 := tendsto_self_mul_const_pow_of_lt_one (mul_nonneg x0 y0) xy
      have t2 := tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg x0 y0) xy
      have := ((t1.const_mul 2).add t2).mul_const ((x - y) ^ 2)
      simp only [mul_zero, zero_add, zero_mul] at this
      refine this.congr fun l => ?_; ring
  have late : ∀ᶠ l in atTop, 1 / M ≤ D l := by
    filter_upwards [small.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with l hl
    have p0 := P l; have p1 := P (l + 1); have p2 := P (l + 2)
    have e : ∑ i, ∑ k, (a i ^ 2 / M * (a k ^ 2 / M)) ^ l * (a i ^ 2 / M - a k ^ 2 / M) ^ 2
        = 2 * (pows a l * pows a (l + 2) - pows a (l + 1) ^ 2) / (M ^ (l + 1) * M ^ (l + 1)) := by
      rw [pows_det, sum_div]; refine sum_congr rfl fun i _ => ?_
      rw [sum_div]; refine sum_congr rfl fun k _ => ?_
      rw [← sub_div, div_mul_div_comm, div_pow, div_pow, mul_pow M M]; field_simp; ring
    rw [e] at hl
    have c1 := top (l + 1); have c2 := step (l + 1)
    have mp : 0 < M ^ (l + 1) := by positivity
    have n0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    set d := pows a l * pows a (l + 2) - pows a (l + 1) ^ 2 with hd
    have hl' : (2 * (l : ℝ) + 1) * (2 * d) ≤ M ^ (l + 1) * M ^ (l + 1) := by
      rw [mul_div_assoc', div_le_one (by positivity)] at hl; exact hl
    have b : M ^ (l + 1) * M ^ (l + 1) ≤ pows a (l + 1) * pows a (l + 1) := mul_le_mul c1 c1 mp.le p1.le
    have eD : D l = (2 * pows a (l + 1) ^ 2 - (2 * l + 1) * d) / (pows a (l + 1) * pows a (l + 2)) := by
      rw [hD, hd]; simp only []; field_simp; ring
    rw [eD, div_le_div_iff₀ M0 (by positivity), one_mul]
    have c3 : pows a (l + 1) * pows a (l + 2) ≤ pows a (l + 1) * (M * pows a (l + 1)) := mul_le_mul_of_nonneg_left c2 p1.le
    nlinarith
  obtain ⟨L, hL⟩ := late.exists_forall_of_atTop
  have fin : ∀ n : ℕ, ∃ c > 0, ∀ l < n, c ≤ D l := by
    intro n; induction n with
    | zero => exact ⟨1, one_pos, fun l hl => absurd hl (Nat.not_lt_zero l)⟩
    | succ n ih =>
      obtain ⟨c, c0, hc⟩ := ih
      refine ⟨min c (D n), lt_min c0 (D0 n), fun l hl => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h | rfl
      · exact (min_le_left _ _).trans (hc l h)
      · exact min_le_right _ _
  obtain ⟨c, c0, hc⟩ := fin (L + 1)
  set e := min c (1 / M) with he
  have e0 : 0 < e := lt_min c0 (by positivity)
  refine ⟨e / (8 * M), by positivity, fun l => ?_⟩
  have low : e ≤ D l := by
    rcases Nat.lt_or_ge l (L + 1) with h | h
    · exact (min_le_left _ _).trans (hc l h)
    · exact (min_le_right _ _).trans (hL l (by omega))
  refine le_trans ?_ low
  have r : pows a (l + 1) / pows a l ≤ M := (div_le_iff₀ (P l)).2 (step l)
  have r0 : 0 ≤ pows a (l + 1) / pows a l := (div_pos (P _) (P _)).le
  have n0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  rw [div_le_iff₀ (by positivity)]
  have : 8 * (e / (8 * M)) * (pows a (l + 1) / pows a l) = e * (pows a (l + 1) / pows a l / M) := by field_simp
  rw [this]
  have : pows a (l + 1) / pows a l / M ≤ 1 := (div_le_one M0).2 r
  nlinarith

end GT
end Dyson

end

/-! ## 76. THE THEOREMS -/

section

open Finset Filter Topology MeasureTheory
open scoped BigOperators Nat

namespace Dyson

/-! ### The limit law and the exponent belong to one magnet only -/

theorem exponent_le {C₁ C₂ t₀ γ γ' : ℝ} (c1 : 0 < C₁) (c2 : 0 < C₂) (t0 : 0 < t₀) (h : ∀ t, 0 < t → t < t₀ → C₁ * t ^ (-γ) ≤ C₂ * t ^ (-γ')) : γ ≤ γ' := by
  by_contra! hc
  have d : 0 < γ - γ' := by linarith
  set x := (C₁ / (2 * C₂)) ^ (1 / (γ - γ')) with hx
  have x0 : 0 < x := Real.rpow_pos_of_pos (by positivity) _
  set t := min (t₀ / 2) x with ht
  have tp : 0 < t := lt_min (by linarith) x0
  have t1 : t < t₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have a := h t tp t1
  have b : t ^ (γ - γ') ≤ C₁ / (2 * C₂) := by
    refine (Real.rpow_le_rpow tp.le (min_le_right _ _) d.le).trans (le_of_eq ?_)
    rw [hx, ← Real.rpow_mul (by positivity), one_div_mul_cancel d.ne', Real.rpow_one]
  have e : t ^ (-γ') = t ^ (-γ) * t ^ (γ - γ') := by rw [← Real.rpow_add tp]; congr 1; ring
  have p : 0 < t ^ (-γ) := Real.rpow_pos_of_pos tp _
  rw [e] at a
  have a' : C₁ ≤ C₂ * t ^ (γ - γ') := by
    refine le_of_mul_le_mul_right (a := t ^ (-γ)) ?_ p
    linarith
  have := mul_le_mul_of_nonneg_left b c2.le
  have e2 : C₂ * (C₁ / (2 * C₂)) = C₁ / 2 := by field_simp
  linarith

theorem transition_unique {κ : ℝ} {k : ℕ} {a : Fin k → ℝ} {W W' : ℕ → ℝ} {γ γ' β β' : ℝ} (hβ : 0 < β) (hβ' : 0 < β') (T : Transition κ a W γ β)
    (T' : Transition κ a W' γ' β') : W = W' ∧ γ = γ' := by
  have eq : ∀ {W W' : ℕ → ℝ} {γ γ' β β' : ℝ}, 0 < β → Transition κ a W γ β → Transition κ a W' γ' β' → ¬ β < β' := by
    intro W W' γ γ' β β' hb t t' lt
    obtain ⟨χ, hχ⟩ := (t'.2.1 β hb lt).1
    exact not_tendsto_nhds_of_tendsto_atTop t.2.2.1.1 χ hχ
  have e : β = β' := le_antisymm (not_lt.1 (eq hβ' T' T)) (not_lt.1 (eq hβ T T'))
  subst e
  refine ⟨funext fun l => tendsto_nhds_unique (T.1.1 l) (T'.1.1 l), ?_⟩
  have le : ∀ {W W' : ℕ → ℝ} {γ γ' : ℝ}, Transition κ a W γ β → Transition κ a W' γ' β → γ ≤ γ' := by
    intro W W' γ γ' t t'
    obtain ⟨C₁, C₂, t₀, c1, c2, c3, c4, h⟩ := t.2.2.2.2
    obtain ⟨D₁, D₂, s₀, d1, d2, d3, d4, h'⟩ := t'.2.2.2.2
    refine exponent_le (t₀ := min t₀ s₀) c1 d2 (lt_min c3 d3) fun t tp ht => ?_
    obtain ⟨⟨χ, x1, x2, -⟩, -⟩ := h t tp (ht.trans_le (min_le_left _ _))
    obtain ⟨⟨χ', y1, -, y3⟩, -⟩ := h' t tp (ht.trans_le (min_le_right _ _))
    rw [tendsto_nhds_unique x1 y1] at x2
    exact x2.trans y3
  exact le_antisymm (le T T') (le T' T)

/-- **One critical behaviour.** Dyson's hierarchical magnet in dimension three: a block of `2 ^ k` atoms with the total spin `s`
lowers the energy by `κ ^ k / 2 * s ^ 2`, with `κ = 2 ^ (-5 / 3)`. There is one limit law `W`, which is no Gaussian law, and one exponent `γ`,
such that every magnet of the following two classes has a phase transition with this `W` and this `γ`.

1. The spin of an atom is any random number with a symmetric law `μ` that is narrower than the `φ ^ 4` laws of some strength `q > 0`.

2. The spins of an atom are finitely many real numbers `a 0, …, a (m - 1)`, not all zero, that contain with every number its negative, and
* the sums `M l` of the powers `a i ^ (2 l)` satisfy `(2 l + 1) M l M (l + 2) < (2 l + 3) M (l + 1) ^ 2` for all `l`, or
* the largest square is at most three times the mean square, or
* all spins that are not zero have the same size, and at least one spin in eleven is not zero. -/
theorem one_critical_behaviour (κ : ℝ) (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) :
    ∃ (W : ℕ → ℝ) (γ : ℝ), (0.716 < W 1 ∧ W 1 < 0.719 ∧ 2.49 * W 1 ^ 2 < W 2 ∧ W 2 < 2.51 * W 1 ^ 2)
      ∧ (1.299140729 < γ ∧ γ < 1.299140731)
      ∧ (∀ μ : Measure ℝ, Atom μ → (∃ q > 0, Narrower μ q) →
          ∃ βc > 0, βc * (∫ s, s ^ 2 ∂μ) < 1.1791 ∧ PhaseTransition κ μ W γ βc)
      ∧ ∀ (m : ℕ) (a : Fin m → ℝ), (∃ τ : Fin m ≃ Fin m, ∀ i, a (τ i) = -a i) → (∃ i, a i ≠ 0) →
          ((∀ l : ℕ, (2 * l + 1) * ((∑ i, (a i ^ 2) ^ l) * ∑ i, (a i ^ 2) ^ (l + 2)) < (2 * l + 3) * (∑ i, (a i ^ 2) ^ (l + 1)) ^ 2)
            ∨ (∀ j, m * a j ^ 2 ≤ 3 * ∑ i, a i ^ 2) ∨ ∃ A, (∀ i, a i = 0 ∨ a i ^ 2 = A) ∧ m * A ≤ 11 * ∑ i, a i ^ 2) →
          ∃ βc > 0, Transition κ a W γ βc := by
  have kf : Fact (0 < κ ∧ κ ^ 3 = 1 / 32) := ⟨h0, h⟩
  obtain ⟨W, γ, hW, hγ, ⟨βI, hI, TI⟩, all⟩ := GT.all_magnets h0 h
  refine ⟨W, γ, hW, hγ, fun μ at' ⟨q, hq, nar⟩ => ?_, fun m a hτ hne hcl => ?_⟩
  · obtain ⟨a, ha⟩ := Gibbs.exists_law at'
    obtain ⟨βc, hβ, T, b⟩ := all a q hq (Gibbs.narrow_of at' ha nar)
    refine ⟨βc, hβ, ?_, Gibbs.transition_of at' ha hβ T⟩
    rw [ha 1] at b; simpa using b
  · rcases hcl with turan | hcl
    · obtain ⟨τ, ht⟩ := hτ
      have hm : 0 < m := by obtain ⟨i, -⟩ := hne; exact i.pos
      have m0 : (0 : ℝ) < m := by exact_mod_cast hm
      obtain ⟨q, hq, crit⟩ := GT.strength_of_list a hne turan
      have P := GT.pows_pos hne
      let L := GT.ofList hm a τ ht hne
      have mL : ∀ l, L.m l = GT.pows a l / m := fun l => rfl
      have nar : GT.Narrow κ L 1 0 q := by
        intro p
        have H := Gibbs.hump_moments (A := fun l => L.m l) (fun l => by change 0 < L.m l; rw [mL]; exact div_pos (P l) m0) hq (fun l => by
          simp only [mL]
          have e : ∀ x y : ℝ, x / m / (y / m) = x / y := fun x y => div_div_div_cancel_right₀ m0.ne' x y
          rw [e, e, e]; exact crit l) p
        refine H.series (w := fun l => 1 / (2 * l)!) (fun l => by positivity) (fun t _ => ?_) (fun t _ => (Phi.ex_dens hq p).series t)
        refine (G.Pn_series (κ := κ) L 1 0 t).congr_fun fun l => ?_
        change _ = G.cw l * t ^ (2 * l) * ((|1| / 2) ^ l * L.m l / l !)
        rw [abs_one, div_pow, one_pow]; unfold G.cw; field_simp
      obtain ⟨βc, hβ, T, -⟩ := all L q hq nar
      exact ⟨βc, hβ, GT.transition_ofList hm a τ ht hne hβ T⟩
    · -- the class of the earlier theorem
      obtain ⟨W', γ', -, -, old⟩ := universality_class κ h0 h
      obtain ⟨β1, b1, -, -, T1⟩ := old 2 ![1, -1] ⟨Num.rev 2, Dyson.Ord.ising_flip⟩ GT.ising_ne (Or.inl fun j => by
        fin_cases j <;> simp [Fin.sum_univ_two] <;> norm_num)
      have T2 : Transition κ ![1, -1] W γ βI := GT.transition_ofList (by norm_num) ![1, -1] (Num.rev 2) Dyson.Ord.ising_flip GT.ising_ne hI TI
      obtain ⟨e1, e2⟩ := transition_unique hI b1 T2 T1
      rw [e1, e2]
      obtain ⟨β, b, -, -, T⟩ := old m a hτ hne hcl
      exact ⟨β, b, T⟩

/-- **Densities.** The spin has the density `exp (-v (s ^ 2))`, divided by its integral, where `v w - q * w ^ 2` is convex for `w ≥ 0`
with some `q > 0`. -/
theorem densities (κ : ℝ) (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) :
    ∃ (W : ℕ → ℝ) (γ : ℝ), (0.716 < W 1 ∧ W 1 < 0.719 ∧ 2.49 * W 1 ^ 2 < W 2 ∧ W 2 < 2.51 * W 1 ^ 2)
      ∧ (1.299140729 < γ ∧ γ < 1.299140731)
      ∧ (∃ β > 0, Transition κ ![1, -1] W γ β)
      ∧ ∀ v : ℝ → ℝ, Continuous v → (∃ q > 0, ConvexOn ℝ (Set.Ici 0) fun w => v w - q * w ^ 2) →
          ∃ βc > 0, PhaseTransition κ (densityLaw v) W γ βc := by
  obtain ⟨W, γ, hW, hγ, all, lists⟩ := one_critical_behaviour κ h0 h
  refine ⟨W, γ, hW, hγ, ?_, fun v hv ⟨q, hq, hc⟩ => ?_⟩
  · exact lists 2 ![1, -1] ⟨Num.rev 2, Dyson.Ord.ising_flip⟩ GT.ising_ne (Or.inr (Or.inl fun j => by
        fin_cases j <;> simp [Fin.sum_univ_two] <;> norm_num))
  · obtain ⟨a, n⟩ := Gibbs.density_atom hv hq hc
    obtain ⟨βc, hβ, -, T⟩ := all _ a ⟨q, hq, n⟩
    exact ⟨βc, hβ, T⟩

/-- **All `φ ^ 4` magnets.** The spin of an atom is any real number, with the density `exp (-(r * s ^ 2 + g * s ^ 4))`, divided by its
integral. For every real `r` and every `g > 0`, however small or large, there is a phase transition, always with the same limit law and
the same exponent, and these are also the ones of the magnet with the spins 1, -1. -/
theorem phi_four (κ : ℝ) (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) :
    ∃ (W : ℕ → ℝ) (γ : ℝ), (0.716 < W 1 ∧ W 1 < 0.719 ∧ 2.49 * W 1 ^ 2 < W 2 ∧ W 2 < 2.51 * W 1 ^ 2)
      ∧ (1.299140729 < γ ∧ γ < 1.299140731)
      ∧ (∃ β > 0, Transition κ ![1, -1] W γ β)
      ∧ ∀ r g : ℝ, 0 < g → ∃ βc > 0, PhaseTransition κ (densityLaw fun w => r * w + g * w ^ 2) W γ βc := by
  obtain ⟨W, γ, hW, hγ, one, all⟩ := densities κ h0 h
  refine ⟨W, γ, hW, hγ, one, fun r g hg => all _ (by fun_prop) ⟨g, hg, ?_⟩⟩
  refine ⟨convex_Ici 0, fun x _ y _ a b _ _ _ => le_of_eq ?_⟩
  simp only [smul_eq_mul]; ring

end Dyson

end

#print axioms Dyson.one_critical_behaviour
#print axioms Dyson.densities
#print axioms Dyson.phi_four
