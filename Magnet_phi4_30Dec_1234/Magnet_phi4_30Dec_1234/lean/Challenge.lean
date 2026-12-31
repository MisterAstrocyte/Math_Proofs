import ChallengeBase
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Convex.Function

/-!
# One critical behaviour for all φ⁴ magnets: the statements

Dang Van Viet, Dresden, Germany, 29 December 2026, 23:30

This file contains only definitions and the theorems, without proofs (`sorry`). The proofs are in `AllMagnets.lean`, which begins with the same
definitions and continues `ManyMagnets.lean`. The definitions for finite lists of spins are in `ChallengeBase.lean`.
-/

/-! ## Definitions: atoms with any law. The mean values are integrals. -/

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

/-! ## The theorems -/

section

open Finset Filter Topology MeasureTheory
open scoped BigOperators Nat

namespace Dyson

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
  sorry

/-- **Densities.** The spin has the density `exp (-v (s ^ 2))`, divided by its integral, where `v w - q * w ^ 2` is convex for `w ≥ 0`
with some `q > 0`. -/
theorem densities (κ : ℝ) (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) :
    ∃ (W : ℕ → ℝ) (γ : ℝ), (0.716 < W 1 ∧ W 1 < 0.719 ∧ 2.49 * W 1 ^ 2 < W 2 ∧ W 2 < 2.51 * W 1 ^ 2)
      ∧ (1.299140729 < γ ∧ γ < 1.299140731)
      ∧ (∃ β > 0, Transition κ ![1, -1] W γ β)
      ∧ ∀ v : ℝ → ℝ, Continuous v → (∃ q > 0, ConvexOn ℝ (Set.Ici 0) fun w => v w - q * w ^ 2) →
          ∃ βc > 0, PhaseTransition κ (densityLaw v) W γ βc := by
  sorry

/-- **All `φ ^ 4` magnets.** The spin of an atom is any real number, with the density `exp (-(r * s ^ 2 + g * s ^ 4))`, divided by its
integral. For every real `r` and every `g > 0`, however small or large, there is a phase transition, always with the same limit law and
the same exponent, and these are also the ones of the magnet with the spins 1, -1. -/
theorem phi_four (κ : ℝ) (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) :
    ∃ (W : ℕ → ℝ) (γ : ℝ), (0.716 < W 1 ∧ W 1 < 0.719 ∧ 2.49 * W 1 ^ 2 < W 2 ∧ W 2 < 2.51 * W 1 ^ 2)
      ∧ (1.299140729 < γ ∧ γ < 1.299140731)
      ∧ (∃ β > 0, Transition κ ![1, -1] W γ β)
      ∧ ∀ r g : ℝ, 0 < g → ∃ βc > 0, PhaseTransition κ (densityLaw fun w => r * w + g * w ^ 2) W γ βc := by
  sorry

end Dyson

end
