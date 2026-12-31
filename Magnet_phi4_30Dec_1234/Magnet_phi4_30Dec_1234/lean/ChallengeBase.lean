import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Notation
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# One critical behaviour for all φ⁴ magnets: the definitions for atoms with finitely many spins

Dang Van Viet, Dresden, Germany, 29 December 2026, 23:30

They are the first section of `ManyMagnets.lean`, unchanged. `Challenge.lean` continues with the definitions for atoms with any law and the
statements of the theorems.
-/

/-! ## Definitions

First part: atoms with finitely many spins. These definitions are the ones of `ManyMagnets.lean`. -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson

/-- The states of a magnet with `2 ^ n` atoms: two magnets with half as many atoms, side by side.
Every single atom has the states `ι`. -/
def Conf (ι : Type) : ℕ → Type
  | 0 => ι
  | n + 1 => Conf ι n × Conf ι n

instance instConf {ι : Type} [Fintype ι] : (n : ℕ) → Fintype (Conf ι n)
  | 0 => inferInstanceAs (Fintype ι)
  | n + 1 => @instFintypeProd _ _ (instConf n) (instConf n)

variable {ι : Type}

/-- The total spin; one atom in the state `i` has the spin `a i`. -/
def spin (a : ι → ℝ) : (n : ℕ) → Conf ι n → ℝ
  | 0 => a
  | n + 1 => fun x => spin a n x.1 + spin a n x.2

/-- Minus the energy: every block of `2 ^ k` atoms contributes `κ ^ k / 2` times the square of its spin. -/
noncomputable def bond (κ : ℝ) (a : ι → ℝ) : (n : ℕ) → Conf ι n → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun x => bond κ a n x.1 + bond κ a n x.2 + κ ^ (n + 1) / 2 * (spin a (n + 1) x) ^ 2

/-- Mean value of `f` at the inverse temperature `β`. -/
noncomputable def mean [Fintype ι] (κ : ℝ) (a : ι → ℝ) (β : ℝ) (n : ℕ) (f : Conf ι n → ℝ) : ℝ :=
  (∑ x, Real.exp (β * bond κ a n x) * f x) / ∑ x, Real.exp (β * bond κ a n x)

/-- At the inverse temperature `β` the total spin `S` of `2 ^ n` atoms, measured in its natural scale, has a
limit for `n → ∞`: all mean values of `(β κ ^ n S²) ^ l` converge, to the numbers `W l`. -/
def HasLimit (κ : ℝ) {k : ℕ} (a : Fin k → ℝ) (β : ℝ) (W : ℕ → ℝ) : Prop :=
  ∀ l, Tendsto (fun n => mean κ a β n fun x => (β * κ ^ n * spin a n x ^ 2) ^ l) atTop (𝓝 (W l))

/-- `χ` is the susceptibility: the limit of the mean square of the total spin, divided by the number of atoms. -/
def Susceptibility (κ : ℝ) {k : ℕ} (a : Fin k → ℝ) (β χ : ℝ) : Prop :=
  Tendsto (fun n => mean κ a β n (fun x => spin a n x ^ 2) / 2 ^ n) atTop (𝓝 χ)

/-- `M` is the magnetization: the mean square of the spin per atom tends to `M ^ 2`. -/
def Magnetization (κ : ℝ) {k : ℕ} (a : Fin k → ℝ) (β M : ℝ) : Prop :=
  0 ≤ M ∧ Tendsto (fun n => mean κ a β n (fun x => (spin a n x / 2 ^ n) ^ 2)) atTop (𝓝 (M ^ 2))

/-- **The power laws** at the inverse temperature `βc`: at the distance `t` the susceptibility on the warm side is proportional
to `t ^ (-γ)`, and the magnetization on the cold side is proportional to `t ^ (γ / 4)`, up to factors between `C₁` and `C₂`. -/
def PowerLaws (κ : ℝ) {k : ℕ} (a : Fin k → ℝ) (βc γ : ℝ) : Prop :=
  ∃ C₁ C₂ t₀ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < t₀ ∧ t₀ < βc ∧ ∀ t, 0 < t → t < t₀ →
    (∃ χ, Susceptibility κ a (βc - t) χ ∧ C₁ * t ^ (-γ) ≤ χ ∧ χ ≤ C₂ * t ^ (-γ))
    ∧ ∃ M, Magnetization κ a (βc + t) M ∧ C₁ * t ^ (γ / 4) ≤ M ∧ M ≤ C₂ * t ^ (γ / 4)

/-- **A phase transition** at the inverse temperature `βc`, with the limit law `W` and the exponent `γ`:
* `βc` is the only inverse temperature at which the total spin has the limit `W`;
* above the critical temperature (`β < βc`) the susceptibility is finite, and there is no magnetization;
* at the critical temperature the susceptibility is infinite, and there is no magnetization;
* below it (`β > βc`) there is a magnetization;
* close to the critical temperature both follow the power laws with the exponents `-γ` and `γ / 4`. -/
def Transition (κ : ℝ) {k : ℕ} (a : Fin k → ℝ) (W : ℕ → ℝ) (γ βc : ℝ) : Prop :=
  (HasLimit κ a βc W ∧ ∀ β > 0, HasLimit κ a β W → β = βc)
  ∧ (∀ β, 0 < β → β < βc → (∃ χ, Susceptibility κ a β χ) ∧ Magnetization κ a β 0)
  ∧ (Tendsto (fun n => mean κ a βc n (fun x => spin a n x ^ 2) / 2 ^ n) atTop atTop ∧ Magnetization κ a βc 0)
  ∧ (∀ β > βc, ∃ M > 0, Magnetization κ a β M)
  ∧ PowerLaws κ a βc γ

end Dyson

end
