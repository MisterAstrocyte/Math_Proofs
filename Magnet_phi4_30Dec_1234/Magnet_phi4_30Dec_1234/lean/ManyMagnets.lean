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
import Lean
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Universality for a whole class of magnets: Dyson's hierarchical magnet in dimension three

Viet Dang, Dresden, Germany, 28 December 2026, 21:15

The magnet. `2 ^ n` atoms, each with one of finitely many spins. Two neighbouring atoms form a block, two neighbouring
blocks of two form a block of four, and so on. A block of `2 ^ k` atoms with the total spin `s` lowers the energy by
`κ ^ k / 2 * s ^ 2`, with `κ = 2 ^ (-5 / 3)`; written without roots: `κ > 0` and `κ ^ 3 = 1 / 32`. With this number the
magnet behaves like one in three dimensions (Dyson 1969). `β` is one divided by the temperature.

What is proved (at the end of the file).
* `Dyson.universality_class`: the spins `a 0, …, a (m - 1)` of one atom may be ANY real numbers, not all zero, that contain with every
  number its negative (numbers may occur more than once), if the largest square is at most three times the mean square. Every such
  magnet has exactly one `β` at which its total spin has a certain limit law; this is the critical point of a phase transition; the
  limit law `W`, which is not Gaussian, and the exponent `γ` of the susceptibility (`γ / 4` for the magnetization) are the same for
  all these magnets. The same is true if all spins that are not zero have the same size and at least one spin in eleven is not zero.
  The critical `β` lies between 1.179 divided by the largest square and 1.1791 divided by the mean square.
* `Dyson.every_spin`: in particular this holds for the Ising magnets of all spins 1/2, 1, 3/2, 2, …
* `Dyson.four_spins`: and for the magnets with the spins `1, x, -x, -1` for every real number `x`.

How. For two magnets consider the quotient of the functions `t ↦ ⟨cosh (t φ)⟩`, where `φ` is the total spin in its natural scale. One
doubling of the magnet squares these functions and takes a Gaussian mean. This keeps the shape of the quotient: if it rises
first and falls then, or if it never falls, the same is true after the doubling (sections 37 to 39). Every magnet of the class lies in this order
between two magnets, the one with the spins 1, -1 and the "wide" one with the spins 1, 0 (twenty times), -1. For these two it is known
from number 8 of this series and from a calculation with whole numbers of 256 binary digits (sections 40 to 44) that they reach
the region around the limit law. From this the same follows for every magnet between them (sections 45 to 50).

Sections 1 to 35 are taken from the file `Universality.lean` (Viet Dang, 28 December 2026, 07:30), where the same is proved for six
magnets. The definitions of the statements were moved to the top, five of the six calculations are left out because they are not
needed any more, and two theorems appear in section 36 in a more general form. The sections marked NEW are new.
No `sorry`, no `native_decide`, no axioms besides the three usual ones.
-/

/-! ## Definitions

Everything that the theorems at the end speak about. The file `Challenge.lean` repeats exactly this part. -/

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

/-! ## 1. The magnet -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson

variable {ι : Type}

theorem hasSum_exp (x : ℝ) : HasSum (fun n : ℕ => x ^ n / n !) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

/-- Positivity survives multiplication with an exponential. -/
theorem nonneg_exp {α : Type} (s : Finset α) (c X : α → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ r : ℕ, 0 ≤ ∑ x ∈ s, c x * X x ^ r) : 0 ≤ ∑ x ∈ s, c x * Real.exp (t * X x) := by
  have H : HasSum (fun r : ℕ => ∑ x ∈ s, c x * ((t * X x) ^ r / r !))
      (∑ x ∈ s, c x * Real.exp (t * X x)) :=
    hasSum_sum fun x _ => (hasSum_exp _).mul_left _
  refine H.nonneg fun r => ?_
  have e : ∑ x ∈ s, c x * ((t * X x) ^ r / r !) = t ^ r / r ! * ∑ x ∈ s, c x * X x ^ r := by
    rw [mul_sum]; refine sum_congr rfl fun x _ => ?_; rw [mul_pow]; ring
  rw [e]; have := h r; positivity

/-- the mirror image of a state -/
def flip (τ : ι ≃ ι) : (n : ℕ) → Conf ι n ≃ Conf ι n
  | 0 => τ
  | n + 1 => Equiv.prodCongr (flip τ n) (flip τ n)

theorem spin_flip (a : ι → ℝ) (τ : ι ≃ ι) (h : ∀ i, a (τ i) = -a i) :
    ∀ (n : ℕ) (x : Conf ι n), spin a n (flip τ n x) = -spin a n x
  | 0, x => h x
  | n + 1, x => by
      change spin a n (flip τ n x.1) + spin a n (flip τ n x.2) = -(spin a n x.1 + spin a n x.2)
      rw [spin_flip a τ h n, spin_flip a τ h n]; ring

theorem bond_flip (κ : ℝ) (a : ι → ℝ) (τ : ι ≃ ι) (h : ∀ i, a (τ i) = -a i) :
    ∀ (n : ℕ) (x : Conf ι n), bond κ a n (flip τ n x) = bond κ a n x
  | 0, _ => rfl
  | n + 1, x => by
      have e := spin_flip a τ h (n + 1) x
      change bond κ a n (flip τ n x.1) + bond κ a n (flip τ n x.2)
        + κ ^ (n + 1) / 2 * (spin a (n + 1) (flip τ (n + 1) x)) ^ 2 = _
      rw [bond_flip κ a τ h n, bond_flip κ a τ h n, e, neg_sq]; rfl

variable [Fintype ι]

theorem odd_zero (κ : ℝ) (a : ι → ℝ) (τ : ι ≃ ι) (h : ∀ i, a (τ i) = -a i) (β : ℝ) (n : ℕ) {i : ℕ}
    (hi : Odd i) : ∑ x : Conf ι n, Real.exp (β * bond κ a n x) * spin a n x ^ i = 0 := by
  have e := Equiv.sum_comp (flip τ n) fun x => Real.exp (β * bond κ a n x) * spin a n x ^ i
  simp only [spin_flip a τ h, bond_flip κ a τ h, hi.neg_pow, mul_neg, sum_neg_distrib] at e
  linarith

/-- Two copies of the magnet, the first one colder: all these mean values are not negative
(Ginibre's form of the inequalities of Griffiths, Kelly and Sherman). -/
theorem two_copies {κ : ℝ} (hκ : 0 ≤ κ) (a : ι → ℝ) (τ : ι ≃ ι) (h : ∀ i, a (τ i) = -a i) {b b' : ℝ}
    (hb : 0 ≤ b) (hbb : b ≤ b') : ∀ (n i j : ℕ), 0 ≤ ∑ z : Conf ι n × Conf ι n,
      Real.exp (b' * bond κ a n z.1) * Real.exp (b * bond κ a n z.2)
        * ((spin a n z.1 + spin a n z.2) ^ i * (spin a n z.1 - spin a n z.2) ^ j)
  | 0, i, j => by
      change 0 ≤ ∑ z : ι × ι, Real.exp (b' * 0) * Real.exp (b * 0)
        * ((a z.1 + a z.2) ^ i * (a z.1 - a z.2) ^ j)
      simp only [mul_zero, Real.exp_zero, one_mul]
      rcases Nat.even_or_odd i with hi | hi
      · rcases Nat.even_or_odd j with hj | hj
        · exact sum_nonneg fun z _ => mul_nonneg (hi.pow_nonneg _) (hj.pow_nonneg _)
        · have e := Equiv.sum_comp (Equiv.prodComm ι ι) fun z : ι × ι =>
            (a z.1 + a z.2) ^ i * (a z.1 - a z.2) ^ j
          have : ∀ z : ι × ι, (a ((Equiv.prodComm ι ι) z).1 + a ((Equiv.prodComm ι ι) z).2) ^ i
              * (a ((Equiv.prodComm ι ι) z).1 - a ((Equiv.prodComm ι ι) z).2) ^ j
              = -((a z.1 + a z.2) ^ i * (a z.1 - a z.2) ^ j) := by
            intro z
            change (a z.2 + a z.1) ^ i * (a z.2 - a z.1) ^ j = _
            rw [show a z.2 - a z.1 = -(a z.1 - a z.2) by ring, hj.neg_pow, add_comm]; ring
          rw [sum_congr rfl fun z _ => this z, sum_neg_distrib] at e
          linarith
      · have e := Equiv.sum_comp ((Equiv.prodComm ι ι).trans (Equiv.prodCongr τ τ)) fun z : ι × ι =>
          (a z.1 + a z.2) ^ i * (a z.1 - a z.2) ^ j
        have : ∀ z : ι × ι, (a (((Equiv.prodComm ι ι).trans (Equiv.prodCongr τ τ)) z).1
            + a (((Equiv.prodComm ι ι).trans (Equiv.prodCongr τ τ)) z).2) ^ i
            * (a (((Equiv.prodComm ι ι).trans (Equiv.prodCongr τ τ)) z).1
            - a (((Equiv.prodComm ι ι).trans (Equiv.prodCongr τ τ)) z).2) ^ j
            = -((a z.1 + a z.2) ^ i * (a z.1 - a z.2) ^ j) := by
          intro z
          change (a (τ z.2) + a (τ z.1)) ^ i * (a (τ z.2) - a (τ z.1)) ^ j = _
          rw [h, h, show -a z.2 + -a z.1 = -(a z.1 + a z.2) by ring, hi.neg_pow,
            show -a z.2 - -a z.1 = a z.1 - a z.2 by ring]; ring
        rw [sum_congr rfl fun z _ => this z, sum_neg_distrib] at e
        linarith
  | n + 1, i, j => by
      have IH := two_copies hκ a τ h hb hbb n
      set P := Conf ι n × Conf ι n
      let W : P → ℝ := fun z => Real.exp (b' * bond κ a n z.1) * Real.exp (b * bond κ a n z.2)
      let u : P → ℝ := fun z => spin a n z.1 + spin a n z.2
      let v : P → ℝ := fun z => spin a n z.1 - spin a n z.2
      let U : P × P → ℝ := fun z => u z.1 + u z.2
      let V : P × P → ℝ := fun z => v z.1 + v z.2
      -- without the new bond
      have c1 : ∀ i j : ℕ, 0 ≤ ∑ z : P × P, W z.1 * W z.2 * (U z ^ i * V z ^ j) := by
        intro i j
        have e : ∀ z : P × P, W z.1 * W z.2 * (U z ^ i * V z ^ j)
            = ∑ k ∈ range (i + 1), ∑ l ∈ range (j + 1), (i.choose k * j.choose l : ℝ)
              * ((W z.1 * (u z.1 ^ k * v z.1 ^ l)) * (W z.2 * (u z.2 ^ (i - k) * v z.2 ^ (j - l)))) := by
          intro z
          change W z.1 * W z.2 * ((u z.1 + u z.2) ^ i * (v z.1 + v z.2) ^ j) = _
          rw [add_pow, add_pow, sum_mul_sum, mul_sum]
          refine sum_congr rfl fun k _ => ?_
          rw [mul_sum]; refine sum_congr rfl fun l _ => ?_; ring
        rw [sum_congr rfl fun z _ => e z, sum_comm]
        refine sum_nonneg fun k _ => ?_
        rw [sum_comm]
        refine sum_nonneg fun l _ => ?_
        rw [← mul_sum, Fintype.sum_prod_type]
        simp only []
        rw [← sum_mul_sum]
        have h1 := IH k l
        have h2 := IH (i - k) (j - l)
        positivity
      have hb' : 0 ≤ b' := hb.trans hbb
      have hα : 0 ≤ κ ^ (n + 1) * (b' + b) / 8 := by positivity
      have hγ : 0 ≤ κ ^ (n + 1) * (b' - b) / 4 := by
        have : 0 ≤ b' - b := by linarith
        positivity
      have c2 : ∀ i j : ℕ, 0 ≤ ∑ z : P × P, W z.1 * W z.2 * (U z ^ i * V z ^ j)
          * Real.exp (κ ^ (n + 1) * (b' + b) / 8 * U z ^ 2) := by
        intro i j
        refine nonneg_exp _ _ (fun z => U z ^ 2) hα fun r => ?_
        have := c1 (i + 2 * r) j
        refine this.trans_eq (sum_congr rfl fun z _ => ?_)
        rw [pow_add, pow_mul]; ring
      have c3 : ∀ i j : ℕ, 0 ≤ ∑ z : P × P, W z.1 * W z.2 * (U z ^ i * V z ^ j)
          * Real.exp (κ ^ (n + 1) * (b' + b) / 8 * U z ^ 2)
          * Real.exp (κ ^ (n + 1) * (b' + b) / 8 * V z ^ 2) := by
        intro i j
        refine nonneg_exp _ _ (fun z => V z ^ 2) hα fun r => ?_
        have := c2 i (j + 2 * r)
        refine this.trans_eq (sum_congr rfl fun z _ => ?_)
        rw [pow_add _ j, pow_mul]; ring
      have c4 : 0 ≤ ∑ z : P × P, W z.1 * W z.2 * (U z ^ i * V z ^ j)
          * Real.exp (κ ^ (n + 1) * (b' + b) / 8 * U z ^ 2)
          * Real.exp (κ ^ (n + 1) * (b' + b) / 8 * V z ^ 2)
          * Real.exp (κ ^ (n + 1) * (b' - b) / 4 * (U z * V z)) := by
        refine nonneg_exp _ _ (fun z => U z * V z) hγ fun r => ?_
        have := c3 (i + r) (j + r)
        refine this.trans_eq (sum_congr rfl fun z _ => ?_)
        rw [pow_add, pow_add, mul_pow]; ring
      refine c4.trans_eq ?_
      have e := Equiv.sum_comp (Equiv.prodProdProdComm (Conf ι n) (Conf ι n) (Conf ι n) (Conf ι n))
        fun z : (Conf ι n × Conf ι n) × (Conf ι n × Conf ι n) =>
          Real.exp (b' * bond κ a (n + 1) z.1) * Real.exp (b * bond κ a (n + 1) z.2)
            * ((spin a (n + 1) z.1 + spin a (n + 1) z.2) ^ i
              * (spin a (n + 1) z.1 - spin a (n + 1) z.2) ^ j)
      refine Eq.trans (sum_congr rfl fun z _ => ?_) e
      obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩ := z
      change Real.exp (b' * bond κ a n x1) * Real.exp (b * bond κ a n y1)
          * (Real.exp (b' * bond κ a n x2) * Real.exp (b * bond κ a n y2))
          * (((spin a n x1 + spin a n y1) + (spin a n x2 + spin a n y2)) ^ i
            * ((spin a n x1 - spin a n y1) + (spin a n x2 - spin a n y2)) ^ j)
          * Real.exp (κ ^ (n + 1) * (b' + b) / 8
              * ((spin a n x1 + spin a n y1) + (spin a n x2 + spin a n y2)) ^ 2)
          * Real.exp (κ ^ (n + 1) * (b' + b) / 8
              * ((spin a n x1 - spin a n y1) + (spin a n x2 - spin a n y2)) ^ 2)
          * Real.exp (κ ^ (n + 1) * (b' - b) / 4
              * (((spin a n x1 + spin a n y1) + (spin a n x2 + spin a n y2))
                * ((spin a n x1 - spin a n y1) + (spin a n x2 - spin a n y2))))
        = Real.exp (b' * (bond κ a n x1 + bond κ a n x2 + κ ^ (n + 1) / 2 * (spin a n x1 + spin a n x2) ^ 2))
          * Real.exp (b * (bond κ a n y1 + bond κ a n y2 + κ ^ (n + 1) / 2 * (spin a n y1 + spin a n y2) ^ 2))
          * (((spin a n x1 + spin a n x2) + (spin a n y1 + spin a n y2)) ^ i
            * ((spin a n x1 + spin a n x2) - (spin a n y1 + spin a n y2)) ^ j)
      rw [show (spin a n x1 + spin a n y1) + (spin a n x2 + spin a n y2)
          = (spin a n x1 + spin a n x2) + (spin a n y1 + spin a n y2) by ring,
        show (spin a n x1 - spin a n y1) + (spin a n x2 - spin a n y2)
          = (spin a n x1 + spin a n x2) - (spin a n y1 + spin a n y2) by ring]
      generalize spin a n x1 + spin a n x2 = X
      generalize spin a n y1 + spin a n y2 = Y
      have : ∀ A B C D E F G M : ℝ, Real.exp A * Real.exp B * (Real.exp C * Real.exp D) * M
          * Real.exp E * Real.exp F * Real.exp G = Real.exp (A + B + C + D + E + F + G) * M := by
        intro A B C D E F G M; simp only [Real.exp_add]; ring
      rw [this, ← Real.exp_add]
      congr 2; ring

/-- Colder magnets fluctuate more: the even moments of the spin grow with `β`. -/
theorem mean_mono {κ : ℝ} (hκ : 0 ≤ κ) (a : ι → ℝ) (τ : ι ≃ ι) (h : ∀ i, a (τ i) = -a i) [Nonempty ι]
    {b b' : ℝ} (hb : 0 ≤ b) (hbb : b ≤ b') (n l : ℕ) :
    mean κ a b n (fun x => (spin a n x ^ 2) ^ l) ≤ mean κ a b' n (fun x => (spin a n x ^ 2) ^ l) := by
  have : ∀ n, Nonempty (Conf ι n) := fun n => by
    induction n with
    | zero => exact inferInstanceAs (Nonempty ι)
    | succ n ih => have := ih; exact inferInstanceAs (Nonempty (Conf ι n × Conf ι n))
  have p : ∀ b : ℝ, 0 < ∑ x : Conf ι n, Real.exp (b * bond κ a n x) := fun b =>
    sum_pos (fun x _ => Real.exp_pos _) univ_nonempty
  unfold mean
  rw [div_le_div_iff₀ (p b) (p b'), ← sub_nonneg]
  have key : 0 ≤ ∑ z : Conf ι n × Conf ι n, Real.exp (b' * bond κ a n z.1) * Real.exp (b * bond κ a n z.2)
      * ((spin a n z.1 ^ 2) ^ l - (spin a n z.2 ^ 2) ^ l) := by
    have e : ∀ z : Conf ι n × Conf ι n, Real.exp (b' * bond κ a n z.1) * Real.exp (b * bond κ a n z.2)
        * ((spin a n z.1 ^ 2) ^ l - (spin a n z.2 ^ 2) ^ l)
        = ∑ j ∈ range (2 * l + 1), ((2 * l).choose j * (1 - (-1) ^ (2 * l - j)) / 2 ^ (2 * l) : ℝ)
          * (Real.exp (b' * bond κ a n z.1) * Real.exp (b * bond κ a n z.2)
            * ((spin a n z.1 + spin a n z.2) ^ j * (spin a n z.1 - spin a n z.2) ^ (2 * l - j))) := by
      intro z
      generalize Real.exp (b' * bond κ a n z.1) * Real.exp (b * bond κ a n z.2) = w
      generalize spin a n z.1 = X
      generalize spin a n z.2 = Y
      have h1 : ((X + Y) + (X - Y)) ^ (2 * l) = 2 ^ (2 * l) * (X ^ 2) ^ l := by
        rw [show X + Y + (X - Y) = 2 * X by ring, mul_pow, ← pow_mul]
      have h2 : ((X + Y) + -(X - Y)) ^ (2 * l) = 2 ^ (2 * l) * (Y ^ 2) ^ l := by
        rw [show X + Y + -(X - Y) = 2 * Y by ring, mul_pow, ← pow_mul]
      rw [add_pow] at h1 h2
      have h3 : (X ^ 2) ^ l - (Y ^ 2) ^ l = (∑ m ∈ range (2 * l + 1),
          ((X + Y) ^ m * (X - Y) ^ (2 * l - m) * ((2 * l).choose m : ℝ)
            - (X + Y) ^ m * (-(X - Y)) ^ (2 * l - m) * ((2 * l).choose m : ℝ))) / 2 ^ (2 * l) := by
        rw [sum_sub_distrib, h1, h2]; field_simp
      rw [h3, sum_div, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [neg_pow]; ring
    rw [sum_congr rfl fun z _ => e z, sum_comm]
    refine sum_nonneg fun j _ => ?_
    rw [← mul_sum]
    refine mul_nonneg ?_ (two_copies hκ a τ h hb hbb n j (2 * l - j))
    have : (0 : ℝ) ≤ 1 - (-1) ^ (2 * l - j) := by
      rcases neg_one_pow_eq_or ℝ (2 * l - j) with h | h <;> rw [h] <;> norm_num
    positivity
  refine key.trans_eq ?_
  rw [Fintype.sum_prod_type, sum_mul_sum, sum_mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun i j => Real.exp (b * bond κ a n i) * (spin a n i ^ 2) ^ l
    * Real.exp (b' * bond κ a n j)), ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  ring

end Dyson

end

/-! ## 2. The exact recursion for the mean values -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson

/-- the coefficient of the convolution -/
noncomputable def A (k p : ℕ) : ℝ := ((2 * (k + p)).choose (2 * k) : ℝ) * ((k ! : ℝ) * p !) / (k + p)!

theorem A_nonneg (k p : ℕ) : 0 ≤ A k p := by unfold A; positivity

theorem A_comm (k p : ℕ) : A k p = A p k := by
  unfold A
  rw [show 2 * (k + p) = 2 * k + 2 * p by ring, Nat.choose_symm_add, add_comm p k,
    show 2 * (k + p) = 2 * k + 2 * p by ring, mul_comm (k ! : ℝ)]

theorem mul_exp (t : ℝ) (m : ℕ) :
    HasSum (fun q : ℕ => (q.choose m : ℝ) * (t ^ q / q !)) (Real.exp t * (t ^ m / m !)) := by
  have h := (hasSum_exp t).mul_right (t ^ m / m !)
  rw [← hasSum_nat_add_iff' m]
  have z : ∑ i ∈ range m, (i.choose m : ℝ) * (t ^ i / i !) = 0 :=
    sum_eq_zero fun i hi => by rw [Nat.choose_eq_zero_of_lt (mem_range.1 hi)]; simp
  rw [z, sub_zero]
  have e : (fun n : ℕ => ((n + m).choose m : ℝ) * (t ^ (n + m) / (n + m)!))
      = fun n : ℕ => t ^ n / n ! * (t ^ m / m !) := by
    funext n
    have c : (((n + m).choose m : ℕ) : ℝ) * (n ! * m !) = (n + m)! := by
      have := Nat.add_choose_mul_factorial_mul_factorial n m
      rw [← this]; push_cast; ring
    have : ((n + m)! : ℝ) ≠ 0 := by positivity
    have h1 : (n ! : ℝ) ≠ 0 := by positivity
    have h2 : (m ! : ℝ) ≠ 0 := by positivity
    rw [pow_add]; field_simp; rw [← c]; ring
  rw [e]; exact h

theorem even_sum (f : ℕ → ℝ) (hf : ∀ i, Odd i → f i = 0) (q : ℕ) :
    ∑ i ∈ range (2 * q + 1), f i = ∑ k ∈ range (q + 1), f (2 * k) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) + 1 = 2 * q + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun k => f (2 * k)) (q + 1), hf (2 * q + 1) ⟨q, rfl⟩, add_zero]; congr 1

variable {ι : Type} [Fintype ι]

/-- the unnormalised moments of `β κ ^ n (spin) ^ 2 / 2`, divided by `l !` -/
noncomputable def mom (κ : ℝ) (a : ι → ℝ) (β : ℝ) (n l : ℕ) : ℝ :=
  ∑ x : Conf ι n, Real.exp (β * bond κ a n x) * ((β * κ ^ n * spin a n x ^ 2 / 2) ^ l / l !)

theorem mom_eq (κ : ℝ) (a : ι → ℝ) (β : ℝ) (n l : ℕ) : mom κ a β n l
    = (β * κ ^ n / 2) ^ l / l ! * ∑ x : Conf ι n, Real.exp (β * bond κ a n x) * spin a n x ^ (2 * l) := by
  unfold mom; rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [show β * κ ^ n * spin a n x ^ 2 / 2 = β * κ ^ n / 2 * spin a n x ^ 2 by ring, mul_pow, pow_mul]; ring

theorem mom_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (a : ι → ℝ) {β : ℝ} (hβ : 0 ≤ β) (n l : ℕ) :
    0 ≤ mom κ a β n l := by
  unfold mom; exact sum_nonneg fun x _ => by positivity

/-- The exact recursion: from `2 ^ n` to `2 ^ (n + 1)` atoms. -/
theorem mom_succ (κ : ℝ) (a : ι → ℝ) (τ : ι ≃ ι) (h : ∀ i, a (τ i) = -a i) (β : ℝ) (n m : ℕ) :
    HasSum (fun q : ℕ => (q.choose m : ℝ) * (κ ^ q
      * ∑ z ∈ antidiagonal q, A z.1 z.2 * (mom κ a β n z.1 * mom κ a β n z.2))) (mom κ a β (n + 1) m) := by
  let w : Conf ι n → ℝ := fun x => Real.exp (β * bond κ a n x)
  let s : Conf ι n → ℝ := spin a n
  let t : Conf ι n × Conf ι n → ℝ := fun x => β * κ ^ (n + 1) / 2 * (s x.1 + s x.2) ^ 2
  have e1 : mom κ a β (n + 1) m
      = ∑ x : Conf ι n × Conf ι n, w x.1 * w x.2 * (Real.exp (t x) * (t x ^ m / m !)) := by
    unfold mom
    change ∑ x : Conf ι n × Conf ι n, _ = _
    refine sum_congr rfl fun x _ => ?_
    have h1 : β * bond κ a (n + 1) x = β * bond κ a n x.1 + β * bond κ a n x.2 + t x := by
      change β * (bond κ a n x.1 + bond κ a n x.2 + κ ^ (n + 1) / 2 * (s x.1 + s x.2) ^ 2) = _
      ring
    have h2 : β * κ ^ (n + 1) * spin a (n + 1) x ^ 2 / 2 = t x := by
      change β * κ ^ (n + 1) * (s x.1 + s x.2) ^ 2 / 2 = β * κ ^ (n + 1) / 2 * (s x.1 + s x.2) ^ 2
      ring
    rw [h1, h2, Real.exp_add, Real.exp_add]; ring
  rw [e1]
  have H := hasSum_sum (s := (univ : Finset (Conf ι n × Conf ι n)))
    fun x _ => (mul_exp (t x) m).mul_left (w x.1 * w x.2)
  suffices e0 : ∀ q : ℕ, ∑ x : Conf ι n × Conf ι n, w x.1 * w x.2 * ((q.choose m : ℝ) * (t x ^ q / q !))
      = (q.choose m : ℝ) * (κ ^ q
        * ∑ z ∈ antidiagonal q, A z.1 z.2 * (mom κ a β n z.1 * mom κ a β n z.2)) by
    simp only [e0] at H; exact H
  intro q
  let M : ℕ → ℝ := fun i => ∑ x : Conf ι n, w x * s x ^ i
  have hM : ∀ i, Odd i → M i = 0 := fun i hi => odd_zero κ a τ h β n hi
  have e2 : ∑ x : Conf ι n × Conf ι n, w x.1 * w x.2 * (s x.1 + s x.2) ^ (2 * q)
      = ∑ k ∈ range (q + 1), ((2 * q).choose (2 * k) : ℝ) * (M (2 * k) * M (2 * q - 2 * k)) := by
    have e3 : ∀ x : Conf ι n × Conf ι n, w x.1 * w x.2 * (s x.1 + s x.2) ^ (2 * q)
        = ∑ i ∈ range (2 * q + 1), ((2 * q).choose i : ℝ)
          * ((w x.1 * s x.1 ^ i) * (w x.2 * s x.2 ^ (2 * q - i))) := by
      intro x; rw [add_pow, mul_sum]; refine sum_congr rfl fun i _ => ?_; ring
    rw [sum_congr rfl fun x _ => e3 x, sum_comm]
    rw [← even_sum (fun i => ((2 * q).choose i : ℝ) * (M i * M (2 * q - i)))
      (fun i hi => by simp [hM i hi]) q]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum, Fintype.sum_prod_type, sum_mul_sum]
  have e4 : ∑ x : Conf ι n × Conf ι n, w x.1 * w x.2 * ((q.choose m : ℝ) * (t x ^ q / q !))
      = (q.choose m : ℝ) * ((β * κ ^ (n + 1) / 2) ^ q / q !
        * ∑ x : Conf ι n × Conf ι n, w x.1 * w x.2 * (s x.1 + s x.2) ^ (2 * q)) := by
    rw [mul_sum, mul_sum]; refine sum_congr rfl fun x _ => ?_
    change _ * (_ * ((β * κ ^ (n + 1) / 2 * (s x.1 + s x.2) ^ 2) ^ q / _)) = _
    rw [mul_pow, pow_mul]; ring
  rw [e4, e2]; congr 1; symm
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k p => A k p * (mom κ a β n k * mom κ a β n p)) q, mul_sum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk : k ≤ q := Nat.lt_succ_iff.1 (mem_range.1 hk)
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show k + p - k = p by omega, show 2 * (k + p) - 2 * k = 2 * p by omega, mom_eq, mom_eq]
  change _ * (A k p * (_ * M (2 * k) * (_ * M (2 * p)))) = _
  unfold A
  have h1 : (k ! : ℝ) ≠ 0 := by positivity
  have h2 : (p ! : ℝ) ≠ 0 := by positivity
  rw [show β * κ ^ (n + 1) / 2 = κ * (β * κ ^ n / 2) by ring, mul_pow, pow_add (β * κ ^ n / 2)]
  field_simp

end Dyson

end

/-! ## 3. The quadratic map on sequences -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson

/-! ### Weighted size of a sequence -/

/-- the sequence `f` has a finite size for the weights `v` -/
def Gd (v f : ℕ → ℝ) : Prop := Summable fun l => v l * |f l|

/-- the size of the sequence `f` for the weights `v` -/
noncomputable def nr (v f : ℕ → ℝ) : ℝ := ∑' l, v l * |f l|

section size
variable {v f g : ℕ → ℝ} (hv : ∀ l, 0 < v l)
include hv

theorem nr_nonneg : 0 ≤ nr v f := tsum_nonneg fun l => mul_nonneg (hv l).le (abs_nonneg _)

theorem coord (hf : Gd v f) (l : ℕ) : v l * |f l| ≤ nr v f :=
  hf.le_tsum l fun j _ => mul_nonneg (hv j).le (abs_nonneg _)

theorem Gd.add (hf : Gd v f) (hg : Gd v g) : Gd v (f + g) := by
  refine Summable.of_nonneg_of_le (fun l => mul_nonneg (hv l).le (abs_nonneg _)) (fun l => ?_)
    (Summable.add hf hg)
  rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (hv l).le

theorem nr_add_le (hf : Gd v f) (hg : Gd v g) : nr v (f + g) ≤ nr v f + nr v g := by
  unfold nr; rw [← Summable.tsum_add hf hg]
  refine Summable.tsum_le_tsum (fun l => ?_) (hf.add hv hg) (Summable.add hf hg)
  rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (hv l).le

omit hv in
theorem Gd.smul (c : ℝ) (hf : Gd v f) : Gd v (c • f) := by
  refine (Summable.mul_left |c| hf).congr fun l => ?_
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]; ring

omit hv in
theorem nr_smul (c : ℝ) : nr v (c • f) = |c| * nr v f := by
  unfold nr; rw [← tsum_mul_left]; congr 1; funext l
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]; ring

theorem Gd.sub (hf : Gd v f) (hg : Gd v g) : Gd v (f - g) := by
  have := hf.add hv (hg.smul (-1)); rwa [neg_one_smul, ← sub_eq_add_neg] at this

theorem nr_sub_le (hf : Gd v f) (hg : Gd v g) : nr v (f - g) ≤ nr v f + nr v g := by
  have := nr_add_le hv hf (hg.smul (-1))
  rwa [neg_one_smul, ← sub_eq_add_neg, ← neg_one_smul ℝ g, nr_smul, abs_neg, abs_one, one_mul] at this

omit hv in
theorem finite_size {s : Finset ℕ} (h : ∀ l ∉ s, f l = 0) :
    Gd v f ∧ nr v f = ∑ l ∈ s, v l * |f l| := by
  have : HasSum (fun l => v l * |f l|) (∑ l ∈ s, v l * |f l|) :=
    hasSum_sum_of_ne_finset_zero (fun l hl => by simp [h l hl])
  exact ⟨this.summable, this.tsum_eq⟩

/-- Column bounds of a matrix bound its action on sequences. -/
theorem op_bound {I : Type} {G : ℕ → I → ℝ} {F : I → ℝ} (hF : Summable F)
    (h : ∀ z, ∀ s : Finset ℕ, ∑ m ∈ s, v m * |G m z| ≤ F z) :
    (∀ m, Summable fun z => |G m z|) ∧ Gd v (fun m => ∑' z, G m z)
      ∧ nr v (fun m => ∑' z, G m z) ≤ ∑' z, F z := by
  have h1 : ∀ m z, v m * |G m z| ≤ F z := fun m z => by simpa using h z {m}
  have h2 : ∀ m, Summable fun z => v m * |G m z| := fun m =>
    Summable.of_nonneg_of_le (fun z => mul_nonneg (hv m).le (abs_nonneg _)) (h1 m) hF
  have h3 : ∀ m, Summable fun z => |G m z| := fun m =>
    (summable_mul_left_iff (hv m).ne').1 (h2 m)
  have h4 : ∀ s : Finset ℕ, ∑ m ∈ s, v m * |∑' z, G m z| ≤ ∑' z, F z := by
    intro s
    calc ∑ m ∈ s, v m * |∑' z, G m z| ≤ ∑ m ∈ s, ∑' z, v m * |G m z| := by
          refine sum_le_sum fun m _ => ?_
          rw [tsum_mul_left]
          have h5 : Summable fun z => ‖G m z‖ := h3 m
          exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm h5) (hv m).le
      _ = ∑' z, ∑ m ∈ s, v m * |G m z| := (Summable.tsum_finsetSum fun m _ => h2 m).symm
      _ ≤ ∑' z, F z := Summable.tsum_le_tsum (fun z => h z s) (summable_sum fun m _ => h2 m) hF
  have h6 : ∀ m, 0 ≤ v m * |∑' z, G m z| := fun m => mul_nonneg (hv m).le (abs_nonneg _)
  exact ⟨h3, summable_of_sum_le h6 h4, Real.tsum_le_of_sum_le h6 h4⟩

end size

/-! ### The coefficients -/

theorem A_fact (k p : ℕ) :
    A k p * ((2 * k)! * (2 * p)! * (k + p)!) = (2 * (k + p))! * (k ! * p !) := by
  unfold A
  have := Nat.add_choose_mul_factorial_mul_factorial (2 * k) (2 * p)
  rw [← Nat.choose_symm_add, ← mul_add] at this
  have h : ((k + p)! : ℝ) ≠ 0 := by positivity
  rw [← this]; push_cast; field_simp

theorem A_zero (p : ℕ) : A 0 p = 1 := by
  unfold A; simp only [zero_add, mul_zero, Nat.choose_zero_right, Nat.factorial_zero]
  have : (p ! : ℝ) ≠ 0 := by positivity
  push_cast; field_simp

theorem A_succ (k p : ℕ) : A (k + 1) p * (2 * k + 1) = A k p * (2 * (k + p) + 1) := by
  have h1 := A_fact (k + 1) p
  have h2 := A_fact k p
  rw [show 2 * (k + 1 + p) = 2 * (k + p) + 1 + 1 by ring, show 2 * (k + 1) = 2 * k + 1 + 1 by ring,
    show k + 1 + p = k + p + 1 by ring, Nat.factorial_succ (2 * (k + p) + 1),
    Nat.factorial_succ (2 * (k + p)), Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k),
    Nat.factorial_succ (k + p), Nat.factorial_succ k] at h1
  push_cast at h1 h2
  have a : (0 : ℝ) < (2 * k)! * (2 * p)! * (k + p)! := by positivity
  have b : (0 : ℝ) < 2 * (k + 1) * (k + p + 1) := by positivity
  have key : (A (k + 1) p * (2 * k + 1) - A k p * (2 * (k + p) + 1))
      * (((2 * k)! * (2 * p)! * (k + p)!) * (2 * (k + 1) * (k + p + 1))) = 0 := by
    linear_combination h1 - (2 * (k + p) + 1) * (2 * (k + 1) * (k + p + 1)) * h2
  rcases mul_eq_zero.1 key with h | h
  · linarith
  · exact absurd h (mul_pos a b).ne'

theorem A_le (k p : ℕ) : A k p ≤ 2 ^ (k + p) := by
  have diag : ∀ p, A p p ≤ 2 ^ (p + p) := by
    intro p
    induction p with
    | zero => rw [A_zero]; norm_num
    | succ p ih =>
      have h1 := A_succ p (p + 1)
      have h2 := A_succ p p
      rw [A_comm p (p + 1)] at h1
      push_cast at h1 h2
      have h0 := A_nonneg p p
      have a : (0 : ℝ) < 2 * p + 1 := by positivity
      have h3 : A (p + 1) (p + 1) * ((2 * p + 1) * (2 * p + 1))
          = A p p * ((4 * p + 1) * (4 * p + 3)) := by
        linear_combination (2 * (p : ℝ) + 1) * h1 + (4 * (p : ℝ) + 3) * h2
      have h4 : A p p * ((4 * p + 1) * (4 * p + 3)) ≤ (4 * A p p) * ((2 * p + 1) * (2 * p + 1)) := by
        nlinarith
      have h5 : A (p + 1) (p + 1) ≤ 4 * A p p := by
        rw [← h3] at h4; exact le_of_mul_le_mul_right h4 (mul_pos a a)
      calc _ ≤ 4 * A p p := h5
        _ ≤ 4 * 2 ^ (p + p) := by linarith
        _ = 2 ^ (p + 1 + (p + 1)) := by ring
  have up : ∀ d p, A (p + d) p ≤ 2 ^ (p + d + p) := by
    intro d p
    induction d with
    | zero => exact diag p
    | succ d ih =>
      have h1 := A_succ (p + d) p
      push_cast at h1
      have h0 := A_nonneg (p + d) p
      have a : (0 : ℝ) < 2 * (p + d) + 1 := by positivity
      have h2 : A (p + d + 1) p * (2 * (p + d) + 1) ≤ (2 * A (p + d) p) * (2 * (p + d) + 1) := by
        rw [h1]; nlinarith [Nat.cast_nonneg (α := ℝ) d]
      have h3 := le_of_mul_le_mul_right h2 a
      calc A (p + (d + 1)) p ≤ 2 * A (p + d) p := h3
        _ ≤ 2 * 2 ^ (p + d + p) := by linarith
        _ = 2 ^ (p + (d + 1) + p) := by ring
  rcases le_total p k with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; exact up d p
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; rw [A_comm, show k + (k + d) = k + d + k by ring]; exact up d k

/-- the coefficients of the quadratic map -/
noncomputable def S (κ : ℝ) (m k p : ℕ) : ℝ := κ ^ (k + p) * A k p * ((k + p).choose m)

theorem S_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (m k p : ℕ) : 0 ≤ S κ m k p := by
  unfold S; have := A_nonneg k p; positivity

theorem S_comm (κ : ℝ) (m k p : ℕ) : S κ m k p = S κ m p k := by
  unfold S; rw [A_comm, add_comm k p]

theorem S_big (κ : ℝ) {m k p : ℕ} (h : k + p < m) : S κ m k p = 0 := by
  unfold S; rw [Nat.choose_eq_zero_of_lt h]; simp

theorem S_zero (κ : ℝ) (k p : ℕ) : S κ 0 k p = κ ^ (k + p) * A k p := by unfold S; simp

theorem S_sum (κ x : ℝ) (k p : ℕ) : ∑ m ∈ range (k + p + 1), x ^ m * S κ m k p
    = (κ * (x + 1)) ^ (k + p) * A k p := by
  rw [mul_pow, add_pow, mul_sum, sum_mul]; refine sum_congr rfl fun m _ => ?_
  unfold S; rw [one_pow]; ring

theorem S_sum_le {κ x : ℝ} (hκ : 0 ≤ κ) (hx : 0 ≤ x) (k p : ℕ) (s : Finset ℕ) :
    ∑ m ∈ s, x ^ m * S κ m k p ≤ (κ * (x + 1)) ^ (k + p) * A k p := by
  rw [← S_sum]
  have h : HasSum (fun m => x ^ m * S κ m k p) (∑ m ∈ range (k + p + 1), x ^ m * S κ m k p) :=
    hasSum_sum_of_ne_finset_zero fun m hm => by rw [S_big κ (by simpa using hm), mul_zero]
  exact sum_le_hasSum s (fun m _ => mul_nonneg (pow_nonneg hx m) (S_nonneg hκ m k p)) h

/-! ### The quadratic map -/

/-- The quadratic map that doubles the magnet. -/
noncomputable def Q (κ : ℝ) (f g : ℕ → ℝ) (m : ℕ) : ℝ := ∑' z : ℕ × ℕ, S κ m z.1 z.2 * (f z.1 * g z.2)

/-- the weights `σ ^ l` -/
def pw (σ : ℝ) (l : ℕ) : ℝ := σ ^ l

section quad
variable {κ σ : ℝ} (hκ : 0 < κ) (hσ : 1 ≤ σ) (hs : 2 * (κ * (σ + 1)) ≤ σ) {f g f' g' : ℕ → ℝ}
include hκ hσ hs

omit hs hκ in
theorem pw_pos (l : ℕ) : 0 < pw σ l := by unfold pw; positivity

theorem S_col (k p : ℕ) (s : Finset ℕ) : ∑ m ∈ s, pw σ m * S κ m k p ≤ σ ^ k * σ ^ p := by
  refine (S_sum_le hκ.le (by linarith) k p s).trans ?_
  have h1 : (0 : ℝ) ≤ (κ * (σ + 1)) ^ (k + p) := by positivity
  calc _ ≤ (κ * (σ + 1)) ^ (k + p) * 2 ^ (k + p) := mul_le_mul_of_nonneg_left (A_le k p) h1
    _ = (2 * (κ * (σ + 1))) ^ (k + p) := by rw [mul_pow 2]; ring
    _ ≤ σ ^ (k + p) := pow_le_pow_left₀ (by positivity) hs _
    _ = _ := pow_add _ _ _

omit hκ hs in
theorem prod_summable (hf : Gd (pw σ) f) (hg : Gd (pw σ) g) :
    Summable (fun z : ℕ × ℕ => (pw σ z.1 * |f z.1|) * (pw σ z.2 * |g z.2|))
      ∧ ∑' z : ℕ × ℕ, (pw σ z.1 * |f z.1|) * (pw σ z.2 * |g z.2|) = nr (pw σ) f * nr (pw σ) g := by
  have p := fun l => (pw_pos hσ l).le
  have := Summable.mul_of_nonneg hf hg (fun l => mul_nonneg (p l) (abs_nonneg _))
    (fun l => mul_nonneg (p l) (abs_nonneg _))
  exact ⟨this, (Summable.tsum_mul_tsum hf hg this).symm⟩

theorem Q_main (hf : Gd (pw σ) f) (hg : Gd (pw σ) g) :
    (∀ m, Summable fun z : ℕ × ℕ => S κ m z.1 z.2 * (f z.1 * g z.2)) ∧ Gd (pw σ) (Q κ f g)
      ∧ nr (pw σ) (Q κ f g) ≤ nr (pw σ) f * nr (pw σ) g := by
  obtain ⟨h1, h2⟩ := prod_summable hσ hf hg
  have h := op_bound (fun l => pw_pos hσ l) (G := fun m (z : ℕ × ℕ) => S κ m z.1 z.2 * (f z.1 * g z.2)) h1
    (fun z s => by
      have e : ∑ m ∈ s, pw σ m * |S κ m z.1 z.2 * (f z.1 * g z.2)|
          = (∑ m ∈ s, pw σ m * S κ m z.1 z.2) * (|f z.1| * |g z.2|) := by
        rw [sum_mul]; refine sum_congr rfl fun m _ => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (S_nonneg hκ.le m z.1 z.2)]; ring
      rw [e]
      calc _ ≤ σ ^ z.1 * σ ^ z.2 * (|f z.1| * |g z.2|) :=
            mul_le_mul_of_nonneg_right (S_col hκ hσ hs z.1 z.2 s) (by positivity)
        _ = _ := by unfold pw; ring)
  rw [h2] at h
  exact ⟨fun m => (h.1 m).of_abs, h.2.1, h.2.2⟩

theorem Q_add_left (hf : Gd (pw σ) f) (hf' : Gd (pw σ) f') (hg : Gd (pw σ) g) :
    Q κ (f + f') g = Q κ f g + Q κ f' g := by
  funext m; change _ = Q κ f g m + Q κ f' g m
  unfold Q
  rw [← Summable.tsum_add ((Q_main hκ hσ hs hf hg).1 m) ((Q_main hκ hσ hs hf' hg).1 m)]
  congr 1; funext z; simp only [Pi.add_apply]; ring

omit hκ hσ hs in
theorem Q_comm (f g : ℕ → ℝ) : Q κ f g = Q κ g f := by
  funext m; unfold Q
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]; congr 1; funext z
  change S κ m z.2 z.1 * (f z.2 * g z.1) = _
  rw [S_comm]; ring

theorem Q_add_right (hf : Gd (pw σ) f) (hg : Gd (pw σ) g) (hg' : Gd (pw σ) g') :
    Q κ f (g + g') = Q κ f g + Q κ f g' := by
  rw [Q_comm, Q_add_left hκ hσ hs hg hg' hf, Q_comm g, Q_comm g']

omit hκ hσ hs in
theorem Q_smul_left (c : ℝ) (f g : ℕ → ℝ) : Q κ (c • f) g = c • Q κ f g := by
  funext m; change _ = c * Q κ f g m
  unfold Q; rw [← tsum_mul_left]; congr 1; funext z
  simp only [Pi.smul_apply, smul_eq_mul]; ring

omit hκ hσ hs in
theorem Q_smul_right (c : ℝ) (f g : ℕ → ℝ) : Q κ f (c • g) = c • Q κ f g := by
  rw [Q_comm, Q_smul_left, Q_comm]

/-- the constant term is small when the second sequence starts with zero -/
theorem Q_zero_le (hf : Gd (pw σ) f) (hg : Gd (pw σ) g) (h0 : g 0 = 0) :
    |Q κ f g 0| ≤ κ / σ * (nr (pw σ) f * nr (pw σ) g) := by
  obtain ⟨h1, h2⟩ := prod_summable hσ hf hg
  have hs1 := ((Q_main hκ hσ hs hf hg).1 0).abs
  have h3 : |Q κ f g 0| ≤ ∑' z : ℕ × ℕ, |S κ 0 z.1 z.2 * (f z.1 * g z.2)| := by
    have h5 : Summable fun z : ℕ × ℕ => ‖S κ 0 z.1 z.2 * (f z.1 * g z.2)‖ := hs1
    exact norm_tsum_le_tsum_norm h5
  refine h3.trans ?_
  rw [← h2, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun z => ?_) hs1 (h1.mul_left _)
  obtain ⟨k, p⟩ := z
  change |S κ 0 k p * (f k * g p)| ≤ κ / σ * ((σ ^ k * |f k|) * (σ ^ p * |g p|))
  have σp : 0 < σ := by linarith
  have h4κ : 4 * κ ≤ σ := by nlinarith
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [h0]; simp
  have key : S κ 0 k p ≤ κ / σ * σ ^ (k + p) := by
    rw [S_zero, div_mul_eq_mul_div, le_div_iff₀ σp]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [A_zero, mul_one, zero_add]
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
      have : κ ^ q ≤ σ ^ q := pow_le_pow_left₀ hκ.le (by linarith) _
      calc κ ^ (1 + q) * σ = κ * σ * κ ^ q := by ring
        _ ≤ κ * σ * σ ^ q := mul_le_mul_of_nonneg_left this (by positivity)
        _ = κ * σ ^ (1 + q) := by ring
    · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k + p by omega)
      have h6 : (2 * κ) ^ q ≤ σ ^ q := pow_le_pow_left₀ (by positivity) (by linarith) _
      have h7 := A_le k p
      have h8 : (0 : ℝ) ≤ κ ^ (k + p) := by positivity
      calc κ ^ (k + p) * A k p * σ ≤ κ ^ (k + p) * 2 ^ (k + p) * σ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 h8) σp.le
        _ = κ * σ * (4 * κ) * (2 * κ) ^ q := by rw [hq, mul_pow, pow_add, pow_add]; ring
        _ ≤ κ * σ * σ * σ ^ q := by gcongr
        _ = κ * σ ^ (k + p) := by rw [hq, pow_add]; ring
  rw [abs_mul, abs_mul, abs_of_nonneg (S_nonneg hκ.le 0 k p)]
  calc _ ≤ κ / σ * σ ^ (k + p) * (|f k| * |g p|) := mul_le_mul_of_nonneg_right key (by positivity)
    _ = _ := by rw [pow_add]; ring

end quad

/-! ### The moments of the magnet as sequences -/

theorem hasSum_antidiagonal {F : ℕ × ℕ → ℝ} (hF : Summable F) :
    HasSum (fun q => ∑ z ∈ antidiagonal q, F z) (∑' z, F z) := by
  have h := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.2 hF.hasSum
  refine h.sigma fun q => ?_
  have := hasSum_fintype (fun z : antidiagonal q => F z)
  rwa [Finset.sum_coe_sort (antidiagonal q) F] at this

variable {ι : Type} [Fintype ι]

theorem mom_good {κ σ : ℝ} (hκ : 0 < κ) (_ : 1 ≤ σ) (a : ι → ℝ) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    Gd (pw σ) (mom κ a β n) := by
  have h : ∀ x : Conf ι n, Summable fun l : ℕ =>
      Real.exp (β * bond κ a n x) * ((σ * (β * κ ^ n * spin a n x ^ 2 / 2)) ^ l / l !) :=
    fun x => ((hasSum_exp _).summable).mul_left _
  refine (summable_sum (s := (univ : Finset (Conf ι n))) fun x _ => h x).congr fun l => ?_
  rw [abs_of_nonneg (mom_nonneg hκ.le a hβ n l)]
  unfold mom pw; rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
  rw [mul_pow]; ring

theorem mom_rec {κ σ : ℝ} (hκ : 0 < κ) (hσ : 1 ≤ σ) (hs : 2 * (κ * (σ + 1)) ≤ σ) (a : ι → ℝ)
    (τ : ι ≃ ι) (h : ∀ i, a (τ i) = -a i) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    mom κ a β (n + 1) = Q κ (mom κ a β n) (mom κ a β n) := by
  funext m
  have g := mom_good hκ hσ a hβ n
  have h1 := hasSum_antidiagonal ((Q_main hκ hσ hs g g).1 m)
  refine (mom_succ κ a τ h β n m).unique ?_
  change HasSum _ (∑' z : ℕ × ℕ, S κ m z.1 z.2 * (mom κ a β n z.1 * mom κ a β n z.2))
  convert h1 using 2 with q
  rw [mul_sum, mul_sum]; refine sum_congr rfl fun z hz => ?_
  have hz : z.1 + z.2 = q := mem_antidiagonal.1 hz
  unfold S; rw [hz]; ring

end Dyson

end

/-! ## 4. One direction grows, all others shrink -/

section

open Filter Topology

namespace Dyson

/-- One direction (`X`) grows, all others (`Y`) shrink. If `X` stays bounded, then everything shrinks. -/
theorem cone {X Y : ℕ → ℝ} {α β γ δ a q μ C : ℝ} (hY : ∀ n, 0 ≤ Y n) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (h1 : ∀ n, α * X n - β * Y n ≤ X (n + 1)) (h2 : ∀ n, Y (n + 1) ≤ γ * Y n + δ * X n)
    (hb : ∀ n, X n ≤ C) (ha : 0 < a) (hq : γ + δ * a ≤ q) (hq1 : q < 1) (hμ : 1 < μ)
    (hμ' : μ + β / a ≤ α) : (∀ n, X n ≤ a * Y n) ∧ ∀ n, Y n ≤ q ^ n * Y 0 := by
  have key : ∀ n, X n ≤ a * Y n := by
    by_contra! h
    obtain ⟨n, hn⟩ := h
    have x0 : 0 < X n := lt_of_le_of_lt (mul_nonneg ha.le (hY n)) hn
    have grow : ∀ k, a * Y (n + k) < X (n + k) ∧ μ ^ k * X n ≤ X (n + k) := by
      intro k
      induction k with
      | zero => exact ⟨hn, by simp⟩
      | succ k ih =>
        obtain ⟨i1, i2⟩ := ih
        have xk : 0 < X (n + k) := lt_of_lt_of_le (by positivity) i2
        have e1 := h1 (n + k)
        have e2 := h2 (n + k)
        have b1 : β * Y (n + k) ≤ β / a * X (n + k) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ ha]
          calc β * Y (n + k) * a = β * (a * Y (n + k)) := by ring
            _ ≤ β * X (n + k) := mul_le_mul_of_nonneg_left i1.le hβ
        have g1 : μ * X (n + k) ≤ X (n + (k + 1)) := by
          have : (μ + β / a) * X (n + k) ≤ α * X (n + k) := mul_le_mul_of_nonneg_right hμ' xk.le
          change _ ≤ X (n + k + 1); nlinarith
        have g2 : a * Y (n + (k + 1)) ≤ q * X (n + k) := by
          have t1 : a * Y (n + k + 1) ≤ a * (γ * Y (n + k) + δ * X (n + k)) :=
            mul_le_mul_of_nonneg_left e2 ha.le
          have t2 : γ * (a * Y (n + k)) ≤ γ * X (n + k) := mul_le_mul_of_nonneg_left i1.le hγ
          have t3 : (γ + δ * a) * X (n + k) ≤ q * X (n + k) := mul_le_mul_of_nonneg_right hq xk.le
          change a * Y (n + k + 1) ≤ _; nlinarith
        refine ⟨?_, ?_⟩
        · have : q * X (n + k) < μ * X (n + k) := mul_lt_mul_of_pos_right (by linarith) xk
          linarith
        · rw [pow_succ]
          have : μ * (μ ^ k * X n) ≤ μ * X (n + k) := mul_le_mul_of_nonneg_left i2 (by linarith)
          nlinarith
    have t := (tendsto_pow_atTop_atTop_of_one_lt hμ).eventually_gt_atTop (C / X n)
    obtain ⟨k, hk⟩ := t.exists
    rw [div_lt_iff₀ x0] at hk
    linarith [(grow k).2, hb (n + k)]
  refine ⟨key, fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have t1 := h2 n
    have t2 : δ * X n ≤ δ * (a * Y n) := mul_le_mul_of_nonneg_left (key n) hδ
    have t3 : (γ + δ * a) * Y n ≤ q * Y n := mul_le_mul_of_nonneg_right hq (hY n)
    have q0 : 0 ≤ q := le_trans (by positivity) hq
    have t4 : q * Y n ≤ q * (q ^ n * Y 0) := mul_le_mul_of_nonneg_left ih q0
    rw [pow_succ]; nlinarith

/-- Between a parameter that leaves the window at the top and one that leaves it at the bottom there is
one that never leaves it. -/
theorem survivor {B : Type} [TopologicalSpace B] [PreconnectedSpace B] (x : ℕ → B → ℝ)
    (hc : ∀ n, Continuous (x n)) (r : ℝ) (hr : 0 ≤ r)
    (hup : ∀ n b, (∀ k ≤ n, |x k b| ≤ r) → x n b = r → r < x (n + 1) b)
    (hdn : ∀ n b, (∀ k ≤ n, |x k b| ≤ r) → x n b = -r → x (n + 1) b < -r)
    (hp : ∃ p n, (∀ k < n, |x k p| ≤ r) ∧ r < x n p)
    (hq : ∃ p n, (∀ k < n, |x k p| ≤ r) ∧ x n p < -r) : ∃ b, ∀ n, |x n b| ≤ r := by
  by_contra! hno
  -- the first exit
  have first : ∀ b, ∃ n, (∀ k < n, |x k b| ≤ r) ∧ r < |x n b| := by
    intro b
    classical
    have h := hno b
    refine ⟨Nat.find h, fun k hk => not_lt.1 (Nat.find_min h hk), Nat.find_spec h⟩
  let U : Set B := {b | ∃ n, (∀ k < n, |x k b| ≤ r) ∧ r < x n b}
  let D : Set B := {b | ∃ n, (∀ k < n, |x k b| ≤ r) ∧ x n b < -r}
  have openU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro b ⟨n, h1, h2⟩
    have h3 : ∀ k < n, -r < x k b := by
      intro k hk
      rcases (abs_le.1 (h1 k hk)).1.lt_or_eq with h | h
      · exact h
      · exfalso
        have h4 := hdn k b (fun j hj => h1 j (lt_of_le_of_lt hj hk)) h.symm
        have h5 : -r ≤ r := (abs_le.1 (h1 k hk)).1.trans (abs_le.1 (h1 k hk)).2
        rcases (Nat.succ_le_of_lt hk).lt_or_eq with h6 | h6
        · linarith [(abs_le.1 (h1 (k + 1) h6)).1]
        · have : x n b < -r := by rw [← h6]; exact h4
          linarith
    have e1 : ∀ᶠ b' in 𝓝 b, r < x n b' := (hc n).continuousAt.eventually (lt_mem_nhds h2)
    have e2 : ∀ᶠ b' in 𝓝 b, ∀ k ∈ Finset.range n, -r < x k b' :=
      (Filter.eventually_all_finset _).2 fun k hk =>
        (hc k).continuousAt.eventually (lt_mem_nhds (h3 k (Finset.mem_range.1 hk)))
    filter_upwards [e1, e2] with b' f1 f2
    classical
    have h : ∃ n, r < x n b' := ⟨n, f1⟩
    refine ⟨Nat.find h, fun k hk => ?_, Nat.find_spec h⟩
    have k1 := not_lt.1 (Nat.find_min h hk)
    have k2 : k < n := lt_of_lt_of_le hk (Nat.find_min' h f1)
    exact abs_le.2 ⟨(f2 k (Finset.mem_range.2 k2)).le, k1⟩
  have openD : IsOpen D := by
    rw [isOpen_iff_mem_nhds]
    rintro b ⟨n, h1, h2⟩
    have h3 : ∀ k < n, x k b < r := by
      intro k hk
      rcases (abs_le.1 (h1 k hk)).2.lt_or_eq with h | h
      · exact h
      · exfalso
        have h4 := hup k b (fun j hj => h1 j (lt_of_le_of_lt hj hk)) h
        have h5 : -r ≤ r := (abs_le.1 (h1 k hk)).1.trans (abs_le.1 (h1 k hk)).2
        rcases (Nat.succ_le_of_lt hk).lt_or_eq with h6 | h6
        · linarith [(abs_le.1 (h1 (k + 1) h6)).2]
        · have : r < x n b := by rw [← h6]; exact h4
          linarith
    have e1 : ∀ᶠ b' in 𝓝 b, x n b' < -r := (hc n).continuousAt.eventually (gt_mem_nhds h2)
    have e2 : ∀ᶠ b' in 𝓝 b, ∀ k ∈ Finset.range n, x k b' < r :=
      (Filter.eventually_all_finset _).2 fun k hk =>
        (hc k).continuousAt.eventually (gt_mem_nhds (h3 k (Finset.mem_range.1 hk)))
    filter_upwards [e1, e2] with b' f1 f2
    classical
    have h : ∃ n, x n b' < -r := ⟨n, f1⟩
    refine ⟨Nat.find h, fun k hk => ?_, Nat.find_spec h⟩
    have k1 := not_lt.1 (Nat.find_min h hk)
    have k2 : k < n := lt_of_lt_of_le hk (Nat.find_min' h f1)
    exact abs_le.2 ⟨k1, (f2 k (Finset.mem_range.2 k2)).le⟩
  have cover : U ∪ D = Set.univ := by
    ext b; simp only [Set.mem_union, Set.mem_univ, iff_true]
    obtain ⟨n, h1, h2⟩ := first b
    rcases lt_abs.1 h2 with h | h
    · exact Or.inl ⟨n, h1, h⟩
    · exact Or.inr ⟨n, h1, by linarith⟩
  obtain ⟨b, ⟨n, h1, h2⟩, ⟨m, h3, h4⟩⟩ := nonempty_inter openU openD cover hp hq
  rcases lt_trichotomy n m with h | h | h
  · linarith [(abs_le.1 (h3 n h)).2]
  · subst h
    linarith
  · linarith [(abs_le.1 (h1 m h)).1]

/-- A parameter that starts on one side is driven out on this side. -/
theorem driven {x : ℕ → ℝ} {r ζ μ : ℝ} (hζ : 0 < ζ) (hμ : 1 < μ) (h0 : ζ ≤ x 0)
    (h : ∀ n, (∀ k ≤ n, |x k| ≤ r) → ζ ≤ x n → μ * x n ≤ x (n + 1)) :
    ∃ n, (∀ k < n, |x k| ≤ r) ∧ r < x n := by
  have ex : ∃ n, r < |x n| := by
    by_contra! hno
    have g : ∀ n, ζ ≤ x n ∧ μ ^ n * ζ ≤ x n := by
      intro n
      induction n with
      | zero => exact ⟨h0, by simpa using h0⟩
      | succ n ih =>
        have h1 := h n (fun k _ => hno k) ih.1
        have h2 : μ * ζ ≤ μ * x n := mul_le_mul_of_nonneg_left ih.1 (by linarith)
        have h3 : μ * (μ ^ n * ζ) ≤ μ * x n := mul_le_mul_of_nonneg_left ih.2 (by linarith)
        refine ⟨by nlinarith, by rw [pow_succ]; nlinarith⟩
    obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hμ).eventually_gt_atTop (r / ζ)).exists
    rw [div_lt_iff₀ hζ] at hk
    linarith [(g k).2, (abs_le.1 (hno k)).2]
  classical
  refine ⟨Nat.find ex, fun k hk => not_lt.1 (Nat.find_min ex hk), ?_⟩
  have hs := Nat.find_spec ex
  have hm := fun k (hk : k < Nat.find ex) => not_lt.1 (Nat.find_min ex hk)
  have g : ∀ n ≤ Nat.find ex, ζ ≤ x n := by
    intro n
    induction n with
    | zero => intro _; exact h0
    | succ n ih =>
      intro hn
      have h1 := h n (fun k hk => hm k (by omega)) (ih (by omega))
      have h2 := ih (by omega)
      nlinarith
  have := g _ le_rfl
  rwa [abs_of_pos (by linarith)] at hs

end Dyson

end

/-! ## 5. The region around the common limit -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson

/-- one doubling, normalised so that the constant term is one -/
noncomputable def step (κ : ℝ) (f : ℕ → ℝ) : ℕ → ℝ := (1 / Q κ f f 0) • Q κ f f

/-- The numbers of the proof: an approximate limit `bb`, the growing direction `v` with its functional
`ell`, weights `u`, and all constants, together with the inequalities between them. -/
structure Frame (κ : ℝ) where
  (σ qb lam ν ε Cu B Vs Vu Ls Nρ lρ rs ru rl eq rx ry R e0 eN E axx axy ayx ayy resx resy : ℝ)
  (bb v ell u : ℕ → ℝ)
  (N : ℕ)
  hκ : 0 < κ
  hσ : 1 ≤ σ
  hs : 2 * (κ * (σ + 1)) ≤ σ
  u_lo : ∀ l, σ ^ l ≤ u l
  u_hi : ∀ l, u l ≤ Cu * σ ^ l
  hCu : 0 ≤ Cu
  hqb : 0 < qb
  bb0 : bb 0 = 1
  v0 : v 0 = 0
  gbb : Gd (pw σ) bb
  gv : Gd (pw σ) v
  Lv : ∑ m ∈ range N, ell m * v m = 1
  hB : nr (pw σ) bb ≤ B
  hVs : nr (pw σ) v ≤ Vs
  hVu : nr u v ≤ Vu
  hLs0 : 0 ≤ Ls
  hLs : ∀ f, Gd (pw σ) f → |∑ m ∈ range N, ell m * f m| ≤ Ls * nr (pw σ) f
  -- the linear part shrinks everything except `v`
  main_u : ∀ y, Gd (pw σ) y → y 0 = 0 → ∑ m ∈ range N, ell m * y m = 0 →
    nr u ((2 / qb) • (Q κ bb y - Q κ bb y 0 • bb)) ≤ ν * nr u y
  main_l : ∀ y, Gd (pw σ) y → y 0 = 0 → ∑ m ∈ range N, ell m * y m = 0 →
    |∑ m ∈ range N, ell m * ((2 / qb) • (Q κ bb y - Q κ bb y 0 • bb)) m| ≤ ε * nr u y
  vec_u : nr u ((2 / qb) • (Q κ bb v - Q κ bb v 0 • bb) - lam • v) ≤ Nρ
  vec_l : |∑ m ∈ range N, ell m * ((2 / qb) • (Q κ bb v - Q κ bb v 0 • bb) - lam • v) m| ≤ lρ
  -- `bb` is almost a fixed point
  res_s : nr (pw σ) (Q κ bb bb - Q κ bb bb 0 • bb) ≤ rs
  res_u : nr u (Q κ bb bb - Q κ bb bb 0 • bb) ≤ ru
  res_l : |∑ m ∈ range N, ell m * (Q κ bb bb - Q κ bb bb 0 • bb) m| ≤ rl
  res_q : |Q κ bb bb 0 - qb| ≤ eq
  -- inequalities between the constants
  hrx : 0 ≤ rx
  hry : 0 ≤ ry
  hR : rx * Vs + ry ≤ R
  he0 : eq + κ / σ * ((2 * B + R) * R) ≤ e0
  he1 : e0 < qb
  heN : (rs + (2 * B + R) * R * (1 + κ / σ * B)) / (qb - e0) ≤ eN
  hE : (2 * R * (1 + κ / σ * B) + κ / σ * (2 * B + 2 * R) * eN) / (qb - e0)
    + e0 / (qb * (qb - e0)) * (2 * B * (1 + κ / σ * B)) ≤ E
  hE0 : 0 ≤ E
  hν : 0 ≤ ν
  hε : 0 ≤ ε
  haxx : lρ + Ls * E * Vs ≤ axx
  haxy : ε + Ls * E ≤ axy
  hayy : ν + Cu * E + Vu * (ε + Ls * E) ≤ ayy
  hayx : Nρ + Cu * E * Vs + Vu * (lρ + Ls * E * Vs) ≤ ayx
  hresx : rl / (qb - e0) ≤ resx
  hresy : ru / (qb - e0) + Vu * (rl / (qb - e0)) ≤ resy
  hinv : ayy * ry + ayx * rx + resy ≤ ry

namespace Frame

variable {κ : ℝ} (F : Frame κ)

/-- the functional that measures the growing direction -/
noncomputable def L (f : ℕ → ℝ) : ℝ := ∑ m ∈ range F.N, F.ell m * f m

/-- the rest -/
noncomputable def P (f : ℕ → ℝ) : ℕ → ℝ := f - F.L f • F.v

theorem L_add (f g : ℕ → ℝ) : F.L (f + g) = F.L f + F.L g := by
  unfold L; rw [← sum_add_distrib]; refine sum_congr rfl fun m _ => ?_; simp only [Pi.add_apply]; ring

theorem L_smul (c : ℝ) (f : ℕ → ℝ) : F.L (c • f) = c * F.L f := by
  unfold L; rw [mul_sum]; refine sum_congr rfl fun m _ => ?_; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem L_sub (f g : ℕ → ℝ) : F.L (f - g) = F.L f - F.L g := by
  unfold L; rw [← sum_sub_distrib]; refine sum_congr rfl fun m _ => ?_; simp only [Pi.sub_apply]; ring

theorem L_v : F.L F.v = 1 := F.Lv

theorem L_P (f : ℕ → ℝ) : F.L (F.P f) = 0 := by unfold P; rw [L_sub, L_smul, L_v]; ring

theorem split (f : ℕ → ℝ) : f = F.L f • F.v + F.P f := by unfold P; abel

theorem pw0 (l : ℕ) : 0 < pw F.σ l := pw_pos F.hσ l
theorem u0 (l : ℕ) : 0 < F.u l := lt_of_lt_of_le (F.pw0 l) (F.u_lo l)

theorem good_u {f : ℕ → ℝ} (h : Gd (pw F.σ) f) : Gd F.u f :=
  Summable.of_nonneg_of_le (fun l => mul_nonneg (F.u0 l).le (abs_nonneg _))
    (fun l => by
      have := mul_le_mul_of_nonneg_right (F.u_hi l) (abs_nonneg (f l))
      calc _ ≤ F.Cu * F.σ ^ l * |f l| := this
        _ = F.Cu * (pw F.σ l * |f l|) := by unfold pw; ring) (Summable.mul_left F.Cu h)

theorem nr_u_le {f : ℕ → ℝ} (h : Gd (pw F.σ) f) : nr F.u f ≤ F.Cu * nr (pw F.σ) f := by
  unfold nr; rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun l => ?_) (F.good_u h) (Summable.mul_left F.Cu h)
  have := mul_le_mul_of_nonneg_right (F.u_hi l) (abs_nonneg (f l))
  calc _ ≤ F.Cu * F.σ ^ l * |f l| := this
    _ = F.Cu * (pw F.σ l * |f l|) := by unfold pw; ring

theorem nr_le_u {f : ℕ → ℝ} (h : Gd (pw F.σ) f) : nr (pw F.σ) f ≤ nr F.u f :=
  Summable.tsum_le_tsum (fun l => mul_le_mul_of_nonneg_right (F.u_lo l) (abs_nonneg _)) h (F.good_u h)

theorem good_P {f : ℕ → ℝ} (h : Gd (pw F.σ) f) : Gd (pw F.σ) (F.P f) := h.sub F.pw0 (F.gv.smul _)

theorem P_zero {f : ℕ → ℝ} (h : f 0 = 0) : F.P f 0 = 0 := by
  change f 0 - F.L f * F.v 0 = 0; rw [h, F.v0]; ring

theorem size_le {f : ℕ → ℝ} (h : Gd (pw F.σ) f) :
    nr (pw F.σ) f ≤ |F.L f| * F.Vs + nr F.u (F.P f) := by
  conv_lhs => rw [F.split f]
  refine (nr_add_le F.pw0 (F.gv.smul _) (F.good_P h)).trans (add_le_add ?_ (F.nr_le_u (F.good_P h)))
  rw [nr_smul]; exact mul_le_mul_of_nonneg_left F.hVs (abs_nonneg _)

theorem B0 : 0 ≤ F.B := (nr_nonneg F.pw0).trans F.hB
theorem Vs0 : 0 ≤ F.Vs := (nr_nonneg F.pw0).trans F.hVs
theorem Vu0 : 0 ≤ F.Vu := (nr_nonneg F.u0).trans F.hVu
theorem R0 : 0 ≤ F.R := (add_nonneg (mul_nonneg F.hrx F.Vs0) F.hry).trans F.hR
theorem c0 : 0 ≤ κ / F.σ := div_nonneg F.hκ.le (by linarith [F.hσ])
theorem q0 : 0 < F.qb - F.e0 := sub_pos.2 F.he1

theorem Qgood {f g : ℕ → ℝ} (hf : Gd (pw F.σ) f) (hg : Gd (pw F.σ) g) : Gd (pw F.σ) (Q κ f g) :=
  (Q_main F.hκ F.hσ F.hs hf hg).2.1
theorem Qle {f g : ℕ → ℝ} (hf : Gd (pw F.σ) f) (hg : Gd (pw F.σ) g) :
    nr (pw F.σ) (Q κ f g) ≤ nr (pw F.σ) f * nr (pw F.σ) g := (Q_main F.hκ F.hσ F.hs hf hg).2.2

/-- the piece `Q f g - (Q f g)₀ c` -/
noncomputable def T (f g c : ℕ → ℝ) : ℕ → ℝ := Q κ f g - Q κ f g 0 • c

omit F in
theorem T_good (F : Frame κ) {f g c : ℕ → ℝ} (hf : Gd (pw F.σ) f) (hg : Gd (pw F.σ) g) (hc : Gd (pw F.σ) c) :
    Gd (pw F.σ) (T (κ := κ) f g c) := (F.Qgood hf hg).sub F.pw0 (hc.smul _)

omit F in
theorem T_le (F : Frame κ) {f g c : ℕ → ℝ} (hf : Gd (pw F.σ) f) (hg : Gd (pw F.σ) g) (hc : Gd (pw F.σ) c)
    (h0 : g 0 = 0) {a b : ℝ} (ha : nr (pw F.σ) f ≤ a) (hb : nr (pw F.σ) c ≤ b) :
    nr (pw F.σ) (T (κ := κ) f g c) ≤ a * (1 + κ / F.σ * b) * nr (pw F.σ) g := by
  have n1 := nr_nonneg (f := f) F.pw0
  have n2 := nr_nonneg (f := g) F.pw0
  have n3 := nr_nonneg (f := c) F.pw0
  have c1 := F.c0
  have h1 := nr_sub_le F.pw0 (F.Qgood hf hg) (hc.smul (Q κ f g 0))
  rw [nr_smul] at h1
  have h2 := F.Qle hf hg
  have h3 := Q_zero_le F.hκ F.hσ F.hs hf hg h0
  have h4 : |Q κ f g 0| * nr (pw F.σ) c ≤ κ / F.σ * (a * nr (pw F.σ) g) * b := by
    refine mul_le_mul (h3.trans ?_) hb n3 (by have := n1.trans ha; positivity)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha n2) c1
  have h5 : nr (pw F.σ) f * nr (pw F.σ) g ≤ a * nr (pw F.σ) g := mul_le_mul_of_nonneg_right ha n2
  change nr (pw F.σ) (Q κ f g - Q κ f g 0 • c) ≤ _
  nlinarith

/-- the small region around the approximate limit -/
def In (b : ℕ → ℝ) : Prop :=
  Gd (pw F.σ) b ∧ b 0 = 1 ∧ |F.L (b - F.bb)| ≤ F.rx ∧ nr F.u (F.P (b - F.bb)) ≤ F.ry

variable {F}

theorem In.sub_good {b : ℕ → ℝ} (h : F.In b) : Gd (pw F.σ) (b - F.bb) := h.1.sub F.pw0 F.gbb
theorem In.sub_zero {b : ℕ → ℝ} (h : F.In b) : (b - F.bb) 0 = 0 := by
  change b 0 - F.bb 0 = 0; rw [h.2.1, F.bb0]; ring

theorem In.near {b : ℕ → ℝ} (h : F.In b) : nr (pw F.σ) (b - F.bb) ≤ F.R := by
  refine (F.size_le h.sub_good).trans (le_trans ?_ F.hR)
  exact add_le_add (mul_le_mul_of_nonneg_right h.2.2.1 F.Vs0) h.2.2.2

/-- the approximate limit plus a small error is not larger than it should be -/
theorem sum_le {f g : ℕ → ℝ} (gf : Gd (pw F.σ) f) (gg : Gd (pw F.σ) g) {r s : ℝ}
    (hf : nr (pw F.σ) (f - F.bb) ≤ r) (hg : nr (pw F.σ) (g - F.bb) ≤ s) :
    nr (pw F.σ) (f + g) ≤ 2 * F.B + r + s := by
  have e : f + g = (f - F.bb) + ((g - F.bb) + (F.bb + F.bb)) := by abel
  have g1 := gf.sub F.pw0 F.gbb
  have g2 := gg.sub F.pw0 F.gbb
  have g3 := F.gbb.add F.pw0 F.gbb
  rw [e]
  have h1 := nr_add_le F.pw0 g1 (g2.add F.pw0 g3)
  have h2 := nr_add_le F.pw0 g2 g3
  have h3 := nr_add_le F.pw0 F.gbb F.gbb
  linarith [F.hB]

theorem self_zero : nr (pw F.σ) (F.bb - F.bb) ≤ 0 := by
  rw [sub_self]; unfold nr; simp

/-- difference of two squares -/
theorem Q_diff {f g : ℕ → ℝ} (gf : Gd (pw F.σ) f) (gg : Gd (pw F.σ) g) :
    Q κ f f - Q κ g g = Q κ (f + g) (f - g) := by
  have h1 := Q_add_left F.hκ F.hσ F.hs gf gg (gf.sub F.pw0 gg)
  have h2 : ∀ a, Gd (pw F.σ) a → Q κ a (f - g) = Q κ a f - Q κ a g := by
    intro a ha
    have := Q_add_right F.hκ F.hσ F.hs ha gf (gg.smul (-1))
    rw [Q_smul_right, neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
    exact this
  rw [h1, h2 f gf, h2 g gg, Q_comm g f]; abel

theorem In.q_near {b : ℕ → ℝ} (h : F.In b) : |Q κ b b 0 - F.qb| ≤ F.e0 := by
  have h1 := congrFun (Q_diff h.1 F.gbb) 0
  have h2 := Q_zero_le F.hκ F.hσ F.hs (h.1.add F.pw0 F.gbb) h.sub_good h.sub_zero
  have h3 := sum_le h.1 F.gbb h.near (self_zero (F := F))
  have c1 := F.c0
  have h4 : nr (pw F.σ) (b + F.bb) * nr (pw F.σ) (b - F.bb) ≤ (2 * F.B + F.R) * F.R :=
    mul_le_mul (by linarith) h.near (nr_nonneg F.pw0) (by linarith [F.B0, F.R0])
  have h5 : |Q κ b b 0 - Q κ F.bb F.bb 0| ≤ κ / F.σ * ((2 * F.B + F.R) * F.R) := by
    have e : Q κ b b 0 - Q κ F.bb F.bb 0 = Q κ (b + F.bb) (b - F.bb) 0 := h1
    rw [e]; exact h2.trans (mul_le_mul_of_nonneg_left h4 c1)
  have := abs_add_le (Q κ b b 0 - Q κ F.bb F.bb 0) (Q κ F.bb F.bb 0 - F.qb)
  rw [sub_add_sub_cancel] at this
  linarith [F.res_q, F.he0]

theorem In.q_pos {b : ℕ → ℝ} (h : F.In b) : F.qb - F.e0 ≤ Q κ b b 0 := by
  linarith [(abs_le.1 h.q_near).1]

theorem In.step_zero {b : ℕ → ℝ} (h : F.In b) : step κ b 0 = 1 := by
  have := h.q_pos; have := F.q0
  change 1 / Q κ b b 0 * Q κ b b 0 = 1
  rw [one_div, inv_mul_cancel₀ (by linarith)]

theorem In.step_good {b : ℕ → ℝ} (h : F.In b) : Gd (pw F.σ) (step κ b) := (F.Qgood h.1 h.1).smul _

/-- one step from the region, compared with the approximate limit -/
theorem In.step_sub {b : ℕ → ℝ} (h : F.In b) : step κ b - F.bb
    = (1 / Q κ b b 0) • (T (κ := κ) (b + F.bb) (b - F.bb) F.bb + T (κ := κ) F.bb F.bb F.bb) := by
  have h1 := h.q_pos; have h2 := F.q0
  have h3 : Q κ b b 0 ≠ 0 := by linarith
  have h4 := Q_diff h.1 F.gbb
  have h5 := congrFun h4 0
  unfold T
  rw [← h4]
  have h6 : Q κ (b + F.bb) (b - F.bb) 0 = Q κ b b 0 - Q κ F.bb F.bb 0 := h5.symm
  funext m
  simp only [step, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp; ring

theorem In.step_near {b : ℕ → ℝ} (h : F.In b) : nr (pw F.σ) (step κ b - F.bb) ≤ F.eN := by
  rw [h.step_sub, nr_smul]
  have h1 := h.q_pos; have h2 := F.q0
  have g1 := T_good F (h.1.add F.pw0 F.gbb) h.sub_good F.gbb
  have g2 := T_good F F.gbb F.gbb F.gbb
  have h3 := nr_add_le F.pw0 g1 g2
  have h4 := T_le F (h.1.add F.pw0 F.gbb) h.sub_good F.gbb h.sub_zero
    (a := 2 * F.B + F.R) (by linarith [sum_le h.1 F.gbb h.near (self_zero (F := F))]) F.hB
  have h5 : nr (pw F.σ) (T (κ := κ) F.bb F.bb F.bb) ≤ F.rs := F.res_s
  have B0 := F.B0; have R0 := F.R0; have c1 := F.c0
  have h6 : (2 * F.B + F.R) * (1 + κ / F.σ * F.B) * nr (pw F.σ) (b - F.bb)
      ≤ (2 * F.B + F.R) * (1 + κ / F.σ * F.B) * F.R :=
    mul_le_mul_of_nonneg_left h.near (by positivity)
  refine le_trans ?_ F.heN
  rw [abs_of_nonneg (by have : 0 < Q κ b b 0 := by linarith
                        positivity), div_mul_eq_mul_div, one_mul]
  refine div_le_div₀ ?_ (by linarith) h2 h1
  have : 0 ≤ F.rs := (nr_nonneg F.pw0).trans h5
  positivity

/-- The main estimate: the change of the difference of two magnets in one doubling. -/
theorem main {b b' c δ : ℕ → ℝ} (hb : F.In b) (hb' : F.In b') (gc : Gd (pw F.σ) c)
    (hc : nr (pw F.σ) (c - F.bb) ≤ F.eN) (gδ : Gd (pw F.σ) δ) (δ0 : δ 0 = 0) :
    |F.L ((1 / Q κ b b 0) • T (κ := κ) (b + b') δ c) - F.lam * F.L δ|
        ≤ F.axx * |F.L δ| + F.axy * nr F.u (F.P δ)
      ∧ nr F.u (F.P ((1 / Q κ b b 0) • T (κ := κ) (b + b') δ c))
        ≤ F.ayy * nr F.u (F.P δ) + F.ayx * |F.L δ| := by
  set q := Q κ b b 0 with hq
  have q1 := hb.q_pos; have q2 := F.q0
  have q3 : 0 < q := by linarith
  have c1 := F.c0; have B0 := F.B0; have R0 := F.R0; have eN0 : 0 ≤ F.eN := (nr_nonneg F.pw0).trans hc
  have Nδ0 := nr_nonneg (f := δ) F.pw0
  -- the linear part and the error
  let M : (ℕ → ℝ) → ℕ → ℝ := fun f => (2 / F.qb) • (Q κ F.bb f - Q κ F.bb f 0 • F.bb)
  let G := b + b' - (F.bb + F.bb)
  have gsum := hb.1.add F.pw0 hb'.1
  have gbb2 := F.gbb.add F.pw0 F.gbb
  have gG : Gd (pw F.σ) G := gsum.sub F.pw0 gbb2
  let Err : ℕ → ℝ := (1 / q) • (T (κ := κ) G δ F.bb - Q κ (b + b') δ 0 • (c - F.bb))
    + (1 / q - 1 / F.qb) • T (κ := κ) (F.bb + F.bb) δ F.bb
  have gcb := gc.sub F.pw0 F.gbb
  have gErr1 : Gd (pw F.σ) (T (κ := κ) G δ F.bb - Q κ (b + b') δ 0 • (c - F.bb)) :=
    (T_good F gG gδ F.gbb).sub F.pw0 (gcb.smul _)
  have gErr : Gd (pw F.σ) Err := (gErr1.smul _).add F.pw0 ((T_good F gbb2 gδ F.gbb).smul _)
  have eD : (1 / q) • T (κ := κ) (b + b') δ c = M δ + Err := by
    have s1 : Q κ (b + b') δ = Q κ G δ + Q κ (F.bb + F.bb) δ := by
      rw [← Q_add_left F.hκ F.hσ F.hs gG gbb2 gδ]; congr 1; exact (sub_add_cancel _ _).symm
    have s2 : Q κ (F.bb + F.bb) δ = Q κ F.bb δ + Q κ F.bb δ := Q_add_left F.hκ F.hσ F.hs F.gbb F.gbb gδ
    have hqb := F.hqb.ne'
    have hq0 := q3.ne'
    funext m
    have s1m := congrFun s1 m; have s2m := congrFun s2 m
    have s10 := congrFun s1 0; have s20 := congrFun s2 0
    simp only [Pi.add_apply] at s1m s2m s10 s20
    simp only [M, Err, T, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [s1m, s2m, s10, s20]; field_simp; ring
  have G_le : nr (pw F.σ) G ≤ 2 * F.R := by
    have e : G = (b - F.bb) + (b' - F.bb) := by simp only [G]; abel
    rw [e]; linarith [nr_add_le F.pw0 hb.sub_good hb'.sub_good, hb.near, hb'.near]
  have sum_b : nr (pw F.σ) (b + b') ≤ 2 * F.B + 2 * F.R := by
    linarith [sum_le hb.1 hb'.1 hb.near hb'.near]
  have Err_le : nr (pw F.σ) Err ≤ F.E * nr (pw F.σ) δ := by
    have t1 := T_le F gG gδ F.gbb δ0 G_le F.hB
    have t2 := T_le F gbb2 gδ F.gbb δ0 (a := 2 * F.B) (by linarith [nr_add_le F.pw0 F.gbb F.gbb, F.hB]) F.hB
    have t3 := Q_zero_le F.hκ F.hσ F.hs gsum gδ δ0
    have t4 : |Q κ (b + b') δ 0| * nr (pw F.σ) (c - F.bb)
        ≤ κ / F.σ * ((2 * F.B + 2 * F.R) * nr (pw F.σ) δ) * F.eN := by
      refine mul_le_mul (t3.trans ?_) hc (nr_nonneg F.pw0) (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sum_b Nδ0) c1
    have t5 := nr_add_le F.pw0 (gErr1.smul (1 / q)) ((T_good F gbb2 gδ F.gbb).smul (1 / q - 1 / F.qb))
    have t6 := nr_sub_le F.pw0 (T_good F gG gδ F.gbb) (gcb.smul (Q κ (b + b') δ 0))
    rw [nr_smul, nr_smul] at t5; rw [nr_smul] at t6
    have q4 : |1 / q| ≤ 1 / (F.qb - F.e0) := by
      rw [abs_of_pos (by positivity)]; exact one_div_le_one_div_of_le q2 q1
    have q5 : |1 / q - 1 / F.qb| ≤ F.e0 / (F.qb * (F.qb - F.e0)) := by
      have hqb := F.hqb
      rw [div_sub_div _ _ q3.ne' hqb.ne', one_mul, mul_one, abs_div, abs_of_pos (mul_pos q3 hqb)]
      have := hb.q_near
      rw [abs_sub_comm] at this
      refine div_le_div₀ ((abs_nonneg _).trans this) this (by positivity) ?_
      rw [mul_comm q]; exact mul_le_mul_of_nonneg_left q1 hqb.le
    have t7 : |1 / q| * nr (pw F.σ) (T (κ := κ) G δ F.bb - Q κ (b + b') δ 0 • (c - F.bb))
        ≤ 1 / (F.qb - F.e0) * ((2 * F.R * (1 + κ / F.σ * F.B) + κ / F.σ * (2 * F.B + 2 * F.R) * F.eN)
          * nr (pw F.σ) δ) := by
      refine mul_le_mul q4 (by linarith) (nr_nonneg F.pw0) (by positivity)
    have t8 : |1 / q - 1 / F.qb| * nr (pw F.σ) (T (κ := κ) (F.bb + F.bb) δ F.bb)
        ≤ F.e0 / (F.qb * (F.qb - F.e0)) * (2 * F.B * (1 + κ / F.σ * F.B) * nr (pw F.σ) δ) :=
      mul_le_mul q5 t2 (nr_nonneg F.pw0) ((abs_nonneg _).trans q5)
    have t9 := mul_le_mul_of_nonneg_right F.hE Nδ0
    calc nr (pw F.σ) Err ≤ _ := t5
      _ ≤ _ := add_le_add t7 t8
      _ = ((2 * F.R * (1 + κ / F.σ * F.B) + κ / F.σ * (2 * F.B + 2 * F.R) * F.eN) / (F.qb - F.e0)
          + F.e0 / (F.qb * (F.qb - F.e0)) * (2 * F.B * (1 + κ / F.σ * F.B))) * nr (pw F.σ) δ := by ring
      _ ≤ _ := t9
  -- coordinates
  set x := F.L δ with hx
  set y := F.P δ with hy
  have gy : Gd (pw F.σ) y := F.good_P gδ
  have y0 : y 0 = 0 := F.P_zero δ0
  have Ly : F.L y = 0 := F.L_P δ
  have Y0 := nr_nonneg (f := y) F.u0
  have size : nr (pw F.σ) δ ≤ |x| * F.Vs + nr F.u y := F.size_le gδ
  let ρ := M F.v - F.lam • F.v
  have gM : ∀ f, Gd (pw F.σ) f → Gd (pw F.σ) (M f) := fun f hf =>
    ((F.Qgood F.gbb hf).sub F.pw0 (F.gbb.smul _)).smul _
  have gρ : Gd (pw F.σ) ρ := (gM _ F.gv).sub F.pw0 (F.gv.smul _)
  have eM : M δ = x • (F.lam • F.v + ρ) + M y := by
    have s1 : Q κ F.bb δ = x • Q κ F.bb F.v + Q κ F.bb y := by
      rw [← Q_smul_right, ← Q_add_right F.hκ F.hσ F.hs F.gbb (F.gv.smul _) gy]
      congr 1; exact F.split δ
    funext m
    have s1m := congrFun s1 m; have s10 := congrFun s1 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at s1m s10
    simp only [M, ρ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [s1m, s10]; ring
  have m1 : nr F.u (M y) ≤ F.ν * nr F.u y := F.main_u y gy y0 Ly
  have m2 : |F.L (M y)| ≤ F.ε * nr F.u y := F.main_l y gy y0 Ly
  have r1 : nr F.u ρ ≤ F.Nρ := F.vec_u
  have r2 : |F.L ρ| ≤ F.lρ := F.vec_l
  have r3 : |F.L Err| ≤ F.Ls * (F.E * (|x| * F.Vs + nr F.u y)) :=
    (F.hLs Err gErr).trans (mul_le_mul_of_nonneg_left
      (Err_le.trans (mul_le_mul_of_nonneg_left size F.hE0)) F.hLs0)
  have r4 : nr F.u Err ≤ F.Cu * (F.E * (|x| * F.Vs + nr F.u y)) :=
    (F.nr_u_le gErr).trans (mul_le_mul_of_nonneg_left
      (Err_le.trans (mul_le_mul_of_nonneg_left size F.hE0)) F.hCu)
  have eL : F.L ((1 / q) • T (κ := κ) (b + b') δ c) - F.lam * x
      = x * F.L ρ + F.L (M y) + F.L Err := by
    rw [eD, L_add, eM, L_add, L_smul, L_add, L_smul, L_v]; ring
  have x_abs := abs_nonneg x
  have est1 : |F.L ((1 / q) • T (κ := κ) (b + b') δ c) - F.lam * x|
      ≤ (F.lρ + F.Ls * F.E * F.Vs) * |x| + (F.ε + F.Ls * F.E) * nr F.u y := by
    rw [eL]
    have h1 := abs_add_three (x * F.L ρ) (F.L (M y)) (F.L Err)
    have h2 : |x * F.L ρ| ≤ |x| * F.lρ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left r2 x_abs
    linarith
  refine ⟨est1.trans (add_le_add (mul_le_mul_of_nonneg_right F.haxx x_abs)
    (mul_le_mul_of_nonneg_right F.haxy Y0)), ?_⟩
  set x' := F.L ((1 / q) • T (κ := κ) (b + b') δ c) with hx'
  have eP : F.P ((1 / q) • T (κ := κ) (b + b') δ c)
      = (x • ρ + M y) + (Err + (-(x' - F.lam * x)) • F.v) := by
    unfold P; rw [← hx', eD, eM]
    funext m; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [eP]
  have g1 := (F.good_u gρ).smul x
  have g2 := F.good_u (gM y gy)
  have g3 := F.good_u gErr
  have g4 := (F.good_u F.gv).smul (-(x' - F.lam * x))
  have h1 := nr_add_le F.u0 (g1.add F.u0 g2) (g3.add F.u0 g4)
  have h2 := nr_add_le F.u0 g1 g2
  have h3 := nr_add_le F.u0 g3 g4
  rw [nr_smul] at h2 h3
  rw [abs_neg] at h3
  have h4 : |x| * nr F.u ρ ≤ |x| * F.Nρ := mul_le_mul_of_nonneg_left r1 x_abs
  have h5 : |x' - F.lam * x| * nr F.u F.v
      ≤ ((F.lρ + F.Ls * F.E * F.Vs) * |x| + (F.ε + F.Ls * F.E) * nr F.u y) * F.Vu :=
    mul_le_mul est1 F.hVu (nr_nonneg F.u0) ((abs_nonneg _).trans est1)
  have h6 := mul_le_mul_of_nonneg_right F.hayy Y0
  have h7 := mul_le_mul_of_nonneg_right F.hayx x_abs
  nlinarith

end Frame
end Dyson

end

/-! ## 6. Critical temperatures and the common limit -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson
namespace Frame

variable {κ : ℝ} {F : Frame κ}

theorem in_bb : F.In F.bb := by
  have z : F.bb - F.bb = 0 := sub_self _
  have L0 : F.L (0 : ℕ → ℝ) = 0 := by unfold L; simp
  refine ⟨F.gbb, F.bb0, ?_, ?_⟩
  · rw [z, L0, abs_zero]; exact F.hrx
  · rw [z]; unfold P; rw [L0, zero_smul, sub_zero]
    have : nr F.u (0 : ℕ → ℝ) = 0 := by unfold nr; simp
    rw [this]; exact F.hry

theorem T_diff {b b' : ℕ → ℝ} (h : F.In b) (h' : F.In b') : step κ b - step κ b'
    = (1 / Q κ b b 0) • T (κ := κ) (b + b') (b - b') (step κ b') := by
  have h1 := h.q_pos; have h1' := h'.q_pos; have h2 := F.q0
  have h3 : Q κ b b 0 ≠ 0 := by linarith
  have h3' : Q κ b' b' 0 ≠ 0 := by linarith
  have h4 := Q_diff h.1 h'.1
  have h5 := congrFun h4 0
  unfold T
  rw [← h4]
  have h6 : Q κ (b + b') (b - b') 0 = Q κ b b 0 - Q κ b' b' 0 := h5.symm
  funext m
  simp only [step, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp; ring

/-- In one doubling the difference of two magnets grows only in one direction. -/
theorem contract {b b' : ℕ → ℝ} (h : F.In b) (h' : F.In b') :
    |F.L (step κ b - step κ b') - F.lam * F.L (b - b')|
        ≤ F.axx * |F.L (b - b')| + F.axy * nr F.u (F.P (b - b'))
      ∧ nr F.u (F.P (step κ b - step κ b'))
        ≤ F.ayy * nr F.u (F.P (b - b')) + F.ayx * |F.L (b - b')| := by
  rw [T_diff h h']
  refine main h h' h'.step_good h'.step_near (h.1.sub F.pw0 h'.1) ?_
  change b 0 - b' 0 = 0; rw [h.2.1, h'.2.1]; ring

theorem axy0 : 0 ≤ F.axy := le_trans (add_nonneg F.hε (mul_nonneg F.hLs0 F.hE0)) F.haxy
theorem axx0 : 0 ≤ F.axx := by
  refine le_trans (add_nonneg ((abs_nonneg _).trans F.vec_l) ?_) F.haxx
  exact mul_nonneg (mul_nonneg F.hLs0 F.hE0) F.Vs0
theorem ayy0 : 0 ≤ F.ayy := by
  refine le_trans ?_ F.hayy
  have := F.Vu0; have := F.hν; have := F.hCu; have := F.hE0; have := F.hε; have := F.hLs0
  positivity
theorem ayx0 : 0 ≤ F.ayx := by
  refine le_trans ?_ F.hayx
  have := F.Vu0; have := F.hCu; have := F.hE0; have := F.hLs0; have := F.Vs0
  have h1 := (nr_nonneg F.u0).trans F.vec_u
  have h2 := (abs_nonneg _).trans F.vec_l
  positivity

/-- One step from the region: the growing coordinate, and the size of the rest. -/
theorem step_from_sharp {b : ℕ → ℝ} (h : F.In b) :
    |F.L (step κ b - F.bb) - F.lam * F.L (b - F.bb)|
        ≤ F.axx * |F.L (b - F.bb)| + F.axy * F.ry + F.resx
      ∧ nr F.u (F.P (step κ b - F.bb)) ≤ F.ayy * nr F.u (F.P (b - F.bb)) + F.ayx * |F.L (b - F.bb)| + F.resy := by
  have eN0 : 0 ≤ F.eN := (nr_nonneg F.pw0).trans h.step_near
  have m := main h in_bb F.gbb ((self_zero (F := F)).trans eN0) h.sub_good h.sub_zero
  have h1 := h.q_pos; have h2 := F.q0
  have q3 : 0 < Q κ b b 0 := by linarith
  have w1 : |F.L (T (κ := κ) F.bb F.bb F.bb)| ≤ F.rl := F.res_l
  have w2 : nr F.u (T (κ := κ) F.bb F.bb F.bb) ≤ F.ru := F.res_u
  have gw := T_good F F.gbb F.gbb F.gbb
  have q4 : |1 / Q κ b b 0| ≤ 1 / (F.qb - F.e0) := by
    rw [abs_of_pos (by positivity)]; exact one_div_le_one_div_of_le h2 h1
  have w3 : |F.L ((1 / Q κ b b 0) • T (κ := κ) F.bb F.bb F.bb)| ≤ F.rl / (F.qb - F.e0) := by
    rw [L_smul, abs_mul]
    calc _ ≤ 1 / (F.qb - F.e0) * F.rl := mul_le_mul q4 w1 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have g1 := (T_good F (h.1.add F.pw0 F.gbb) h.sub_good F.gbb).smul (1 / Q κ b b 0)
  have g2 := gw.smul (1 / Q κ b b 0)
  have e : step κ b - F.bb = (1 / Q κ b b 0) • T (κ := κ) (b + F.bb) (b - F.bb) F.bb
      + (1 / Q κ b b 0) • T (κ := κ) F.bb F.bb F.bb := by rw [h.step_sub, smul_add]
  have x0 := abs_nonneg (F.L (b - F.bb))
  have Y0 := nr_nonneg (f := F.P (b - F.bb)) F.u0
  constructor
  · rw [e, L_add]
    have t := abs_add_le (F.L ((1 / Q κ b b 0) • T (κ := κ) (b + F.bb) (b - F.bb) F.bb)
      - F.lam * F.L (b - F.bb)) (F.L ((1 / Q κ b b 0) • T (κ := κ) F.bb F.bb F.bb))
    have t2 : F.axy * nr F.u (F.P (b - F.bb)) ≤ F.axy * F.ry := mul_le_mul_of_nonneg_left h.2.2.2 axy0
    rw [show F.L ((1 / Q κ b b 0) • T (κ := κ) (b + F.bb) (b - F.bb) F.bb)
      + F.L ((1 / Q κ b b 0) • T (κ := κ) F.bb F.bb F.bb) - F.lam * F.L (b - F.bb)
      = F.L ((1 / Q κ b b 0) • T (κ := κ) (b + F.bb) (b - F.bb) F.bb) - F.lam * F.L (b - F.bb)
        + F.L ((1 / Q κ b b 0) • T (κ := κ) F.bb F.bb F.bb) by ring]
    linarith [m.1, F.hresx]
  · have eP : F.P (step κ b - F.bb) = F.P ((1 / Q κ b b 0) • T (κ := κ) (b + F.bb) (b - F.bb) F.bb)
        + F.P ((1 / Q κ b b 0) • T (κ := κ) F.bb F.bb F.bb) := by
      rw [e]; unfold P; rw [L_add, add_smul]; abel
    rw [eP]
    have t := nr_add_le F.u0 (F.good_u (F.good_P g1)) (F.good_u (F.good_P g2))
    have t3 : nr F.u (F.P ((1 / Q κ b b 0) • T (κ := κ) F.bb F.bb F.bb)) ≤ F.resy := by
      refine le_trans ?_ F.hresy
      have s1 := nr_sub_le F.u0 (F.good_u g2)
        ((F.good_u F.gv).smul (F.L ((1 / Q κ b b 0) • T (κ := κ) F.bb F.bb F.bb)))
      rw [nr_smul, nr_smul] at s1
      have s2 : |1 / Q κ b b 0| * nr F.u (T (κ := κ) F.bb F.bb F.bb) ≤ F.ru / (F.qb - F.e0) := by
        calc _ ≤ 1 / (F.qb - F.e0) * F.ru := mul_le_mul q4 w2 (nr_nonneg F.u0) (by positivity)
          _ = _ := by ring
      have s3 : |F.L ((1 / Q κ b b 0) • T (κ := κ) F.bb F.bb F.bb)| * nr F.u F.v
          ≤ F.rl / (F.qb - F.e0) * F.Vu := mul_le_mul w3 F.hVu (nr_nonneg F.u0) ((abs_nonneg _).trans w3)
      unfold P; linarith
    linarith [m.2]

theorem step_from {b : ℕ → ℝ} (h : F.In b) :
    |F.L (step κ b - F.bb) - F.lam * F.L (b - F.bb)|
        ≤ F.axx * |F.L (b - F.bb)| + F.axy * F.ry + F.resx
      ∧ nr F.u (F.P (step κ b - F.bb)) ≤ F.ry := by
  have s := step_from_sharp h
  have t4 : F.ayy * nr F.u (F.P (b - F.bb)) ≤ F.ayy * F.ry := mul_le_mul_of_nonneg_left h.2.2.2 ayy0
  have t5 : F.ayx * |F.L (b - F.bb)| ≤ F.ayx * F.rx := mul_le_mul_of_nonneg_left h.2.2.1 ayx0
  exact ⟨s.1, by linarith [s.2, F.hinv]⟩

theorem step_in {b : ℕ → ℝ} (h : F.In b) (hx : |F.L (step κ b - F.bb)| ≤ F.rx) : F.In (step κ b) :=
  ⟨h.step_good, h.step_zero, hx, (step_from h).2⟩

/-- Two magnets that stay in the region forever become equal, exponentially fast. -/
theorem same_limit_size {a q μ : ℝ} (ha : 0 < a) (hq : F.ayy + F.ayx * a ≤ q) (hq1 : q < 1) (hμ : 1 < μ)
    (hμ' : μ + F.axy / a ≤ F.lam - F.axx) {b b' : ℕ → ℕ → ℝ} (hb : ∀ n, F.In (b n)) (hb' : ∀ n, F.In (b' n))
    (sb : ∀ n, b (n + 1) = step κ (b n)) (sb' : ∀ n, b' (n + 1) = step κ (b' n)) :
    ∀ n, nr (pw F.σ) (b n - b' n) ≤ (a * F.Vs + 1) * (2 * F.ry) * q ^ n := by
  let X : ℕ → ℝ := fun n => |F.L (b n - b' n)|
  let Y : ℕ → ℝ := fun n => nr F.u (F.P (b n - b' n))
  have hY : ∀ n, 0 ≤ Y n := fun n => nr_nonneg F.u0
  have gd : ∀ n, Gd (pw F.σ) (b n - b' n) := fun n => (hb n).1.sub F.pw0 (hb' n).1
  have h1 : ∀ n, (F.lam - F.axx) * X n - F.axy * Y n ≤ X (n + 1) := by
    intro n
    have h := (contract (hb n) (hb' n)).1
    rw [← sb, ← sb'] at h
    have h2 := abs_sub_abs_le_abs_sub (F.lam * F.L (b n - b' n)) (F.L (b (n + 1) - b' (n + 1)))
    rw [abs_sub_comm (F.lam * _), abs_mul] at h2
    have h3 : F.lam * |F.L (b n - b' n)| ≤ |F.lam| * |F.L (b n - b' n)| :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
    change (F.lam - F.axx) * |F.L (b n - b' n)| - F.axy * nr F.u (F.P (b n - b' n))
      ≤ |F.L (b (n + 1) - b' (n + 1))|
    linarith
  have h2 : ∀ n, Y (n + 1) ≤ F.ayy * Y n + F.ayx * X n := by
    intro n
    have h := (contract (hb n) (hb' n)).2
    rw [← sb, ← sb'] at h; exact h
  have eq1 : ∀ n, b n - b' n = (b n - F.bb) - (b' n - F.bb) := fun n => by abel
  have hbd : ∀ n, X n ≤ 2 * F.rx := by
    intro n
    change |F.L (b n - b' n)| ≤ _
    rw [eq1, L_sub]
    have := abs_sub (F.L (b n - F.bb)) (F.L (b' n - F.bb))
    linarith [(hb n).2.2.1, (hb' n).2.2.1]
  have hY0 : Y 0 ≤ 2 * F.ry := by
    change nr F.u (F.P (b 0 - b' 0)) ≤ _
    have e : F.P (b 0 - b' 0) = F.P (b 0 - F.bb) - F.P (b' 0 - F.bb) := by
      rw [eq1]; unfold P; rw [L_sub (F := F) (b 0 - F.bb), sub_smul]; abel
    rw [e]
    have := nr_sub_le F.u0 (F.good_u (F.good_P (hb 0).sub_good)) (F.good_u (F.good_P (hb' 0).sub_good))
    linarith [(hb 0).2.2.2, (hb' 0).2.2.2]
  obtain ⟨k1, k2⟩ := cone hY axy0 ayx0 ayy0 h1 h2 hbd ha hq hq1 hμ hμ'
  intro n
  have q0 : 0 ≤ q := le_trans (add_nonneg ayy0 (mul_nonneg ayx0 ha.le)) hq
  have c2 := F.size_le (gd n)
  have c5 : X n * F.Vs ≤ a * Y n * F.Vs := mul_le_mul_of_nonneg_right (k1 n) F.Vs0
  have c6 : Y n ≤ q ^ n * (2 * F.ry) := (k2 n).trans (mul_le_mul_of_nonneg_left hY0 (by positivity))
  have c7 : (a * F.Vs + 1) * Y n ≤ (a * F.Vs + 1) * (q ^ n * (2 * F.ry)) :=
    mul_le_mul_of_nonneg_left c6 (by have := F.Vs0; positivity)
  have c8 : |F.L (b n - b' n)| * F.Vs + nr F.u (F.P (b n - b' n)) = X n * F.Vs + Y n := rfl
  nlinarith

theorem same_limit {a q μ : ℝ} (ha : 0 < a) (hq : F.ayy + F.ayx * a ≤ q) (hq1 : q < 1) (hμ : 1 < μ)
    (hμ' : μ + F.axy / a ≤ F.lam - F.axx) {b b' : ℕ → ℕ → ℝ} (hb : ∀ n, F.In (b n)) (hb' : ∀ n, F.In (b' n))
    (sb : ∀ n, b (n + 1) = step κ (b n)) (sb' : ∀ n, b' (n + 1) = step κ (b' n)) (l : ℕ) :
    ∀ n, |b n l - b' n l| ≤ (a * F.Vs + 1) * (2 * F.ry) * q ^ n := by
  intro n
  have c1 := coord F.pw0 ((hb n).1.sub F.pw0 (hb' n).1) l
  have c3 : 1 ≤ pw F.σ l := by unfold pw; exact one_le_pow₀ F.hσ
  have c4 : |b n l - b' n l| ≤ pw F.σ l * |(b n - b' n) l| := by
    change |b n l - b' n l| ≤ pw F.σ l * |b n l - b' n l|
    nlinarith [abs_nonneg (b n l - b' n l)]
  exact (c4.trans c1).trans (same_limit_size ha hq hq1 hμ hμ' hb hb' sb sb' n)

end Frame

/-! ### The magnets -/

section magnets
variable {ι : Type} [Fintype ι] [Nonempty ι]

omit [Fintype ι] in
theorem conf_nonempty (n : ℕ) : Nonempty (Conf ι n) := by
  induction n with
  | zero => exact inferInstanceAs (Nonempty ι)
  | succ n ih => have := ih; exact inferInstanceAs (Nonempty (Conf ι n × Conf ι n))

theorem mom_zero_pos (κ : ℝ) (a : ι → ℝ) (β : ℝ) (n : ℕ) : 0 < mom κ a β n 0 := by
  have := conf_nonempty (ι := ι) n
  unfold mom; exact sum_pos (fun x _ => by simp [Real.exp_pos]) univ_nonempty

/-- the normalised moments -/
noncomputable def hh (κ : ℝ) (a : ι → ℝ) (β : ℝ) (n : ℕ) : ℕ → ℝ := (1 / mom κ a β n 0) • mom κ a β n

theorem step_smul (κ : ℝ) {c : ℝ} (hc : c ≠ 0) (f : ℕ → ℝ) : step κ (c • f) = step κ f := by
  funext m
  change 1 / Q κ (c • f) (c • f) 0 * Q κ (c • f) (c • f) m = 1 / Q κ f f 0 * Q κ f f m
  rw [Q_smul_left, Q_smul_right]
  change 1 / (c * (c * Q κ f f 0)) * (c * (c * Q κ f f m)) = _
  field_simp

theorem hh_succ {κ σ : ℝ} (hκ : 0 < κ) (hσ : 1 ≤ σ) (hs : 2 * (κ * (σ + 1)) ≤ σ) (a : ι → ℝ)
    (τ : ι ≃ ι) (h : ∀ i, a (τ i) = -a i) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    hh κ a β (n + 1) = step κ (hh κ a β n) := by
  unfold hh
  rw [step_smul κ (by have := mom_zero_pos κ a β n; positivity)]
  unfold step; rw [← mom_rec hκ hσ hs a τ h hβ n]

omit [Nonempty ι] in
theorem mom_continuous (κ : ℝ) (a : ι → ℝ) (n l : ℕ) : Continuous fun β => mom κ a β n l := by
  unfold mom; fun_prop

theorem hh_continuous (κ : ℝ) (a : ι → ℝ) (n l : ℕ) : Continuous fun β => hh κ a β n l := by
  change Continuous fun β => 1 / mom κ a β n 0 * mom κ a β n l
  exact (continuous_const.div (mom_continuous κ a n 0) fun β => (mom_zero_pos κ a β n).ne').mul
    (mom_continuous κ a n l)

/-- Between a magnet that is a little too warm and one that is a little too cold there is a critical one:
it stays in the region forever. -/
theorem critical {κ : ℝ} (F : Frame κ) (a : ι → ℝ) (τ : ι ≃ ι) (h : ∀ i, a (τ i) = -a i) {β₁ β₂ : ℝ}
    (h1 : 0 < β₁) (h12 : β₁ ≤ β₂) (n₀ : ℕ) (hin : ∀ β ∈ Set.Icc β₁ β₂, F.In (hh κ a β n₀)) {ζ μ : ℝ} (hζ : 0 < ζ)
    (hζr : ζ ≤ F.rx) (hμ : 1 < μ) (hgrow : F.axy * F.ry + F.resx ≤ (F.lam - F.axx - μ) * ζ)
    (hlo : F.L (hh κ a β₁ n₀ - F.bb) ≤ -ζ) (hhi : ζ ≤ F.L (hh κ a β₂ n₀ - F.bb)) :
    ∃ β ∈ Set.Icc β₁ β₂, ∀ n, F.In (hh κ a β (n₀ + n)) := by
  let x : ℕ → Set.Icc β₁ β₂ → ℝ := fun n β => F.L (hh κ a β.1 (n₀ + n) - F.bb)
  have hc : ∀ n, Continuous (x n) := by
    intro n
    refine continuous_finsetSum _ fun m _ => continuous_const.mul ?_
    exact ((hh_continuous κ a (n₀ + n) m).comp continuous_subtype_val).sub continuous_const
  have pos : ∀ β : Set.Icc β₁ β₂, 0 ≤ β.1 := fun β => h1.le.trans β.2.1
  have next : ∀ n (β : Set.Icc β₁ β₂), hh κ a β.1 (n₀ + (n + 1)) = step κ (hh κ a β.1 (n₀ + n)) :=
    fun n β => hh_succ F.hκ F.hσ F.hs a τ h (pos β) (n₀ + n)
  have stay : ∀ n (β : Set.Icc β₁ β₂), (∀ k ≤ n, |x k β| ≤ F.rx) → F.In (hh κ a β.1 (n₀ + n)) := by
    intro n
    induction n with
    | zero => intro β _; exact hin β.1 β.2
    | succ n ih =>
      intro β hk
      have i1 := ih β fun k hk' => hk k (by omega)
      have i2 := hk (n + 1) le_rfl
      rw [next]; refine Frame.step_in i1 ?_
      have : x (n + 1) β = F.L (step κ (hh κ a β.1 (n₀ + n)) - F.bb) := by simp only [x]; rw [next]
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
        (by change ζ ≤ -F.L (hh κ a β₁ n₀ - F.bb); linarith)
        fun n hk hx => dn n _ (fun k hk' => by simpa using hk k hk') hx
      exact ⟨n, fun k hk => by simpa using hn1 k hk, by linarith⟩)
  exact ⟨β.1, β.2, fun n => stay n β fun k _ => hβ k⟩

omit [Nonempty ι] in
/-- the mean values in terms of the normalised moments -/
theorem mean_eq (κ : ℝ) (a : ι → ℝ) (β : ℝ) (n l : ℕ) :
    mean κ a β n (fun x => (β * κ ^ n * spin a n x ^ 2) ^ l) = 2 ^ l * l ! * hh κ a β n l := by
  have e0 : ∑ x : Conf ι n, Real.exp (β * bond κ a n x) = mom κ a β n 0 := by unfold mom; simp
  unfold mean; rw [e0]
  change _ = 2 ^ l * l ! * (1 / mom κ a β n 0 * mom κ a β n l)
  have e1 : ∑ x : Conf ι n, Real.exp (β * bond κ a n x) * (β * κ ^ n * spin a n x ^ 2) ^ l
      = 2 ^ l * l ! * mom κ a β n l := by
    unfold mom; rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
    have : (l ! : ℝ) ≠ 0 := by positivity
    rw [div_pow]; field_simp
  rw [e1]; ring

/-- There is at most one temperature with a given limit of the fluctuations. -/
theorem unique_temperature {κ : ℝ} (hκ : 0 ≤ κ) (a : ι → ℝ) (τ : ι ≃ ι) (h : ∀ i, a (τ i) = -a i) {w : ℝ}
    (hw : 0 < w) {β β' : ℝ} (hβ : 0 < β) (hβ' : 0 < β')
    (l1 : Tendsto (fun n => mean κ a β n fun x => (β * κ ^ n * spin a n x ^ 2) ^ 1) atTop (𝓝 w))
    (l2 : Tendsto (fun n => mean κ a β' n fun x => (β' * κ ^ n * spin a n x ^ 2) ^ 1) atTop (𝓝 w)) :
    β = β' := by
  have key : ∀ β β' : ℝ, 0 < β → β < β' →
      Tendsto (fun n => mean κ a β n fun x => (β * κ ^ n * spin a n x ^ 2) ^ 1) atTop (𝓝 w) →
      Tendsto (fun n => mean κ a β' n fun x => (β' * κ ^ n * spin a n x ^ 2) ^ 1) atTop (𝓝 w) → False := by
    intro β β' hβ hlt l1 l2
    have scale : ∀ b : ℝ, ∀ n, mean κ a b n (fun x => (b * κ ^ n * spin a n x ^ 2) ^ 1)
        = b * (κ ^ n * mean κ a b n fun x => (spin a n x ^ 2) ^ 1) := by
      intro b n; unfold mean
      rw [show b * (κ ^ n * ((∑ x : Conf ι n, Real.exp (b * bond κ a n x) * (spin a n x ^ 2) ^ 1)
        / ∑ x : Conf ι n, Real.exp (b * bond κ a n x)))
        = (b * κ ^ n * ∑ x : Conf ι n, Real.exp (b * bond κ a n x) * (spin a n x ^ 2) ^ 1)
        / ∑ x : Conf ι n, Real.exp (b * bond κ a n x) by ring, mul_sum]
      congr 1; refine sum_congr rfl fun x _ => ?_; ring
    have l3 : Tendsto (fun n => β' / β * mean κ a β n fun x => (β * κ ^ n * spin a n x ^ 2) ^ 1)
        atTop (𝓝 (β' / β * w)) := l1.const_mul _
    have h4 : β' / β * w ≤ w := by
      refine le_of_tendsto_of_tendsto' l3 l2 fun n => ?_
      rw [scale, scale]
      have m := mean_mono hκ a τ h hβ.le hlt.le n 1
      have : β' / β * (β * (κ ^ n * mean κ a β n fun x => (spin a n x ^ 2) ^ 1))
          = β' * (κ ^ n * mean κ a β n fun x => (spin a n x ^ 2) ^ 1) := by field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m (by positivity)) (hβ.trans hlt).le
    have h5 : 1 < β' / β := (one_lt_div hβ).2 hlt
    nlinarith
  rcases lt_trichotomy β β' with h | h | h
  · exact (key β β' hβ h l1 l2).elim
  · exact h
  · exact (key β' β hβ' h l2 l1).elim

end magnets
end Dyson

end

/-! ## 7. Exponential convergence, finite time, products -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson

/-! ### Limits of sequences that converge exponentially -/

theorem geom_zero {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) (A : ℝ) : Tendsto (fun n : ℕ => A * q ^ n) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).const_mul A

theorem nr_sub_comm (w f g : ℕ → ℝ) : nr w (f - g) = nr w (g - f) := by
  unfold nr; congr 1; funext l
  change w l * |f l - g l| = w l * |g l - f l|
  rw [abs_sub_comm]

/-- The weighted space of sequences is complete. -/
theorem complete {w : ℕ → ℝ} (hw : ∀ l, 0 < w l) {f : ℕ → ℕ → ℝ} (gf : ∀ n, Gd w (f n)) {C q : ℝ}
    (hq0 : 0 ≤ q) (hq : q < 1) (h : ∀ n, nr w (f (n + 1) - f n) ≤ C * q ^ n) :
    ∃ g, Gd w g ∧ ∀ n, nr w (f n - g) ≤ C / (1 - q) * q ^ n := by
  have q1 : 0 < 1 - q := by linarith
  have p : ∀ l n, |f (n + 1) l - f n l| ≤ C / w l * q ^ n := by
    intro l n
    have c := coord hw ((gf (n + 1)).sub hw (gf n)) l
    change w l * |f (n + 1) l - f n l| ≤ _ at c
    rw [div_mul_eq_mul_div, le_div_iff₀ (hw l)]; linarith [h n]
  have lim : ∀ l, ∃ x, Tendsto (fun n => f n l) atTop (𝓝 x) := fun l =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q (C / w l) hq fun n => by
      rw [Real.dist_eq, abs_sub_comm]; exact p l n)
  choose g hg using lim
  have d : ∀ n k, nr w (f n - f (n + k)) ≤ C / (1 - q) * (q ^ n - q ^ (n + k)) := by
    intro n k
    induction k with
    | zero => simp [nr]
    | succ k ih =>
      have t := nr_add_le hw ((gf n).sub hw (gf (n + k))) ((gf (n + k)).sub hw (gf (n + (k + 1))))
      rw [sub_add_sub_cancel] at t
      have e : nr w (f (n + k) - f (n + (k + 1))) = nr w (f (n + k + 1) - f (n + k)) := nr_sub_comm _ _ _
      have h1 := h (n + k)
      have h2 : C / (1 - q) * (q ^ (n + k) - q ^ (n + (k + 1))) = C * q ^ (n + k) := by
        rw [← add_assoc, pow_succ]; field_simp
      rw [e] at t; linarith
  have C0 : 0 ≤ C := by have := (nr_nonneg hw).trans (h 0); simpa using this
  have part : ∀ n (s : Finset ℕ), ∑ l ∈ s, w l * |(f n - g) l| ≤ C / (1 - q) * q ^ n := by
    intro n s
    have t : Tendsto (fun k => ∑ l ∈ s, w l * |f n l - f (n + k) l|) atTop
        (𝓝 (∑ l ∈ s, w l * |f n l - g l|)) := by
      refine tendsto_finsetSum _ fun l _ => ((tendsto_const_nhds.sub ?_).abs).const_mul _
      have := (tendsto_add_atTop_iff_nat (f := fun k => f k l) n).2 (hg l)
      exact this.congr fun k => by rw [add_comm]
    refine le_of_tendsto' t fun k => ?_
    refine (((gf n).sub hw (gf (n + k))).sum_le_tsum s fun l _ =>
      mul_nonneg (hw l).le (abs_nonneg _)).trans ((d n k).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : 0 ≤ q ^ (n + k) := by positivity
    linarith
  have nn : ∀ n l, 0 ≤ w l * |(f n - g) l| := fun n l => mul_nonneg (hw l).le (abs_nonneg _)
  have gd : ∀ n, Gd w (f n - g) := fun n => summable_of_sum_le (nn n) (part n)
  refine ⟨g, ?_, fun n => Real.tsum_le_of_sum_le (nn n) (part n)⟩
  have := (gf 0).sub hw (gd 0); rwa [sub_sub_cancel] at this

theorem eq_of_nr {w : ℕ → ℝ} (hw : ∀ l, 0 < w l) {f g : ℕ → ℝ} (h : Gd w (f - g)) (h0 : nr w (f - g) ≤ 0) : f = g := by
  funext l
  have c := (coord hw h l).trans h0
  change w l * |f l - g l| ≤ 0 at c
  have : |f l - g l| ≤ 0 := by
    by_contra! hc
    have := mul_pos (hw l) hc; linarith
  linarith [abs_nonpos_iff.1 this]

/-! ### Two coordinates, finite time -/

/-- Once the growing direction dominates, it keeps growing. -/
theorem keep {X Y : ℕ → ℝ} {α β γ δ a μ : ℝ} {m : ℕ} (hY : ∀ n, 0 ≤ Y n) (ha : 0 < a) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (h1 : ∀ n < m, 0 < X n → α * X n - β * Y n ≤ X (n + 1))
    (h2 : ∀ n < m, 0 < X n → Y (n + 1) ≤ γ * Y n + δ * X n)
    (hμ : 0 ≤ μ) (hμ' : μ + β / a ≤ α) (hq : γ + δ * a < μ) (h0 : a * Y 0 < X 0) :
    ∀ n ≤ m, a * Y n < X n ∧ μ ^ n * X 0 ≤ X n := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨h0, by simp⟩
  | succ n ih =>
    intro hn
    obtain ⟨i1, i2⟩ := ih (by omega)
    have x0 : 0 < X 0 := lt_of_le_of_lt (mul_nonneg ha.le (hY 0)) h0
    have xn : 0 < X n := lt_of_le_of_lt (mul_nonneg ha.le (hY n)) i1
    have e1 := h1 n (by omega) xn
    have e2 := h2 n (by omega) xn
    have b1 : β * Y n ≤ β / a * X n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      calc β * Y n * a = β * (a * Y n) := by ring
        _ ≤ β * X n := mul_le_mul_of_nonneg_left i1.le hβ
    have g1 : μ * X n ≤ X (n + 1) := by
      have : (μ + β / a) * X n ≤ α * X n := mul_le_mul_of_nonneg_right hμ' xn.le
      nlinarith
    constructor
    · have t1 : a * Y (n + 1) ≤ a * (γ * Y n + δ * X n) := mul_le_mul_of_nonneg_left e2 ha.le
      have t2 : γ * (a * Y n) ≤ γ * X n := mul_le_mul_of_nonneg_left i1.le hγ
      have t3 : (γ + δ * a) * X n < μ * X n := mul_lt_mul_of_pos_right hq xn
      nlinarith
    · rw [pow_succ]
      have : μ * (μ ^ n * X 0) ≤ μ * X n := mul_le_mul_of_nonneg_left i2 hμ
      nlinarith

/-- A product of factors close to `l`. The numbers `d` (distance to the final direction) and `e` (distance to the
common limit) control how close they are. -/
theorem product {X d e : ℕ → ℝ} {l r A k k' : ℝ} {m : ℕ} (hl : 1 ≤ l) (X0 : 0 < X 0) (hA : 0 ≤ A) (hr : r < 1)
    (h1 : ∀ n < m, ∃ ρ, X (n + 1) = ρ * X n ∧ 1 ≤ ρ ∧ |ρ - l| ≤ A * d n + k' * e n)
    (h2 : ∀ n < m, d (n + 1) ≤ r * d n + k * e n) :
    ∀ n ≤ m, 0 < X n
      ∧ l ^ n * X 0 * Real.exp (-((k' + A / (1 - r) * k) * ∑ i ∈ range n, e i + A / (1 - r) * (d 0 - d n))) ≤ X n
      ∧ X n ≤ l ^ n * X 0 * Real.exp ((k' + A / (1 - r) * k) * ∑ i ∈ range n, e i + A / (1 - r) * (d 0 - d n)) := by
  have r1 : 0 < 1 - r := by linarith
  set c := A / (1 - r) with hc
  have c0 : 0 ≤ c := div_nonneg hA r1.le
  have cA : c * (1 - r) = A := by rw [hc]; field_simp
  intro n
  induction n with
  | zero => intro _; simp [X0]
  | succ n ih =>
    intro hn
    obtain ⟨p, i1, i2⟩ := ih (by omega)
    obtain ⟨ρ, e1, e2, e3⟩ := h1 n (by omega)
    have e4 := h2 n (by omega)
    have l0 : 0 < l := by linarith
    have ρ0 : 0 < ρ := by linarith
    set s := ∑ i ∈ range n, e i with hs
    set t := A * d n + k' * e n with ht
    have t0 : 0 ≤ t := (abs_nonneg _).trans e3
    have step : t ≤ (k' + c * k) * e n + c * (d n - d (n + 1)) := by
      have := mul_le_mul_of_nonneg_left e4 c0
      have : A * d n = c * (1 - r) * d n := by rw [cA]
      rw [ht]; nlinarith
    have a1 := abs_le.1 e3
    -- the factor compared with `l`
    have f1 : ρ ≤ l * Real.exp t := by
      have := Real.add_one_le_exp t
      nlinarith
    have f2 : l * Real.exp (-t) ≤ ρ := by
      have h3 := Real.add_one_le_exp t
      have h4 : l ≤ ρ * Real.exp t := by nlinarith
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos t)]; exact h4
    rw [sum_range_succ, ← hs, e1]
    refine ⟨mul_pos ρ0 p, ?_, ?_⟩
    · have g1 : Real.exp (-((k' + c * k) * (s + e n) + c * (d 0 - d (n + 1))))
          ≤ Real.exp (-t) * Real.exp (-((k' + c * k) * s + c * (d 0 - d n))) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      have g0 : 0 ≤ l ^ (n + 1) * X 0 := by positivity
      calc _ ≤ l ^ (n + 1) * X 0 * (Real.exp (-t) * Real.exp (-((k' + c * k) * s + c * (d 0 - d n)))) :=
            mul_le_mul_of_nonneg_left g1 g0
        _ = (l * Real.exp (-t)) * (l ^ n * X 0 * Real.exp (-((k' + c * k) * s + c * (d 0 - d n)))) := by
            rw [pow_succ]; ring
        _ ≤ ρ * X n := mul_le_mul f2 i1 (by positivity) ρ0.le
    · have g1 : Real.exp t * Real.exp ((k' + c * k) * s + c * (d 0 - d n))
          ≤ Real.exp ((k' + c * k) * (s + e n) + c * (d 0 - d (n + 1))) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      have g0 : 0 ≤ l ^ (n + 1) * X 0 := by positivity
      calc ρ * X n ≤ (l * Real.exp t) * (l ^ n * X 0 * Real.exp ((k' + c * k) * s + c * (d 0 - d n))) :=
            mul_le_mul f1 i2 p.le (by positivity)
        _ = l ^ (n + 1) * X 0 * (Real.exp t * Real.exp ((k' + c * k) * s + c * (d 0 - d n))) := by
            rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left g1 g0

/-- If the growing direction is small at the end, it was small all the time, and the rest has shrunk. The steps
may have errors `e`, `e'`. -/
theorem back {X Y : ℕ → ℝ} {α β γ δ a q ν e e' E : ℝ} {m : ℕ} (hδ : 0 ≤ δ) (hY : ∀ n, 0 ≤ Y n)
    (h1 : ∀ n < m, α * X n - β * Y n - e ≤ X (n + 1)) (h2 : ∀ n < m, Y (n + 1) ≤ γ * Y n + δ * X n + e')
    (ha : 0 ≤ a) (hq : γ + δ * a ≤ q) (hq0 : 0 ≤ q) (hq1 : q < 1) (hν : 0 < ν) (hν' : ν + a * δ ≤ α)
    (hc : β + a * γ ≤ a * ν) (hE : e + a * e' + E ≤ ν * E) (hE' : 0 ≤ δ * E + e') (hX : ∀ n, 0 ≤ X n) (hend : X m ≤ a * Y m + E) :
    (∀ n ≤ m, X n ≤ a * Y n + E) ∧ ∀ n ≤ m, Y n ≤ q ^ n * Y 0 + (δ * E + e') / (1 - q) := by
  have key : ∀ k ≤ m, X (m - k) ≤ a * Y (m - k) + E := by
    intro k
    induction k with
    | zero => intro _; simpa using hend
    | succ k ih =>
      intro hk
      have i := ih (by omega)
      set n := m - (k + 1) with hn
      have e0 : m - k = n + 1 := by omega
      rw [e0] at i
      have s1 := h1 n (by omega)
      have s2 := mul_le_mul_of_nonneg_left (h2 n (by omega)) ha
      have s3 : (ν + a * δ) * X n ≤ α * X n := mul_le_mul_of_nonneg_right hν' (hX n)
      have s4 : (β + a * γ) * Y n ≤ a * ν * Y n := mul_le_mul_of_nonneg_right hc (hY n)
      have s5 : ν * X n ≤ ν * (a * Y n + E) := by nlinarith
      exact le_of_mul_le_mul_left s5 hν
  have key' : ∀ n ≤ m, X n ≤ a * Y n + E := fun n hn => by
    have := key (m - n) (by omega); rwa [show m - (m - n) = n by omega] at this
  refine ⟨key', fun n => ?_⟩
  have q1 : 0 < 1 - q := by linarith
  have e1 : q * ((δ * E + e') / (1 - q)) + (δ * E + e') = (δ * E + e') / (1 - q) := by field_simp; ring
  induction n with
  | zero =>
    intro _
    rw [pow_zero, one_mul]
    have : 0 ≤ (δ * E + e') / (1 - q) := div_nonneg hE' q1.le
    linarith
  | succ n ih =>
    intro hn
    have i := ih (by omega)
    have t1 := h2 n (by omega)
    have t2 := mul_le_mul_of_nonneg_left (key' n (by omega)) hδ
    have t3 := mul_le_mul_of_nonneg_right hq (hY n)
    have t4 := mul_le_mul_of_nonneg_left i hq0
    rw [pow_succ]; nlinarith

end Dyson

end

/-! ## 8. The common limit is a fixed point -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson

/-- Numbers that describe the growth inside the region: `a` is the slope of the cone around the growing direction, `q`
the factor by which everything else shrinks, `μ` the smallest growth factor in the cone. Directions with a rest of at most
`ρ` go into directions of the same kind, and `r` is the factor by which directions approach each other. -/
structure Rates {κ : ℝ} (F : Frame κ) where
  (a q μ ρ r : ℝ)
  ha : 0 < a
  hq : F.ayy + F.ayx * a ≤ q
  hq1 : q < 1
  hμ : 1 < μ
  hμ' : μ + F.axy / a ≤ F.lam - F.axx
  hρ : 0 ≤ ρ
  hρa : ρ * a ≤ 1
  hρ' : F.ayy * ρ + F.ayx ≤ ρ * (F.lam - F.axx - F.axy * ρ)
  hr : F.ayy + F.axy * ρ ≤ r * μ
  hr1 : r < 1
  hν : 1 < F.lam - F.axx - a * F.ayx

namespace Frame
variable {κ : ℝ} {F : Frame κ}

theorem _root_.Dyson.Rates.q0 (R : Rates F) : 0 ≤ R.q :=
  le_trans (add_nonneg ayy0 (mul_nonneg ayx0 R.ha.le)) R.hq

theorem _root_.Dyson.Rates.r0 (R : Rates F) : 0 ≤ R.r := by
  have h := R.hr
  have h1 : 0 ≤ F.ayy + F.axy * R.ρ := add_nonneg ayy0 (mul_nonneg axy0 R.hρ)
  by_contra! hc
  nlinarith [R.hμ]

/-! ### Continuity of the doubling -/

/-- bound for the size of the rest -/
noncomputable def KP (F : Frame κ) : ℝ := F.Cu + F.Ls * F.Vu

theorem KP0 : 0 ≤ F.KP := by
  have := F.hCu; have := F.hLs0; have := F.Vu0; unfold KP; positivity

theorem P_le {f : ℕ → ℝ} (h : Gd (pw F.σ) f) : nr F.u (F.P f) ≤ F.KP * nr (pw F.σ) f := by
  have h1 := nr_sub_le F.u0 (F.good_u h) ((F.good_u F.gv).smul (F.L f))
  rw [nr_smul] at h1
  have h2 := F.nr_u_le h
  have h3 : |F.L f| * nr F.u F.v ≤ F.Ls * nr (pw F.σ) f * F.Vu :=
    mul_le_mul (F.hLs f h) F.hVu (nr_nonneg F.u0) ((abs_nonneg _).trans (F.hLs f h))
  unfold P KP; linarith

theorem P_sub (f g : ℕ → ℝ) : F.P (f - g) = F.P f - F.P g := by
  unfold P; rw [L_sub, sub_smul]; abel

theorem P_smul (c : ℝ) (f : ℕ → ℝ) : F.P (c • f) = c • F.P f := by
  unfold P; rw [L_smul, smul_sub, smul_smul]

theorem P_add (f g : ℕ → ℝ) : F.P (f + g) = F.P f + F.P g := by
  unfold P; rw [L_add, add_smul]; abel

theorem P_of_L {f : ℕ → ℝ} (h : F.L f = 0) : F.P f = f := by unfold P; rw [h, zero_smul, sub_zero]

/-- Lipschitz constant of the doubling -/
noncomputable def KT (F : Frame κ) : ℝ :=
  ((|F.lam| + F.axx) * F.Ls + F.axy * F.KP) * F.Vs + (F.ayy * F.KP + F.ayx * F.Ls)

theorem KT0 : 0 ≤ F.KT := by
  have := F.KP0; have := F.hLs0; have := F.Vs0; have := axx0 (F := F); have := axy0 (F := F)
  have := ayx0 (F := F); have := ayy0 (F := F)
  unfold KT; positivity

theorem lip {b b' : ℕ → ℝ} (h : F.In b) (h' : F.In b') :
    nr (pw F.σ) (step κ b - step κ b') ≤ F.KT * nr (pw F.σ) (b - b') := by
  have g := h.1.sub F.pw0 h'.1
  have c := contract h h'
  have s := F.size_le (h.step_good.sub F.pw0 h'.step_good)
  have p := P_le g
  have l := F.hLs _ g
  change |F.L (b - b')| ≤ _ at l
  have N := nr_nonneg (f := b - b') F.pw0
  have := F.Vs0; have := axx0 (F := F); have := axy0 (F := F); have := ayx0 (F := F); have := ayy0 (F := F)
  have x1 : |F.L (step κ b - step κ b')| ≤ ((|F.lam| + F.axx) * F.Ls + F.axy * F.KP) * nr (pw F.σ) (b - b') := by
    have t := abs_add_le (F.L (step κ b - step κ b') - F.lam * F.L (b - b')) (F.lam * F.L (b - b'))
    rw [sub_add_cancel, abs_mul] at t
    have t1 := mul_le_mul_of_nonneg_left l (add_nonneg (abs_nonneg F.lam) (axx0 (F := F)))
    have t2 := mul_le_mul_of_nonneg_left p (axy0 (F := F))
    nlinarith [c.1]
  have x2 : nr F.u (F.P (step κ b - step κ b')) ≤ (F.ayy * F.KP + F.ayx * F.Ls) * nr (pw F.σ) (b - b') := by
    have t1 := mul_le_mul_of_nonneg_left l (ayx0 (F := F))
    have t2 := mul_le_mul_of_nonneg_left p (ayy0 (F := F))
    nlinarith [c.2]
  have x3 := mul_le_mul_of_nonneg_right x1 F.Vs0
  unfold KT; nlinarith

/-- The region is closed. -/
theorem in_limit {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} (hf : ∀ n, F.In (f n)) (gg : Gd (pw F.σ) g) {C q : ℝ} (hq0 : 0 ≤ q)
    (hq : q < 1) (h : ∀ n, nr (pw F.σ) (f n - g) ≤ C * q ^ n) : F.In g := by
  have d : ∀ n, Gd (pw F.σ) (f n - g) := fun n => (hf n).1.sub F.pw0 gg
  have squeeze : ∀ {x y K : ℝ}, 0 ≤ K → (∀ n : ℕ, x ≤ y + K * nr (pw F.σ) (f n - g)) → x ≤ y := by
    intro x y K hK hx
    have t : Tendsto (fun n : ℕ => y + K * (C * q ^ n)) atTop (𝓝 y) := by
      simpa using ((geom_zero hq0 hq C).const_mul K).const_add y
    exact ge_of_tendsto' t fun n => (hx n).trans (by have := mul_le_mul_of_nonneg_left (h n) hK; linarith)
  have e : ∀ n, g - F.bb = (f n - F.bb) - (f n - g) := fun n => by abel
  refine ⟨gg, ?_, ?_, ?_⟩
  · have : |1 - g 0| ≤ 0 := by
      refine squeeze (K := 1) zero_le_one fun n => ?_
      have c := coord F.pw0 (d n) 0
      have p0 : pw F.σ 0 = 1 := by unfold pw; simp
      rw [p0, one_mul] at c
      change |f n 0 - g 0| ≤ _ at c
      rw [(hf n).2.1] at c; linarith
    linarith [abs_nonpos_iff.1 this]
  · refine squeeze F.hLs0 fun n => ?_
    rw [e n, L_sub]
    have := abs_sub (F.L (f n - F.bb)) (F.L (f n - g))
    have t : |F.L (f n - g)| ≤ _ := F.hLs _ (d n)
    linarith [(hf n).2.2.1]
  · refine squeeze F.KP0 fun n => ?_
    rw [e n, P_sub]
    have := nr_sub_le F.u0 (F.good_u (F.good_P (hf n).sub_good)) (F.good_u (F.good_P (d n)))
    linarith [(hf n).2.2.2, P_le (d n)]

variable (R : Rates F)
include R

/-- constant for the approach to the limit -/
noncomputable def _root_.Dyson.Rates.C (R : Rates F) : ℝ := (R.a * F.Vs + 1) * (2 * F.ry)

/-- **The common limit** is a fixed point of the doubling. -/
theorem fixed {b : ℕ → ℕ → ℝ} (hb : ∀ n, F.In (b n)) (sb : ∀ n, b (n + 1) = step κ (b n)) :
    ∃ g, F.In g ∧ step κ g = g := by
  have q0 := R.q0
  obtain ⟨g, gg, hg⟩ := complete F.pw0 (fun n => (hb n).1) q0 R.hq1 (C := R.C) fun n =>
    same_limit_size R.ha R.hq R.hq1 R.hμ R.hμ' (fun n => hb (n + 1)) hb (fun n => sb (n + 1)) sb n
  have ig := in_limit hb gg q0 R.hq1 hg
  refine ⟨g, ig, eq_of_nr F.pw0 (ig.step_good.sub F.pw0 gg) ?_⟩
  refine ge_of_tendsto' (f := fun n : ℕ => (F.KT * (R.C / (1 - R.q)) + R.C / (1 - R.q) * R.q) * R.q ^ n)
    (geom_zero q0 R.hq1 _) fun n => ?_
  have e : step κ g - g = (step κ g - step κ (b n)) + (b (n + 1) - g) := by rw [sb]; abel
  rw [e]
  have t := nr_add_le F.pw0 (ig.step_good.sub F.pw0 (hb n).step_good) ((hb (n + 1)).1.sub F.pw0 gg)
  have t1 := lip ig (hb n)
  rw [nr_sub_comm _ g] at t1
  have t2 := mul_le_mul_of_nonneg_left (hg n) F.KT0
  have t3 := hg (n + 1)
  rw [pow_succ] at t3
  nlinarith

/-- every magnet that stays in the region converges to it -/
theorem to_fixed {g : ℕ → ℝ} (ig : F.In g) (hg : step κ g = g) {b : ℕ → ℕ → ℝ} (hb : ∀ n, F.In (b n))
    (sb : ∀ n, b (n + 1) = step κ (b n)) (n : ℕ) : nr (pw F.σ) (b n - g) ≤ R.C * R.q ^ n :=
  same_limit_size R.ha R.hq R.hq1 R.hμ R.hμ' hb (fun _ => ig) sb (fun _ => hg.symm) n

end Frame
end Dyson

end

/-! ## 9. The derivative of the doubling -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson
namespace Frame
variable {κ : ℝ} {F : Frame κ}

/-! ### How a small difference changes in one doubling -/

/-- the change of the difference `δ` of two magnets `b`, `b'` in one doubling, as a linear map of `δ` -/
noncomputable def D (κ : ℝ) (b b' δ : ℕ → ℝ) : ℕ → ℝ := (1 / Q κ b b 0) • T (κ := κ) (b + b') δ (step κ b')

theorem D_diff {b b' : ℕ → ℝ} (h : F.In b) (h' : F.In b') : step κ b - step κ b' = D κ b b' (b - b') := T_diff h h'

theorem D_good {b b' δ : ℕ → ℝ} (h : F.In b) (h' : F.In b') (g : Gd (pw F.σ) δ) : Gd (pw F.σ) (D κ b b' δ) :=
  (T_good F (h.1.add F.pw0 h'.1) g h'.step_good).smul _

theorem D_zero {b b' : ℕ → ℝ} (h' : F.In b') (δ : ℕ → ℝ) : D κ b b' δ 0 = 0 := by
  change 1 / Q κ b b 0 * (Q κ (b + b') δ 0 - Q κ (b + b') δ 0 * step κ b' 0) = 0
  rw [h'.step_zero]; ring

theorem D_main {b b' δ : ℕ → ℝ} (h : F.In b) (h' : F.In b') (g : Gd (pw F.σ) δ) (δ0 : δ 0 = 0) :
    |F.L (D κ b b' δ) - F.lam * F.L δ| ≤ F.axx * |F.L δ| + F.axy * nr F.u (F.P δ)
      ∧ nr F.u (F.P (D κ b b' δ)) ≤ F.ayy * nr F.u (F.P δ) + F.ayx * |F.L δ| :=
  main h h' h'.step_good h'.step_near g δ0

theorem D_smul (b b' δ : ℕ → ℝ) (c : ℝ) : D κ b b' (c • δ) = c • D κ b b' δ := by
  unfold D T; rw [Q_smul_right]
  funext m; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

theorem D_add {b b' δ δ' : ℕ → ℝ} (h : F.In b) (h' : F.In b') (g : Gd (pw F.σ) δ) (g' : Gd (pw F.σ) δ') :
    D κ b b' (δ + δ') = D κ b b' δ + D κ b b' δ' := by
  unfold D T; rw [Q_add_right F.hκ F.hσ F.hs (h.1.add F.pw0 h'.1) g g']
  funext m; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; ring

theorem D_sub {b b' δ δ' : ℕ → ℝ} (h : F.In b) (h' : F.In b') (g : Gd (pw F.σ) δ) (g' : Gd (pw F.σ) δ') :
    D κ b b' (δ - δ') = D κ b b' δ - D κ b b' δ' := by
  have := D_add h h' g (g'.smul (-1))
  rw [D_smul, neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this; exact this

/-- a bound for all sequences in the region -/
noncomputable def BR (F : Frame κ) : ℝ := F.B + F.R
/-- a bound for `1 / Q b b 0` -/
noncomputable def iq (F : Frame κ) : ℝ := 1 / (F.qb - F.e0)
/-- constant for the comparison of two of these linear maps -/
noncomputable def KD (F : Frame κ) : ℝ :=
  F.iq * (1 + (F.B + F.eN) + 2 * F.BR * F.KT) + F.iq * F.iq * (2 * F.BR) * (2 * F.BR * (1 + (F.B + F.eN)))

theorem iq0 : 0 < F.iq := by have := F.q0; unfold iq; positivity
theorem BR0 : 0 ≤ F.BR := add_nonneg F.B0 F.R0

theorem In.size {b : ℕ → ℝ} (h : F.In b) : nr (pw F.σ) b ≤ F.BR := by
  have t := nr_add_le F.pw0 h.sub_good F.gbb
  rw [sub_add_cancel] at t
  unfold BR; linarith [h.near, F.hB]

theorem In.step_size {b : ℕ → ℝ} (h : F.In b) : nr (pw F.σ) (step κ b) ≤ F.B + F.eN := by
  have t := nr_add_le F.pw0 (h.step_good.sub F.pw0 F.gbb) F.gbb
  rw [sub_add_cancel] at t
  linarith [h.step_near, F.hB]

theorem In.eN0 {b : ℕ → ℝ} (h : F.In b) : 0 ≤ F.eN := (nr_nonneg F.pw0).trans h.step_near

theorem In.iq_le {b : ℕ → ℝ} (h : F.In b) : 0 < 1 / Q κ b b 0 ∧ 1 / Q κ b b 0 ≤ F.iq := by
  have h1 := h.q_pos; have h2 := F.q0
  exact ⟨by have : 0 < Q κ b b 0 := by linarith
            positivity, one_div_le_one_div_of_le h2 h1⟩

theorem zero_le_size {f : ℕ → ℝ} (h : Gd (pw F.σ) f) : |f 0| ≤ nr (pw F.σ) f := by
  have c := coord F.pw0 h 0
  have p0 : pw F.σ 0 = 1 := by unfold pw; simp
  rwa [p0, one_mul] at c

/-- The linear maps depend continuously on the two magnets. -/
theorem D_near {b b' g δ : ℕ → ℝ} (h : F.In b) (h' : F.In b') (ig : F.In g) (gδ : Gd (pw F.σ) δ) :
    nr (pw F.σ) (D κ b b' δ - D κ g g δ)
      ≤ F.KD * (nr (pw F.σ) (b - g) + nr (pw F.σ) (b' - g)) * nr (pw F.σ) δ := by
  set N := nr (pw F.σ) δ with hN
  set e := nr (pw F.σ) (b - g) + nr (pw F.σ) (b' - g) with he
  have N0 : 0 ≤ N := nr_nonneg F.pw0
  have e1 : 0 ≤ nr (pw F.σ) (b - g) := nr_nonneg F.pw0
  have e2 : 0 ≤ nr (pw F.σ) (b' - g) := nr_nonneg F.pw0
  have e0 : 0 ≤ e := add_nonneg e1 e2
  have B0 := BR0 (F := F); have K0 := KT0 (F := F); have i0 := (iq0 (F := F)).le
  have E0 : 0 ≤ F.B + F.eN := add_nonneg F.B0 h.eN0
  obtain ⟨p1, p2⟩ := h.iq_le
  obtain ⟨p3, p4⟩ := ig.iq_le
  let G := b + b' - (g + g)
  have g2 := ig.1.add F.pw0 ig.1
  have gG : Gd (pw F.σ) G := (h.1.add F.pw0 h'.1).sub F.pw0 g2
  have Gle : nr (pw F.σ) G ≤ e := by
    have : G = (b - g) + (b' - g) := by simp only [G]; abel
    rw [this]; exact nr_add_le F.pw0 (h.1.sub F.pw0 ig.1) (h'.1.sub F.pw0 ig.1)
  have gQ := F.Qgood gG gδ
  have gQ2 := F.Qgood g2 gδ
  have q1 : nr (pw F.σ) (Q κ G δ) ≤ e * N :=
    (F.Qle gG gδ).trans (mul_le_mul_of_nonneg_right Gle N0)
  have q2 : nr (pw F.σ) (Q κ (g + g) δ) ≤ 2 * F.BR * N :=
    (F.Qle g2 gδ).trans (mul_le_mul_of_nonneg_right (by linarith [nr_add_le F.pw0 ig.1 ig.1, ig.size]) N0)
  have q3 := (zero_le_size gQ).trans q1
  have q4 := (zero_le_size gQ2).trans q2
  have gc := h'.step_good.sub F.pw0 ig.step_good
  -- the two parts of the difference
  let U := Q κ G δ - Q κ G δ 0 • step κ b' - Q κ (g + g) δ 0 • (step κ b' - step κ g)
  let V := Q κ (g + g) δ - Q κ (g + g) δ 0 • step κ g
  have s1 : Q κ (b + b') δ = Q κ G δ + Q κ (g + g) δ := by
    rw [← Q_add_left F.hκ F.hσ F.hs gG g2 gδ]; congr 1; exact (sub_add_cancel _ _).symm
  have eD : D κ b b' δ - D κ g g δ = (1 / Q κ b b 0) • U + (1 / Q κ b b 0 - 1 / Q κ g g 0) • V := by
    funext m
    have s1m := congrFun s1 m; have s10 := congrFun s1 0
    simp only [Pi.add_apply] at s1m s10
    simp only [D, U, V, T, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [s1m, s10]; ring
  have gU1 := gQ.sub F.pw0 (h'.step_good.smul (Q κ G δ 0))
  have gU : Gd (pw F.σ) U := gU1.sub F.pw0 (gc.smul _)
  have gV : Gd (pw F.σ) V := gQ2.sub F.pw0 (ig.step_good.smul _)
  have cc : nr (pw F.σ) (step κ b' - step κ g) ≤ F.KT * e := (lip h' ig).trans
    (mul_le_mul_of_nonneg_left (by linarith) K0)
  have U_le : nr (pw F.σ) U ≤ (1 + (F.B + F.eN) + 2 * F.BR * F.KT) * (e * N) := by
    have t1 := nr_sub_le F.pw0 gU1 (gc.smul (Q κ (g + g) δ 0))
    have t2 := nr_sub_le F.pw0 gQ (h'.step_good.smul (Q κ G δ 0))
    rw [nr_smul] at t1 t2
    have t3 : |Q κ G δ 0| * nr (pw F.σ) (step κ b') ≤ e * N * (F.B + F.eN) :=
      mul_le_mul q3 h'.step_size (nr_nonneg F.pw0) (by positivity)
    have t4 : |Q κ (g + g) δ 0| * nr (pw F.σ) (step κ b' - step κ g) ≤ 2 * F.BR * N * (F.KT * e) :=
      mul_le_mul q4 cc (nr_nonneg F.pw0) (by positivity)
    simp only [U]; nlinarith
  have V_le : nr (pw F.σ) V ≤ 2 * F.BR * (1 + (F.B + F.eN)) * N := by
    have t2 := nr_sub_le F.pw0 gQ2 (ig.step_good.smul (Q κ (g + g) δ 0))
    rw [nr_smul] at t2
    have t3 : |Q κ (g + g) δ 0| * nr (pw F.σ) (step κ g) ≤ 2 * F.BR * N * (F.B + F.eN) :=
      mul_le_mul q4 ig.step_size (nr_nonneg F.pw0) (by positivity)
    simp only [V]; nlinarith
  have dq : |1 / Q κ b b 0 - 1 / Q κ g g 0| ≤ F.iq * F.iq * (2 * F.BR) * e := by
    have h1 := h.q_pos; have h2 := F.q0; have h3 := ig.q_pos
    have n1 : Q κ b b 0 ≠ 0 := by linarith
    have n2 : Q κ g g 0 ≠ 0 := by linarith
    have d := congrFun (Q_diff h.1 ig.1) 0
    change Q κ b b 0 - Q κ g g 0 = Q κ (b + g) (b - g) 0 at d
    have gs := h.1.add F.pw0 ig.1
    have gd := h.1.sub F.pw0 ig.1
    have t1 := (zero_le_size (F.Qgood gs gd)).trans (F.Qle gs gd)
    have t2 : nr (pw F.σ) (b + g) ≤ 2 * F.BR := by linarith [nr_add_le F.pw0 h.1 ig.1, h.size, ig.size]
    have t3 : |Q κ (b + g) (b - g) 0| ≤ 2 * F.BR * e :=
      t1.trans (mul_le_mul t2 (by linarith) e1 (by positivity))
    have e3 : 1 / Q κ b b 0 - 1 / Q κ g g 0 = -(1 / Q κ b b 0 * (1 / Q κ g g 0) * Q κ (b + g) (b - g) 0) := by
      rw [← d]; field_simp; ring
    rw [e3, abs_neg, abs_mul, abs_of_pos (mul_pos p1 p3)]
    calc _ ≤ F.iq * F.iq * (2 * F.BR * e) :=
          mul_le_mul (mul_le_mul p2 p4 p3.le i0) t3 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  rw [eD]
  have t := nr_add_le F.pw0 (gU.smul (1 / Q κ b b 0)) (gV.smul (1 / Q κ b b 0 - 1 / Q κ g g 0))
  rw [nr_smul, nr_smul, abs_of_pos p1] at t
  have t1 : 1 / Q κ b b 0 * nr (pw F.σ) U ≤ F.iq * ((1 + (F.B + F.eN) + 2 * F.BR * F.KT) * (e * N)) :=
    mul_le_mul p2 U_le (nr_nonneg F.pw0) i0
  have t2 : |1 / Q κ b b 0 - 1 / Q κ g g 0| * nr (pw F.σ) V
      ≤ F.iq * F.iq * (2 * F.BR) * e * (2 * F.BR * (1 + (F.B + F.eN)) * N) :=
    mul_le_mul dq V_le (nr_nonneg F.pw0) (by positivity)
  calc _ ≤ _ := t
    _ ≤ _ := add_le_add t1 t2
    _ = _ := by unfold KD; ring

end Frame
end Dyson

end

/-! ## 10. The growing direction at the common limit -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson
namespace Frame
variable {κ : ℝ} {F : Frame κ}

/-! ### Directions -/

/-- a direction: the growing coordinate is one, the rest is at most `ρ` -/
def Dir (F : Frame κ) (ρ : ℝ) (δ : ℕ → ℝ) : Prop := Gd (pw F.σ) δ ∧ δ 0 = 0 ∧ F.L δ = 1 ∧ nr F.u (F.P δ) ≤ ρ

theorem Dir.mono {ρ ρ' : ℝ} {δ : ℕ → ℝ} (h : F.Dir ρ δ) (hr : ρ ≤ ρ') : F.Dir ρ' δ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans hr⟩

theorem Dir.size {ρ : ℝ} {δ : ℕ → ℝ} (h : F.Dir ρ δ) : nr (pw F.σ) δ ≤ F.Vs + ρ := by
  have := F.size_le h.1; rw [h.2.2.1, abs_one, one_mul] at this; linarith [h.2.2.2]

theorem good_of_u {f : ℕ → ℝ} (h : Gd F.u f) : Gd (pw F.σ) f :=
  Summable.of_nonneg_of_le (fun l => mul_nonneg (F.pw0 l).le (abs_nonneg _))
    (fun l => mul_le_mul_of_nonneg_right (F.u_lo l) (abs_nonneg _)) h

/-- how much a direction grows -/
theorem Dir.grow {ρ : ℝ} {b b' δ : ℕ → ℝ} (h : F.In b) (h' : F.In b') (d : F.Dir ρ δ) :
    |F.L (D κ b b' δ) - F.lam| ≤ F.axx + F.axy * ρ := by
  have m := (D_main h h' d.1 d.2.1).1
  rw [d.2.2.1, mul_one, abs_one, mul_one] at m
  linarith [mul_le_mul_of_nonneg_left d.2.2.2 (axy0 (F := F))]

variable (R : Rates F)

theorem _root_.Dyson.Rates.wide (R : Rates F) : F.lam - (F.axx + F.axy * (1 / R.a)) ≥ R.μ := by
  have := R.hμ'; have e : F.axy / R.a = F.axy * (1 / R.a) := by ring
  rw [e] at this; linarith

theorem _root_.Dyson.Rates.ρ_le (R : Rates F) : R.ρ ≤ 1 / R.a := by
  rw [le_div_iff₀ R.ha]; exact R.hρa

theorem Dir.grow_low {b b' δ : ℕ → ℝ} (h : F.In b) (h' : F.In b') (d : F.Dir (1 / R.a) δ) :
    R.μ ≤ F.L (D κ b b' δ) := by
  have := (abs_le.1 (d.grow h h')).1; linarith [R.wide]

/-- one doubling of a direction, normalised -/
noncomputable def next (κ : ℝ) (F : Frame κ) (b b' δ : ℕ → ℝ) : ℕ → ℝ := (1 / F.L (D κ b b' δ)) • D κ b b' δ

theorem Dir.next {b b' δ : ℕ → ℝ} (h : F.In b) (h' : F.In b') (d : F.Dir R.ρ δ) :
    F.Dir R.ρ (Frame.next κ F b b' δ) := by
  have g := (d.mono R.ρ_le).grow_low R h h'
  have x0 : 0 < F.L (D κ b b' δ) := by linarith [R.hμ]
  refine ⟨(D_good h h' d.1).smul _, ?_, ?_, ?_⟩
  · change 1 / F.L (D κ b b' δ) * D κ b b' δ 0 = 0; rw [D_zero h', mul_zero]
  · unfold Frame.next; rw [L_smul, one_div, inv_mul_cancel₀ x0.ne']
  · unfold Frame.next; rw [P_smul, nr_smul, abs_of_pos (by positivity), one_div, inv_mul_le_iff₀ x0]
    have m := (D_main h h' d.1 d.2.1).2
    rw [d.2.2.1, abs_one, mul_one] at m
    have t := mul_le_mul_of_nonneg_left d.2.2.2 (ayy0 (F := F))
    have s := (abs_le.1 (d.grow h h')).1
    have s2 : F.lam - F.axx - F.axy * R.ρ ≤ F.L (D κ b b' δ) := by linarith
    have s3 := mul_le_mul_of_nonneg_left s2 R.hρ
    linarith [R.hρ']

/-- constants for the change of a direction -/
noncomputable def K0 (R : Rates F) : ℝ := F.KD * (F.Vs + 1 / R.a)
noncomputable def K1 (R : Rates F) : ℝ := (F.KP + F.Ls * R.ρ) * K0 R
noncomputable def K2 (R : Rates F) : ℝ := F.Ls * K0 R

theorem KD0 {b : ℕ → ℝ} (h : F.In b) : 0 ≤ F.KD := by
  have B0 := BR0 (F := F); have K0 := KT0 (F := F); have i0 := (iq0 (F := F)).le
  have E0 : 0 ≤ F.B + F.eN := add_nonneg F.B0 h.eN0
  unfold KD; positivity

theorem K00 {b : ℕ → ℝ} (h : F.In b) : 0 ≤ K0 R := by
  have := KD0 h; have := F.Vs0; have := R.ha; unfold K0; positivity

/-- Directions approach each other. The magnets `b`, `b'` need not be the limit `g`, this gives an error. -/
theorem turn {g b b' δ η : ℕ → ℝ} (ig : F.In g) (h : F.In b) (h' : F.In b') (hδ : F.Dir (1 / R.a) δ)
    (hη : F.Dir R.ρ η) :
    nr F.u (Frame.next κ F b b' δ - Frame.next κ F g g η)
        ≤ R.r * nr F.u (δ - η) + K1 R * (nr (pw F.σ) (b - g) + nr (pw F.σ) (b' - g))
      ∧ |F.L (D κ b b' δ) - F.L (D κ g g η)|
        ≤ F.axy * nr F.u (δ - η) + K2 R * (nr (pw F.σ) (b - g) + nr (pw F.σ) (b' - g)) := by
  set e := nr (pw F.σ) (b - g) + nr (pw F.σ) (b' - g) with he
  set x := F.L (D κ b b' δ) with hx
  set y := F.L (D κ g g η) with hy
  have x1 : R.μ ≤ x := hδ.grow_low R h h'
  have y1 : R.μ ≤ y := (hη.mono R.ρ_le).grow_low R ig ig
  have m1 := R.hμ
  have x0 : 0 < x := by linarith
  have y0 : 0 < y := by linarith
  have e0 : 0 ≤ e := add_nonneg (nr_nonneg F.pw0) (nr_nonneg F.pw0)
  have k0 := K00 R ig
  set η' := Frame.next κ F g g η with hη'
  have dη' : F.Dir R.ρ η' := hη.next R ig ig
  let w := δ - η
  have gw : Gd (pw F.σ) w := hδ.1.sub F.pw0 hη.1
  have w0 : w 0 = 0 := by change δ 0 - η 0 = 0; rw [hδ.2.1, hη.2.1, sub_zero]
  have Lw : F.L w = 0 := by simp only [w]; rw [L_sub, hδ.2.2.1, hη.2.2.1, sub_self]
  have Pw : F.P w = w := P_of_L Lw
  have d0 : 0 ≤ nr F.u w := nr_nonneg F.u0
  let err := D κ b b' δ - D κ g g δ
  have gerr : Gd (pw F.σ) err := (D_good h h' hδ.1).sub F.pw0 (D_good ig ig hδ.1)
  have err_le : nr (pw F.σ) err ≤ K0 R * e := by
    have t := D_near h h' ig hδ.1
    have s := hδ.size
    have k := KD0 ig
    calc _ ≤ _ := t
      _ ≤ F.KD * e * (F.Vs + 1 / R.a) := mul_le_mul_of_nonneg_left s (mul_nonneg k e0)
      _ = _ := by unfold K0; ring
  have m := D_main ig ig gw w0
  simp only [Lw, Pw, abs_zero, mul_zero, sub_zero, zero_add, add_zero] at m
  have gA := D_good ig ig gw
  have Le : |F.L err| ≤ K2 R * e := by
    have : |F.L err| ≤ F.Ls * nr (pw F.σ) err := F.hLs _ gerr
    have := mul_le_mul_of_nonneg_left err_le F.hLs0
    unfold K2; linarith
  have eη : D κ g g η = y • η' := by
    rw [hη']; unfold Frame.next; rw [smul_smul, ← hy, mul_one_div, div_self y0.ne', one_smul]
  have s1 : D κ b b' δ = D κ g g w + y • η' + err := by
    rw [← eη]; simp only [w, err]; rw [D_sub ig ig hδ.1 hη.1]; abel
  have sx : x - y = F.L (D κ g g w) + F.L err := by
    rw [hx, s1, L_add, L_add, L_smul, dη'.2.2.1]; ring
  have est2 : |x - y| ≤ F.axy * nr F.u w + K2 R * e := by
    rw [sx]; exact (abs_add_le _ _).trans (add_le_add m.1 Le)
  refine ⟨?_, est2⟩
  -- the difference of the new directions
  let Z := D κ b b' δ - x • η'
  have LZ : F.L Z = 0 := by simp only [Z]; rw [L_sub, L_smul, dη'.2.2.1, mul_one, ← hx, sub_self]
  have eZ : Frame.next κ F b b' δ - η' = (1 / x) • Z := by
    unfold Frame.next; simp only [Z]; rw [← hx, smul_sub, smul_smul, one_div, inv_mul_cancel₀ x0.ne', one_smul]
  have Z1 : Z = (F.P (D κ g g w) - F.L (D κ g g w) • F.P η') + (F.P err - F.L err • F.P η') := by
    have t : Z = (D κ g g w + err) - (x - y) • η' := by
      simp only [Z]; rw [s1]; funext m
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have p := P_of_L LZ
    rw [← p, t, sx, P_sub, P_smul, P_add]
    funext m; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have gPη := F.good_u (F.good_P dη'.1)
  have g1 := F.good_u (F.good_P gA)
  have g2 := F.good_u (F.good_P gerr)
  have Z_le : nr F.u Z ≤ (F.ayy + F.axy * R.ρ) * nr F.u w + K1 R * e := by
    rw [Z1]
    have t1 := nr_add_le F.u0 (g1.sub F.u0 (gPη.smul (F.L (D κ g g w)))) (g2.sub F.u0 (gPη.smul (F.L err)))
    have t2 := nr_sub_le F.u0 g1 (gPη.smul (F.L (D κ g g w)))
    have t3 := nr_sub_le F.u0 g2 (gPη.smul (F.L err))
    rw [nr_smul] at t2 t3
    have t4 : |F.L (D κ g g w)| * nr F.u (F.P η') ≤ F.axy * nr F.u w * R.ρ :=
      mul_le_mul m.1 dη'.2.2.2 (nr_nonneg F.u0) (mul_nonneg axy0 d0)
    have t5 : |F.L err| * nr F.u (F.P η') ≤ K2 R * e * R.ρ :=
      mul_le_mul Le dη'.2.2.2 (nr_nonneg F.u0) ((abs_nonneg _).trans Le)
    have t6 : nr F.u (F.P err) ≤ F.KP * (K0 R * e) :=
      (P_le gerr).trans (mul_le_mul_of_nonneg_left err_le KP0)
    have e1 : K1 R * e = F.KP * (K0 R * e) + K2 R * e * R.ρ := by unfold K1 K2; ring
    rw [e1]; linarith [m.2]
  rw [eZ, nr_smul, abs_of_pos (by positivity), one_div, inv_mul_le_iff₀ x0]
  have k1 : 0 ≤ K1 R := by
    have := KP0 (F := F); have := F.hLs0; have := R.hρ; unfold K1; positivity
  have r0 := R.r0
  have t1 : R.r * R.μ * nr F.u w ≤ R.r * x * nr F.u w :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left x1 r0) d0
  have t2 : K1 R * e ≤ x * (K1 R * e) := by nlinarith [mul_nonneg k1 e0]
  have t3 := mul_le_mul_of_nonneg_right R.hr d0
  change _ ≤ x * (R.r * nr F.u w + K1 R * e)
  nlinarith

/-- **The growing direction at the common limit** and its growth factor. -/
theorem eigen {g : ℕ → ℝ} (ig : F.In g) : ∃ (vs : ℕ → ℝ) (l : ℝ), F.Dir R.ρ vs ∧ D κ g g vs = l • vs
    ∧ R.μ ≤ l ∧ |l - F.lam| ≤ F.axx + F.axy * R.ρ := by
  let η : ℕ → ℕ → ℝ := fun n => Nat.rec F.v (fun _ d => Frame.next κ F g g d) n
  have hs : ∀ n, η (n + 1) = Frame.next κ F g g (η n) := fun _ => rfl
  have zg : nr (pw F.σ) (g - g) = 0 := by rw [sub_self]; simp [nr]
  have hη : ∀ n, F.Dir R.ρ (η n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨F.gv, F.v0, F.L_v, ?_⟩
      change nr F.u (F.P F.v) ≤ _
      have : F.P F.v = 0 := by unfold P; rw [L_v, one_smul, sub_self]
      rw [this]; simpa [nr] using R.hρ
    | succ n ih => rw [hs]; exact ih.next R ig ig
  have gu : ∀ n, Gd F.u (η n) := fun n => F.good_u (hη n).1
  have st : ∀ n, nr F.u (η (n + 1) - η n) ≤ nr F.u (η 1 - η 0) * R.r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have t := (turn R ig ig ig ((hη (n + 1)).mono R.ρ_le) (hη n)).1
      rw [zg, add_zero, mul_zero, add_zero, ← hs] at t
      have := mul_le_mul_of_nonneg_left ih R.r0
      rw [pow_succ]; linarith
  obtain ⟨vs, gvs, hvs⟩ := complete F.u0 gu R.r0 R.hr1 st
  set C := nr F.u (η 1 - η 0) / (1 - R.r) with hC
  have gσ := good_of_u gvs
  have small : ∀ n, nr (pw F.σ) (η n - vs) ≤ C * R.r ^ n := fun n =>
    (F.nr_le_u ((hη n).1.sub F.pw0 gσ)).trans (hvs n)
  have dvs : F.Dir R.ρ vs := by
    have l1 : ∀ {x y K : ℝ}, 0 ≤ K → (∀ n : ℕ, x ≤ y + K * nr (pw F.σ) (η n - vs)) → x ≤ y := by
      intro x y K hK hx
      have t : Tendsto (fun n : ℕ => y + K * (C * R.r ^ n)) atTop (𝓝 y) := by
        simpa using ((geom_zero R.r0 R.hr1 C).const_mul K).const_add y
      exact ge_of_tendsto' t fun n => (hx n).trans (by have := mul_le_mul_of_nonneg_left (small n) hK; linarith)
    refine ⟨gσ, ?_, ?_, ?_⟩
    · have : |vs 0| ≤ 0 := l1 zero_le_one fun n => by
        have c := zero_le_size ((hη n).1.sub F.pw0 gσ)
        change |η n 0 - vs 0| ≤ _ at c
        rw [(hη n).2.1, zero_sub, abs_neg] at c; linarith
      exact abs_nonpos_iff.1 this
    · have : |1 - F.L vs| ≤ 0 := l1 F.hLs0 fun n => by
        have c : |F.L (η n - vs)| ≤ _ := F.hLs _ ((hη n).1.sub F.pw0 gσ)
        rw [L_sub, (hη n).2.2.1] at c; linarith
      linarith [abs_nonpos_iff.1 this]
    · refine l1 F.KP0 fun n => ?_
      have e : vs = η n - (η n - vs) := by abel
      have := nr_sub_le F.u0 (F.good_u (F.good_P (hη n).1)) (F.good_u (F.good_P ((hη n).1.sub F.pw0 gσ)))
      rw [← P_sub, ← e] at this
      linarith [(hη n).2.2.2, P_le ((hη n).1.sub F.pw0 gσ)]
  have fix : Frame.next κ F g g vs = vs := by
    have gn := F.good_u (dvs.next R ig ig).1
    refine eq_of_nr F.u0 (gn.sub F.u0 gvs) ?_
    refine ge_of_tendsto' (f := fun n : ℕ => (R.r * C + C * R.r) * R.r ^ n) (geom_zero R.r0 R.hr1 _) fun n => ?_
    have t := (turn R ig ig ig (dvs.mono R.ρ_le) (hη n)).1
    rw [zg, add_zero, mul_zero, add_zero, ← hs, nr_sub_comm _ vs] at t
    have e : Frame.next κ F g g vs - vs = (Frame.next κ F g g vs - η (n + 1)) + (η (n + 1) - vs) := by abel
    rw [e]
    have s := nr_add_le F.u0 (gn.sub F.u0 (gu (n + 1))) ((gu (n + 1)).sub F.u0 gvs)
    have s1 := mul_le_mul_of_nonneg_left (hvs n) R.r0
    have s2 := hvs (n + 1)
    rw [pow_succ] at s2; nlinarith
  have low := (dvs.mono R.ρ_le).grow_low R ig ig
  refine ⟨vs, F.L (D κ g g vs), dvs, ?_, low, dvs.grow ig ig⟩
  have x0 : 0 < F.L (D κ g g vs) := by linarith [R.hμ]
  have e : Frame.next κ F g g vs = (1 / F.L (D κ g g vs)) • D κ g g vs := rfl
  calc D κ g g vs = F.L (D κ g g vs) • ((1 / F.L (D κ g g vs)) • D κ g g vs) := by
        rw [smul_smul, mul_one_div, div_self x0.ne', one_smul]
    _ = F.L (D κ g g vs) • vs := by rw [← e, fix]

end Frame
end Dyson

end

/-! ## 11. Universal growth of small differences -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson
namespace Frame
variable {κ : ℝ} {F : Frame κ} (R : Rates F)

/-! ### Two magnets that move apart -/

theorem _root_.Dyson.Rates.cone_grows (R : Rates F) : F.ayy + F.ayx * R.a < R.μ := by
  linarith [R.hq, R.hq1, R.hμ]

/-- In the cone the difference of two magnets grows, and it stays in the cone. -/
theorem stay {b b' : ℕ → ℕ → ℝ} {m : ℕ} (hb : ∀ n ≤ m, F.In (b n)) (hb' : ∀ n ≤ m, F.In (b' n))
    (sb : ∀ n < m, b (n + 1) = step κ (b n)) (sb' : ∀ n < m, b' (n + 1) = step κ (b' n))
    (h0 : R.a * nr F.u (F.P (b 0 - b' 0)) < F.L (b 0 - b' 0)) :
    ∀ n ≤ m, R.a * nr F.u (F.P (b n - b' n)) < F.L (b n - b' n)
      ∧ R.μ ^ n * F.L (b 0 - b' 0) ≤ F.L (b n - b' n) := by
  refine keep (X := fun n => F.L (b n - b' n)) (Y := fun n => nr F.u (F.P (b n - b' n)))
    (α := F.lam - F.axx) (β := F.axy) (γ := F.ayy) (δ := F.ayx) (fun n => nr_nonneg F.u0) R.ha axy0 ayy0
    (fun n hn x0 => ?_) (fun n hn x0 => ?_) (by linarith [R.hμ]) R.hμ' R.cone_grows h0
  · have c := (contract (hb n hn.le) (hb' n hn.le)).1
    rw [← sb n hn, ← sb' n hn, abs_of_pos x0] at c
    have := (abs_le.1 c).1
    change (F.lam - F.axx) * F.L (b n - b' n) - F.axy * nr F.u (F.P (b n - b' n)) ≤ F.L (b (n + 1) - b' (n + 1))
    linarith
  · have c := (contract (hb n hn.le) (hb' n hn.le)).2
    rw [← sb n hn, ← sb' n hn, abs_of_pos x0] at c; exact c

/-- the constant in the next theorem -/
noncomputable def KG (R : Rates F) (S : ℝ) : ℝ :=
  (K2 R + F.axy / (1 - R.r) * K1 R) * S + F.axy / (1 - R.r) * (1 / R.a + R.ρ)

/-- **Universal growth.** The difference of any two magnets grows like `l ^ n`, up to constant factors. -/
theorem growth {g vs : ℕ → ℝ} {l : ℝ} (ig : F.In g) (dvs : F.Dir R.ρ vs) (ev : D κ g g vs = l • vs) (hl : R.μ ≤ l)
    {b b' : ℕ → ℕ → ℝ} {m : ℕ} (hb : ∀ n ≤ m, F.In (b n)) (hb' : ∀ n ≤ m, F.In (b' n))
    (sb : ∀ n < m, b (n + 1) = step κ (b n)) (sb' : ∀ n < m, b' (n + 1) = step κ (b' n))
    (h0 : R.a * nr F.u (F.P (b 0 - b' 0)) < F.L (b 0 - b' 0)) {S : ℝ}
    (hS : ∑ n ∈ range m, (nr (pw F.σ) (b n - g) + nr (pw F.σ) (b' n - g)) ≤ S) :
    l ^ m * F.L (b 0 - b' 0) * Real.exp (-KG R S) ≤ F.L (b m - b' m)
      ∧ F.L (b m - b' m) ≤ l ^ m * F.L (b 0 - b' 0) * Real.exp (KG R S) := by
  have cn := stay R hb hb' sb sb' h0
  have a0 := R.ha
  have hμ := R.hμ
  have X0 : 0 < F.L (b 0 - b' 0) := lt_of_le_of_lt (mul_nonneg a0.le (nr_nonneg F.u0)) h0
  have Xp : ∀ n ≤ m, 0 < F.L (b n - b' n) := fun n hn =>
    lt_of_le_of_lt (mul_nonneg a0.le (nr_nonneg F.u0)) (cn n hn).1
  let δ : ℕ → ℕ → ℝ := fun n => (1 / F.L (b n - b' n)) • (b n - b' n)
  have gd : ∀ n ≤ m, Gd (pw F.σ) (b n - b' n) := fun n hn => (hb n hn).1.sub F.pw0 (hb' n hn).1
  have hδ : ∀ n ≤ m, F.Dir (1 / R.a) (δ n) := by
    intro n hn
    have x := Xp n hn
    refine ⟨(gd n hn).smul _, ?_, ?_, ?_⟩
    · change 1 / F.L (b n - b' n) * (b n 0 - b' n 0) = 0
      rw [(hb n hn).2.1, (hb' n hn).2.1]; ring
    · simp only [δ]; rw [L_smul, one_div, inv_mul_cancel₀ x.ne']
    · simp only [δ]; rw [P_smul, nr_smul, abs_of_pos (by positivity), one_div, inv_mul_le_iff₀ x, mul_one_div,
        le_div_iff₀ a0]
      linarith [(cn n hn).1]
  have l0 : 0 < l := by linarith
  have Ll : F.L (D κ g g vs) = l := by rw [ev, L_smul, dvs.2.2.1, mul_one]
  have nx : Frame.next κ F g g vs = vs := by
    unfold Frame.next; rw [Ll, ev, smul_smul, one_div, inv_mul_cancel₀ l0.ne', one_smul]
  -- one step
  have st : ∀ n < m, D κ (b n) (b' n) (δ n) = (1 / F.L (b n - b' n)) • (b (n + 1) - b' (n + 1)) := by
    intro n hn
    simp only [δ]
    rw [D_smul, ← D_diff (hb n hn.le) (hb' n hn.le), sb n hn, sb' n hn]
  have Lst : ∀ n < m, F.L (D κ (b n) (b' n) (δ n)) = F.L (b (n + 1) - b' (n + 1)) / F.L (b n - b' n) := by
    intro n hn; rw [st n hn, L_smul]; ring
  have nst : ∀ n < m, Frame.next κ F (b n) (b' n) (δ n) = δ (n + 1) := by
    intro n hn
    have x := Xp n hn.le; have x' := Xp (n + 1) hn
    unfold Frame.next; rw [Lst n hn, st n hn, smul_smul]
    simp only [δ]; congr 1; field_simp
  have pr := product (X := fun n => F.L (b n - b' n)) (d := fun n => nr F.u (δ n - vs))
    (e := fun n => nr (pw F.σ) (b n - g) + nr (pw F.σ) (b' n - g)) (l := l) (r := R.r) (A := F.axy)
    (k := K1 R) (k' := K2 R) (m := m) (by linarith) X0 axy0 R.hr1 (fun n hn => ?_) (fun n hn => ?_) m le_rfl
  · have k0 := K00 R ig
    have k2 : 0 ≤ K2 R := mul_nonneg F.hLs0 k0
    have k1 : 0 ≤ K1 R := by
      have := KP0 (F := F); have := F.hLs0; have := R.hρ; unfold K1; positivity
    have r1 : 0 < 1 - R.r := by linarith [R.hr1]
    have A0 : 0 ≤ F.axy / (1 - R.r) := div_nonneg axy0 r1.le
    have d0 : nr F.u (δ 0 - vs) ≤ 1 / R.a + R.ρ := by
      have h1 := hδ 0 (Nat.zero_le _)
      have z : F.L (δ 0 - vs) = 0 := by rw [L_sub, h1.2.2.1, dvs.2.2.1, sub_self]
      rw [← P_of_L z, P_sub]
      have := nr_sub_le F.u0 (F.good_u (F.good_P h1.1)) (F.good_u (F.good_P dvs.1))
      linarith [h1.2.2.2, dvs.2.2.2]
    have dm : 0 ≤ nr F.u (δ m - vs) := nr_nonneg F.u0
    have E : (K2 R + F.axy / (1 - R.r) * K1 R) * ∑ i ∈ range m, (nr (pw F.σ) (b i - g) + nr (pw F.σ) (b' i - g))
        + F.axy / (1 - R.r) * (nr F.u (δ 0 - vs) - nr F.u (δ m - vs)) ≤ KG R S := by
      have t1 := mul_le_mul_of_nonneg_left hS (add_nonneg k2 (mul_nonneg A0 k1))
      have t2 : F.axy / (1 - R.r) * (nr F.u (δ 0 - vs) - nr F.u (δ m - vs)) ≤ F.axy / (1 - R.r) * (1 / R.a + R.ρ) :=
        mul_le_mul_of_nonneg_left (by linarith) A0
      unfold KG; linarith
    have p0 : 0 ≤ l ^ m * F.L (b 0 - b' 0) := by positivity
    exact ⟨(mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg E)) p0).trans pr.2.1,
      pr.2.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 E) p0)⟩
  · have t := (turn R ig (hb n hn.le) (hb' n hn.le) (hδ n hn.le) dvs).2
    have low := (hδ n hn.le).grow_low R (hb n hn.le) (hb' n hn.le)
    rw [Ll] at t; rw [Lst n hn] at t low
    refine ⟨_, ?_, by linarith, t⟩
    have x := Xp n hn.le
    change F.L (b (n + 1) - b' (n + 1)) = _
    field_simp
  · have t := (turn R ig (hb n hn.le) (hb' n hn.le) (hδ n hn.le) dvs).1
    rw [nx, nst n hn] at t; exact t

end Frame
end Dyson

end

/-! ## 12. Magnets that leave the region follow an explicit path -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson
namespace Frame
variable {κ : ℝ} {F : Frame κ} (R : Rates F)

/-! ### Magnets that leave the region follow an explicit path -/

/-- constant of the next theorem -/
noncomputable def KS (R : Rates F) : ℝ :=
  (F.ayx * ((F.Ls + R.a * (1 + F.Ls * F.Vu)) / (F.lam - F.axx - R.a * F.ayx - 1)) + (1 + F.Ls * F.Vu)) / (1 - R.q)

/-- Let `r 0, …, r J` be almost an orbit, and `r 0` almost a fixed point. A magnet that has been in the region for a long
time `m` and has in the end the same growing coordinate as `r J` is close to `r J`. -/
theorem shadow {r : ℕ → ℕ → ℝ} {J : ℕ} {ε : ℝ} (ir : ∀ i ≤ J, F.In (r i))
    (res0 : nr F.u (step κ (r 0) - r 0) ≤ ε) (res : ∀ i < J, nr F.u (step κ (r i) - r (i + 1)) ≤ ε)
    {b : ℕ → ℕ → ℝ} {m : ℕ} (hJ : J ≤ m) (hb : ∀ n ≤ m, F.In (b n)) (sb : ∀ n < m, b (n + 1) = step κ (b n))
    (hend : F.L (b m - r J) = 0) : nr (pw F.σ) (b m - r J) ≤ R.q ^ m * (2 * F.ry) + KS R * ε := by
  let r' : ℕ → ℕ → ℝ := fun n => r (n - (m - J))
  have ir' : ∀ n ≤ m, F.In (r' n) := fun n hn => ir _ (by omega)
  have rs : ∀ n < m, nr F.u (step κ (r' n) - r' (n + 1)) ≤ ε := by
    intro n hn
    by_cases h : n < m - J
    · simp only [r']; rw [show n - (m - J) = 0 by omega, show n + 1 - (m - J) = 0 by omega]; exact res0
    · simp only [r']; rw [show n + 1 - (m - J) = n - (m - J) + 1 by omega]; exact res _ (by omega)
  have rm : r' m = r J := by simp only [r']; congr 1; omega
  have ε0 : 0 ≤ ε := (nr_nonneg F.u0).trans res0
  have a0 := R.ha
  have Ls0 := F.hLs0; have Vu0 := F.Vu0
  have q1 : 0 < 1 - R.q := by linarith [R.hq1]
  set ν := F.lam - F.axx - R.a * F.ayx with hν
  have ν1 : 0 < ν - 1 := by linarith [R.hν]
  set e := F.Ls * ε with he
  set e' := (1 + F.Ls * F.Vu) * ε with he'
  set E := (e + R.a * e') / (ν - 1) with hE
  have e0 : 0 ≤ e := by positivity
  have e0' : 0 ≤ e' := by positivity
  have E0 : 0 ≤ E := by positivity
  let X : ℕ → ℝ := fun n => |F.L (b n - r' n)|
  let Y : ℕ → ℝ := fun n => nr F.u (F.P (b n - r' n))
  have gd : ∀ n < m, Gd (pw F.σ) (step κ (r' n) - r' (n + 1)) := fun n hn =>
    (ir' n hn.le).step_good.sub F.pw0 (ir' (n + 1) hn).1
  have split : ∀ n < m, b (n + 1) - r' (n + 1) = (step κ (b n) - step κ (r' n)) + (step κ (r' n) - r' (n + 1)) := by
    intro n hn; rw [sb n hn]; abel
  have dL : ∀ n < m, |F.L (step κ (r' n) - r' (n + 1))| ≤ e := by
    intro n hn
    have t : |F.L (step κ (r' n) - r' (n + 1))| ≤ _ := F.hLs _ (gd n hn)
    exact t.trans (mul_le_mul_of_nonneg_left ((F.nr_le_u (gd n hn)).trans (rs n hn)) Ls0)
  have dP : ∀ n < m, nr F.u (F.P (step κ (r' n) - r' (n + 1))) ≤ e' := by
    intro n hn
    have t := nr_sub_le F.u0 (F.good_u (gd n hn)) ((F.good_u F.gv).smul (F.L (step κ (r' n) - r' (n + 1))))
    rw [nr_smul] at t
    have t2 := mul_le_mul (dL n hn) F.hVu (nr_nonneg F.u0) e0
    unfold P; rw [he']; rw [he] at t2; linarith [rs n hn]
  have h1 : ∀ n < m, (F.lam - F.axx) * X n - F.axy * Y n - e ≤ X (n + 1) := by
    intro n hn
    have c := (contract (hb n hn.le) (ir' n hn.le)).1
    change _ ≤ |F.L (b (n + 1) - r' (n + 1))|
    rw [split n hn, L_add]
    have s1 := abs_sub_abs_le_abs_sub (F.lam * F.L (b n - r' n)) (F.L (step κ (b n) - step κ (r' n)))
    rw [abs_sub_comm (F.lam * _), abs_mul] at s1
    have s2 : F.lam * |F.L (b n - r' n)| ≤ |F.lam| * |F.L (b n - r' n)| :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
    have s3 := abs_sub_abs_le_abs_sub (F.L (step κ (b n) - step κ (r' n))) (-F.L (step κ (r' n) - r' (n + 1)))
    rw [abs_neg, sub_neg_eq_add] at s3
    have s4 := dL n hn
    change (F.lam - F.axx) * |F.L (b n - r' n)| - F.axy * nr F.u (F.P (b n - r' n)) - e ≤ _
    linarith
  have h2 : ∀ n < m, Y (n + 1) ≤ F.ayy * Y n + F.ayx * X n + e' := by
    intro n hn
    have c := (contract (hb n hn.le) (ir' n hn.le)).2
    change nr F.u (F.P (b (n + 1) - r' (n + 1))) ≤ _
    rw [split n hn, P_add]
    have gc := (hb n hn.le).step_good.sub F.pw0 (ir' n hn.le).step_good
    exact (nr_add_le F.u0 (F.good_u (F.good_P gc)) (F.good_u (F.good_P (gd n hn)))).trans
      (add_le_add c (dP n hn))
  have hc : F.axy + R.a * F.ayy ≤ R.a * ν := by
    have t1 := R.hμ'; have t2 := R.hq; have t3 := R.hq1; have t4 := R.hμ
    have t5 : F.axy = R.a * (F.axy / R.a) := by field_simp
    rw [t5, ← mul_add]; refine mul_le_mul_of_nonneg_left ?_ a0.le
    rw [hν]; linarith
  have hE1 : e + R.a * e' + E ≤ ν * E := by
    have : (ν - 1) * E = e + R.a * e' := by rw [hE]; field_simp
    linarith
  have key := (back (m := m) ayx0 (fun n => nr_nonneg F.u0) h1 h2 a0.le R.hq R.q0 R.hq1 (by linarith) (by rw [hν]; linarith)
    hc hE1 (add_nonneg (mul_nonneg ayx0 E0) e0') (fun n => abs_nonneg _) (by
      change |F.L (b m - r' m)| ≤ _
      rw [rm, hend, abs_zero]
      exact add_nonneg (mul_nonneg a0.le (nr_nonneg F.u0)) E0)).2 m le_rfl
  have Y0 : Y 0 ≤ 2 * F.ry := by
    change nr F.u (F.P (b 0 - r' 0)) ≤ _
    have t : b 0 - r' 0 = (b 0 - F.bb) - (r' 0 - F.bb) := by abel
    rw [t, P_sub]
    have := nr_sub_le F.u0 (F.good_u (F.good_P (hb 0 (Nat.zero_le _)).sub_good))
      (F.good_u (F.good_P (ir' 0 (Nat.zero_le _)).sub_good))
    linarith [(hb 0 (Nat.zero_le _)).2.2.2, (ir' 0 (Nat.zero_le _)).2.2.2]
  have s := F.size_le ((hb m le_rfl).1.sub F.pw0 (ir' m le_rfl).1)
  rw [rm, hend, abs_zero, zero_mul, zero_add, ← rm] at s
  rw [← rm]
  have k : (F.ayx * E + e') / (1 - R.q) = KS R * ε := by
    rw [hE, he, he']; unfold KS; rw [← hν]; field_simp
  have t := mul_le_mul_of_nonneg_left Y0 (pow_nonneg R.q0 m)
  change nr F.u (F.P (b m - r' m)) ≤ _ at key
  rw [k] at key; linarith

end Frame
end Dyson

end

/-! ## 13. Linear part: estimates for infinitely many columns -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson

section
variable {κ σ : ℝ} (hκ : 0 < κ) (hσ : 1 ≤ σ) (hs : 2 * (κ * (σ + 1)) ≤ σ)

/-- the matrix of `Q bb` for a finite sequence `bb` -/
noncomputable def Kb (κ : ℝ) (bb : ℕ → ℝ) (K m p : ℕ) : ℝ := ∑ k ∈ range K, S κ m k p * bb k

theorem Kb_nonneg {bb : ℕ → ℝ} (hκ : 0 ≤ κ) (h0 : ∀ k, 0 ≤ bb k) (K m p : ℕ) : 0 ≤ Kb κ bb K m p :=
  sum_nonneg fun k _ => mul_nonneg (S_nonneg hκ m k p) (h0 k)

include hκ hσ hs in
/-- `Q bb y` as a sum over the columns -/
theorem Q_col {bb y : ℕ → ℝ} {K : ℕ} (hbb : ∀ k, K ≤ k → bb k = 0) (gb : Gd (pw σ) bb) (gy : Gd (pw σ) y)
    (m : ℕ) : HasSum (fun p => Kb κ bb K m p * y p) (Q κ bb y m) := by
  have h := (Q_main hκ hσ hs gb gy).1 m
  have h1 : HasSum (fun z : ℕ × ℕ => S κ m z.2 z.1 * (bb z.2 * y z.1)) (Q κ bb y m) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.2 h.hasSum
  refine h1.prod_fiberwise fun p => ?_
  have h2 : HasSum (fun k => S κ m k p * (bb k * y p)) (∑ k ∈ range K, S κ m k p * (bb k * y p)) :=
    hasSum_sum_of_ne_finset_zero fun k hk => by rw [hbb k (by simpa using hk)]; ring
  convert h2 using 1
  unfold Kb; rw [sum_mul]; refine sum_congr rfl fun k _ => ?_; ring

/-- the columns of the linear part without the growing direction -/
noncomputable def Rm (κ qb lam : ℝ) (bb v ell : ℕ → ℝ) (K m p : ℕ) : ℝ :=
  2 / qb * (Kb κ bb K m p - Kb κ bb K 0 p * bb m) - lam * v m * ell p

include hκ hσ hs in
theorem linear_col {bb v ell y : ℕ → ℝ} {K N : ℕ} (hbb : ∀ k, K ≤ k → bb k = 0) (gb : Gd (pw σ) bb)
    (hell : ∀ p, N ≤ p → ell p = 0) (gy : Gd (pw σ) y) (Ly : ∑ m ∈ range N, ell m * y m = 0) (qb lam : ℝ)
    (m : ℕ) : HasSum (fun p => Rm κ qb lam bb v ell K m p * y p)
      (((2 / qb) • (Q κ bb y - Q κ bb y 0 • bb)) m) := by
  have h1 := Q_col hκ hσ hs hbb gb gy m
  have h2 := Q_col hκ hσ hs hbb gb gy 0
  have h3 : HasSum (fun p => ell p * y p) 0 := by
    rw [← Ly]; exact hasSum_sum_of_ne_finset_zero fun k hk => by rw [hell k (by simpa using hk)]; ring
  have h4 := ((h1.sub (h2.mul_right (bb m))).mul_left (2 / qb)).sub (h3.mul_left (lam * v m))
  have e1 : (fun p => Rm κ qb lam bb v ell K m p * y p) = fun b => 2 / qb * (Kb κ bb K m b * y b
      - Kb κ bb K 0 b * y b * bb m) - lam * v m * (ell b * y b) := by funext p; unfold Rm; ring
  have e2 : ((2 / qb) • (Q κ bb y - Q κ bb y 0 • bb)) m
      = 2 / qb * (Q κ bb y m - Q κ bb y 0 * bb m) - lam * v m * 0 := by
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [e1, e2]; exact h4

include hκ hσ hs in
/-- column bounds give the contraction on all infinite sequences without the growing direction -/
theorem main_bounds {bb v ell u y : ℕ → ℝ} {K N : ℕ} (hbb : ∀ k, K ≤ k → bb k = 0) (gb : Gd (pw σ) bb)
    (hell : ∀ p, N ≤ p → ell p = 0) (Lv : ∑ m ∈ range N, ell m * v m = 1) (hu : ∀ l, 0 < u l)
    (gy : Gd (pw σ) y) (gyu : Gd u y) (y0 : y 0 = 0) (Ly : ∑ m ∈ range N, ell m * y m = 0) {qb lam ν ε : ℝ}
    (hc : ∀ p, 1 ≤ p → ∀ s : Finset ℕ, ∑ m ∈ s, u m * |Rm κ qb lam bb v ell K m p| ≤ ν * u p)
    (hl : ∀ p, 1 ≤ p → |∑ m ∈ range N, ell m * (Rm κ qb lam bb v ell K m p + lam * v m * ell p) - lam * ell p|
      ≤ ε * u p) :
    nr u ((2 / qb) • (Q κ bb y - Q κ bb y 0 • bb)) ≤ ν * nr u y
      ∧ |∑ m ∈ range N, ell m * ((2 / qb) • (Q κ bb y - Q κ bb y 0 • bb)) m| ≤ ε * nr u y := by
  have H := fun m => linear_col (v := v) hκ hσ hs hbb gb hell gy Ly qb lam m
  have e : (fun m => ∑' p, Rm κ qb lam bb v ell K m p * y p) = (2 / qb) • (Q κ bb y - Q κ bb y 0 • bb) :=
    funext fun m => (H m).tsum_eq
  constructor
  · have h := op_bound hu (G := fun m p => Rm κ qb lam bb v ell K m p * y p) (F := fun p => ν * (u p * |y p|))
      (Summable.mul_left ν gyu) (fun p s => by
        rcases Nat.eq_zero_or_pos p with rfl | hp
        · simp [y0]
        · have := mul_le_mul_of_nonneg_right (hc p hp s) (abs_nonneg (y p))
          calc _ = (∑ m ∈ s, u m * |Rm κ qb lam bb v ell K m p|) * |y p| := by
                rw [sum_mul]; refine sum_congr rfl fun m _ => ?_; rw [abs_mul]; ring
            _ ≤ _ := this
            _ = _ := by ring)
    rw [e, tsum_mul_left] at h; exact h.2.2
  · have h1 : HasSum (fun p => ∑ m ∈ range N, ell m * (Rm κ qb lam bb v ell K m p * y p))
        (∑ m ∈ range N, ell m * ((2 / qb) • (Q κ bb y - Q κ bb y 0 • bb)) m) :=
      hasSum_sum fun m _ => (H m).mul_left (ell m)
    have h2 : ∀ p, |∑ m ∈ range N, ell m * (Rm κ qb lam bb v ell K m p * y p)| ≤ ε * (u p * |y p|) := by
      intro p
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp [y0]
      · have e1 : ∑ m ∈ range N, ell m * (Rm κ qb lam bb v ell K m p * y p)
            = (∑ m ∈ range N, ell m * (Rm κ qb lam bb v ell K m p + lam * v m * ell p) - lam * ell p) * y p := by
          have : ∑ m ∈ range N, ell m * (Rm κ qb lam bb v ell K m p + lam * v m * ell p)
              = ∑ m ∈ range N, ell m * Rm κ qb lam bb v ell K m p + lam * ell p * ∑ m ∈ range N, ell m * v m := by
            rw [mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun m _ => ?_; ring
          rw [this, Lv, mul_one, add_sub_cancel_right, sum_mul]; refine sum_congr rfl fun m _ => ?_; ring
        rw [e1, abs_mul]
        calc _ ≤ ε * u p * |y p| := mul_le_mul_of_nonneg_right (hl p hp) (abs_nonneg _)
          _ = _ := by ring
    have h3 : Summable fun p => ε * (u p * |y p|) := Summable.mul_left ε gyu
    have h4 : Summable fun p => |∑ m ∈ range N, ell m * (Rm κ qb lam bb v ell K m p * y p)| :=
      Summable.of_nonneg_of_le (fun p => abs_nonneg _) h2 h3
    have h5 : Summable fun p => ‖∑ m ∈ range N, ell m * (Rm κ qb lam bb v ell K m p * y p)‖ := h4
    rw [← h1.tsum_eq]
    refine (norm_tsum_le_tsum_norm h5).trans ?_
    rw [show ε * nr u y = ∑' p, ε * (u p * |y p|) from tsum_mul_left.symm]
    exact Summable.tsum_le_tsum h2 h4 h3

/-- the coefficients decrease with the column number -/
theorem A_dec {y : ℝ} (hy : 0 ≤ y) (hσ0 : 0 < σ) {K P : ℕ} (h : y * (2 * (K + P) + 1) ≤ σ * (2 * P + 1))
    (hyσ : y ≤ σ) {k : ℕ} (hk : k ≤ K) :
    ∀ d, y ^ (k + (P + d)) * A k (P + d) ≤ y ^ (k + P) * A k P / σ ^ P * σ ^ (P + d) := by
  intro d
  induction d with
  | zero => rw [add_zero, div_mul_cancel₀ _ (by positivity)]
  | succ d ih =>
    have h1 := A_succ (P + d) k
    rw [A_comm (P + d + 1), A_comm (P + d)] at h1
    push_cast at h1
    have a : (0 : ℝ) < 2 * (P + d) + 1 := by positivity
    have h0 := A_nonneg k (P + d)
    have hkK : (k : ℝ) ≤ K := by exact_mod_cast hk
    have h2 : y * (2 * (k + P + d) + 1) ≤ σ * (2 * (P + d) + 1) := by
      have h3 : y * (2 * k) ≤ y * (2 * K) := mul_le_mul_of_nonneg_left (by linarith) hy
      have h4 : y * (2 * d) ≤ σ * (2 * d) := mul_le_mul_of_nonneg_right hyσ (by positivity)
      nlinarith
    have h5 : (y * A k (P + d + 1)) * (2 * (P + d) + 1) ≤ (σ * A k (P + d)) * (2 * (P + d) + 1) := by
      calc _ = y * (A k (P + d + 1) * (2 * (P + d) + 1)) := by ring
        _ = A k (P + d) * (y * (2 * (k + P + d) + 1)) := by rw [h1]; ring
        _ ≤ A k (P + d) * (σ * (2 * (P + d) + 1)) := mul_le_mul_of_nonneg_left h2 h0
        _ = _ := by ring
    have h6 := le_of_mul_le_mul_right h5 a
    calc y ^ (k + (P + (d + 1))) * A k (P + (d + 1)) = y ^ (k + (P + d)) * (y * A k (P + d + 1)) := by
          rw [show k + (P + (d + 1)) = k + (P + d) + 1 by ring, pow_succ]; ring_nf
      _ ≤ y ^ (k + (P + d)) * (σ * A k (P + d)) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = σ * (y ^ (k + (P + d)) * A k (P + d)) := by ring
      _ ≤ σ * (y ^ (k + P) * A k P / σ ^ P * σ ^ (P + d)) := mul_le_mul_of_nonneg_left ih hσ0.le
      _ = _ := by rw [show P + (d + 1) = P + d + 1 by ring, pow_succ]; ring

/-- the bound for all columns with a large number at once; `c m ≤ C x ^ m` are any weights -/
theorem tail_col (hκ : 0 < κ) {x : ℝ} (hx : 0 ≤ x) (hσ0 : 0 < σ) {bb c : ℕ → ℝ} (h0 : ∀ k, 0 ≤ bb k)
    {K P : ℕ} (hy : κ * (x + 1) * (2 * (K + P) + 1) ≤ σ * (2 * P + 1)) (hyσ : κ * (x + 1) ≤ σ) {C D : ℝ} (hC : 0 ≤ C)
    (hc0 : ∀ m, 0 ≤ c m) (hc : ∀ m, c m ≤ C * x ^ m) {s : Finset ℕ} (hD : ∑ m ∈ s, c m * bb m ≤ D) (d : ℕ) :
    ∑ m ∈ s, c m * (Kb κ bb (K + 1) m (P + d) + Kb κ bb (K + 1) 0 (P + d) * bb m)
      ≤ (C + D) * (∑ k ∈ range (K + 1), (κ * (x + 1)) ^ (k + P) * A k P * bb k) / σ ^ P * σ ^ (P + d) := by
  set y := κ * (x + 1) with hy'
  have y0 : 0 ≤ y := by positivity
  have hκy : κ ≤ y := by rw [hy']; nlinarith
  have D0 : 0 ≤ D := (sum_nonneg fun m _ => mul_nonneg (hc0 m) (h0 m)).trans hD
  let Z := ∑ k ∈ range (K + 1), y ^ (k + (P + d)) * A k (P + d) * bb k
  have s1 : ∑ m ∈ s, c m * Kb κ bb (K + 1) m (P + d) ≤ C * Z := by
    calc ∑ m ∈ s, c m * Kb κ bb (K + 1) m (P + d) ≤ ∑ m ∈ s, C * x ^ m * Kb κ bb (K + 1) m (P + d) :=
          sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hc m) (Kb_nonneg hκ.le h0 _ _ _)
      _ = C * ∑ k ∈ range (K + 1), (∑ m ∈ s, x ^ m * S κ m k (P + d)) * bb k := by
          unfold Kb; rw [mul_sum]
          have : ∀ m ∈ s, C * x ^ m * ∑ k ∈ range (K + 1), S κ m k (P + d) * bb k
              = ∑ k ∈ range (K + 1), C * (x ^ m * S κ m k (P + d) * bb k) := fun m _ => by
            rw [mul_sum]; refine sum_congr rfl fun k _ => ?_; ring
          rw [sum_congr rfl this, sum_comm]
          refine sum_congr rfl fun k _ => ?_
          rw [sum_mul, mul_sum]
      _ ≤ C * Z := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) hC
          exact mul_le_mul_of_nonneg_right (S_sum_le hκ.le hx k (P + d) s) (h0 k)
  have s2 : Kb κ bb (K + 1) 0 (P + d) ≤ Z := by
    refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (h0 k)
    rw [S_zero]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκ.le hκy _) (A_nonneg _ _)
  have S0 : 0 ≤ Z := sum_nonneg fun k _ => mul_nonneg (mul_nonneg (by positivity) (A_nonneg _ _)) (h0 k)
  have s3 : ∑ m ∈ s, c m * (Kb κ bb (K + 1) 0 (P + d) * bb m) ≤ D * Z := by
    calc _ = (∑ m ∈ s, c m * bb m) * Kb κ bb (K + 1) 0 (P + d) := by
          rw [sum_mul]; refine sum_congr rfl fun m _ => ?_; ring
      _ ≤ D * Z := mul_le_mul hD s2 (Kb_nonneg hκ.le h0 _ _ _) D0
  have s4 : Z ≤ (∑ k ∈ range (K + 1), y ^ (k + P) * A k P * bb k) / σ ^ P * σ ^ (P + d) := by
    rw [sum_div, sum_mul]
    refine sum_le_sum fun k hk => ?_
    have := A_dec y0 hσ0 hy hyσ (Nat.lt_succ_iff.1 (mem_range.1 hk)) d
    calc _ ≤ y ^ (k + P) * A k P / σ ^ P * σ ^ (P + d) * bb k := mul_le_mul_of_nonneg_right this (h0 k)
      _ = _ := by ring
  calc _ = ∑ m ∈ s, c m * Kb κ bb (K + 1) m (P + d) + ∑ m ∈ s, c m * (Kb κ bb (K + 1) 0 (P + d) * bb m) := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun m _ => ?_; ring
    _ ≤ (C + D) * Z := by linarith
    _ ≤ (C + D) * ((∑ k ∈ range (K + 1), y ^ (k + P) * A k P * bb k) / σ ^ P * σ ^ (P + d)) :=
        mul_le_mul_of_nonneg_left s4 (by linarith)
    _ = _ := by ring

end
end Dyson

end

/-! ## 14. The calculation with whole numbers -/

section

/-! The algorithm, for whole numbers only. A number `x` stands for `x / 2 ^ 192`.
Everything is written with bare recursors, because Lean's kernel itself runs it. -/

namespace Dyson.Num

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

def ONE : ℕ := 6277101735386680763835789423207666416102355444464034512896
def MM : ℕ := 2 ^ 370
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

end Dyson.Num

end

/-! ## 15. The calculation is right: polynomials -/

section

open Finset
open scoped BigOperators Nat

namespace Dyson.Num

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

end Dyson.Num

end

/-! ## 16. The calculation is right: bounds for one doubling -/

section

open Finset
open scoped BigOperators Nat

namespace Dyson.Num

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

end Dyson.Num

end

/-! ## 17. The numbers of the proof -/

section

open Finset
open scoped BigOperators Nat

namespace Dyson.Num

/-! ### The numbers -/

/-- `κ = 2 ^ (-5/3)`, multiplied by `2 ^ 192` and rounded down -/
def κN : ℕ := 1977163152186329286027834471693953516034327137270195060464

/-- the approximate limit, multiplied by `2 ^ 192` -/
def bbN : List ℕ := [6277101735386680763835789423207666416102355444464034512896, 2251667636848413792309647235923639302089453932010104946688, 1008177014517003513238028291704674312926406940396988923904, 434058138669895008546475582177292028601212420372815675392, 174283463683266460419590298788960029466281252938508664832, 65108254296397187980036460747266238544673315159917199360, 22712588397754410548116107164904996641193447516641689600, 7434601120275691645873861170773941946917429270947037184, 2294521952483069324589384214859345551142036297322856448, 670616608824815142605319834344201964715601191292108800, 186337724123133060733318703607041356454461051892662272, 49393797530554610763963192513463937666107888004759552, 12528987414672958795094939936611587814224230690586624, 3049352283064700149549804661211104262576738029010944, 713828929340432294359104838905306563231612558901248, 161068874558142347964714673743203582764419169386496, 35099495106495512835020382613058894665081910460416, 7399811482815912689292689550427316243932305686528, 1511675955870794058168588397643712330890683088896, 299668377439318561334121248771773723880741404672, 57721702492688429426797690217357005994619568128]

/-- the growing direction -/
def vN : List ℕ := [0, 6987182326479035109132047568286960055873490863069444702208, 5639208569066331889069905994385062797494116257345128366080, 3340905660824885346494145279232350415926018614158495318016, 1661833507586152686814732952020444311551946872432443260928, 727929687900918166522445516340288599580256503524023599104, 287945263043170268594510207072377991677366660071417708544, 104519318823752268813394884885401634476354408929579499520, 35207638749373493859255168582267897459964279821323730944, 11099315724644048976181156314670502741456193460329512960, 3296440327026048826455102399148899811362270345603055616, 927264328820964665483509878965172924650902961216552960, 248133747986040697452621610898570531077184227146465280, 63405787033963892203348662782563222524752977444470784, 15521147388454188991323132923446925668746003606405120, 3647908086777933683836397342459842417061207627268096]

/-- the functional that measures it -/
def ellN : List ℕ := [0, 784637716923335095479473677900958302012794430558004314112, 2221419398640292135252427929061891493371624958027504812032, 3202750407958551786143343141248523305614169993888038649856, 3744752873431851803070731148216992261717122218455143022592, 3918243354140497845105547636468983400996551081457925226496, 3815234754483215234697029863706724603086822538255638986752, 3527260471863534123694175804268308196893817589987647946752, 3133450022368826304406955303021776800032955765826474999808, 2695636365893005996583427926835899687299160878979951362048, 2257952859060993280326572425191745625000832392238244823040, 1848903834750399378141845964262063999495376921092255907840, 1484487877858555189062278783916714160923269590567798964224, 1171477709738989653006671888780029312965369643167358386176, 910363710959079682492975997631300415495828273248943996928, 697746370250328104097332611402236085559604995480291901440]

/-- influence of the higher moments on the lower ones -/
def tC : List ℕ := [39695354359314911523488759997745802842195787956, 2550663639770016150973883966137452367051647374809, 56088639571754152056728460021800387075766564357196, 759249016323923550963002506956666692080792635252043, 7527026783947919130961832486405509605644308359499035, 59471828173301365435999506707256684833996716323628370, 393722083074270030374460393051557959235258457351058195, 2257448852080199184497451337636497995176829613002887858, 11475428499508568509977051097092338833467755391601205816, 52627607484454766840757486966714122623667229031430842782, 220696384821364491711631651535636261484741811056858490370, 855365588087562370896203666475925553991443229387693134483, 3090636414238989258239611594831037175986781152559207360144, 10485649769021187401846230196146084111161630498111899387355, 33605100768144045301404979483322559679442259701341582582414, 102257853797059168331098507756516187250894458283461365463386, 296740294464807786557912538696323985657950004368552924591196, 824325255281389639459483748838878775353315630944771299252868, 2199425743312540488517499437243046217250565896556181975847414, 5653049695499187640539380902065162506283196638865842605161526, 14032946982332972008102340672937294744943891111150294270508238, 33722138882736283955848505566482933779857527251804111594424973, 78611261116132687745301717877201163925499669730746826224476423, 178103090573698811847185019899778671505158042341202915208160594, 392835938929446316807380658427519046246195301199086486800174082, 844836150004029903514872533339355253499091293503097279820221068, 1774044748651724767113094821368467462185985460927134171738727898, 3642039622799236817429525584644720992928504398407131688226716196, 7318531252245460894356599507714267320404348926254265151471052407, 14410286532059973203960034454471966930661190598422879541833216374, 27830723096838778095498194119494697938900415720859052248767882234, 52769219228493834509074957438475907052934497238661347544833028026, 98313448684663369186833457125580837697157586901512403635766421769, 180121941292810386054585586148713231923753992443780848689092433504, 324760479216607413528340772029730924453913045548179497040032926742, 576636813344107062390486895783351250943354383259972692324889322039, 1008937497614705805662543142408659258984311889363241009071137006784]

/-- `2 / qb` and the growth factor, multiplied by `2 ^ 20` -/
def tauN : ℕ := 1578861
def lamN : ℕ := 1496499

/-- the weights, in percent of `(43 / 25) ^ l` -/
def wtL : List ℕ := [100, 396, 170, 128, 172, 179, 154, 118]
def wtN (m : ℕ) : ℕ := wtL.getD m 100

def tD : List ℕ := dTab 74 0 1
def tKl : List ℕ := pTab ONE κN 0 74 ONE
def tKh : List ℕ := pTab ONE (κN + 1) 1 74 ONE
def tW : List ℕ := pTab 25 43 1 74 ONE
def tWl : List ℕ := pTab 25 43 0 74 ONE
def tV : List ℕ := pTab 43 25 1 37 ONE

/-- sums that the kernel can compute -/
def sumN : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

theorem sumN_eq : ∀ (n : ℕ) (f : ℕ → ℕ), sumN n f = ∑ i ∈ range n, f i
  | 0, f => by simp [sumN]
  | n + 1, f => by rw [sumN, sumN_eq n f, sum_range_succ]

def sumQ : ℕ → (ℕ → ℚ) → ℚ
  | 0, _ => 0
  | n + 1, f => sumQ n f + f n

theorem sumQ_eq : ∀ (n : ℕ) (f : ℕ → ℚ), sumQ n f = ∑ i ∈ range n, f i
  | 0, f => by simp [sumQ]
  | n + 1, f => by rw [sumQ, sumQ_eq n f, sum_range_succ]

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

theorem κ_le {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) : κ ≤ 3149802625 / 10000000000 := by
  refine (κ_bounds h0 h).2.trans ?_
  have h1 : (κN + 1) * 10000000000 ≤ 3149802625 * ONE := by decide +kernel
  rw [div_le_div_iff₀ O (by norm_num)]; exact_mod_cast h1

noncomputable abbrev σ : ℝ := 43 / 25

theorem hσ : (1 : ℝ) ≤ σ := by norm_num
theorem hs {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) : 2 * (κ * (σ + 1)) ≤ σ := by
  have := κ_le h0 h; norm_num; linarith

noncomputable def bb (l : ℕ) : ℝ := (cf bbN l : ℝ) / ONE
noncomputable def vv (l : ℕ) : ℝ := (cf vN l : ℝ) / ONE
noncomputable def ee (l : ℕ) : ℝ := (cf ellN l : ℝ) / ONE
noncomputable def uu (l : ℕ) : ℝ := (wtN l : ℝ) / 100 * σ ^ l

theorem bb_nonneg (l : ℕ) : 0 ≤ bb l := by unfold bb; positivity
theorem vv_nonneg (l : ℕ) : 0 ≤ vv l := by unfold vv; positivity
theorem ee_nonneg (l : ℕ) : 0 ≤ ee l := by unfold ee; positivity
theorem bb_zero {l : ℕ} (h : 21 ≤ l) : bb l = 0 := by unfold bb; rw [cf_big (l := bbN) h]; simp
theorem vv_zero {l : ℕ} (h : 16 ≤ l) : vv l = 0 := by unfold vv; rw [cf_big (l := vN) h]; simp
theorem ee_zero {l : ℕ} (h : 16 ≤ l) : ee l = 0 := by unfold ee; rw [cf_big (l := ellN) h]; simp

theorem wt_low (m : ℕ) : 100 ≤ wtN m := by
  rcases lt_or_ge m 8 with h | h
  · have : ∀ m < 8, 100 ≤ wtN m := by decide
    exact this m h
  · unfold wtN; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by exact h)]; rfl
theorem wt_high (m : ℕ) : wtN m ≤ 396 := by
  rcases lt_or_ge m 8 with h | h
  · have : ∀ m < 8, wtN m ≤ 396 := by decide
    exact this m h
  · unfold wtN; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by exact h)]; decide

theorem uu_low (l : ℕ) : σ ^ l ≤ uu l := by
  have h : (100 : ℝ) ≤ wtN l := by exact_mod_cast wt_low l
  have : (0 : ℝ) ≤ σ ^ l := by positivity
  unfold uu; nlinarith
theorem uu_high (l : ℕ) : uu l ≤ 396 / 100 * σ ^ l := by
  have h : (wtN l : ℝ) ≤ 396 := by exact_mod_cast wt_high l
  unfold uu; gcongr
theorem uu_pos (l : ℕ) : 0 < uu l := lt_of_lt_of_le (by positivity) (uu_low l)

/-! ### The tables are right -/

theorem tD_eq : ∀ i < tD.length, (cf tD i : ℝ) = Dn i := by
  intro i hi
  have : (cf tD i : ℝ) = Dn (0 + i) := cf_dTab 74 0 1 i (by unfold Dn; simp) (by rwa [tD, length_dTab] at hi)
  rwa [zero_add] at this

theorem tKl_low {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) (i : ℕ) : (cf tKl i : ℝ) ≤ ONE * κ ^ i :=
  pTab_low one_pos (κ_bounds h0 h).1 74 ONE i ONE le_rfl

theorem tKh_up {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) : ∀ i < tKh.length, ONE * κ ^ i ≤ (cf tKh i : ℝ) := by
  intro i hi
  exact pTab_up one_pos h0.le (κ_bounds h0 h).2 74 ONE i ONE (by rwa [tKh, length_pTab] at hi) O.le le_rfl

theorem tW_up : ∀ i < tW.length, ONE * σ ^ i ≤ (cf tW i : ℝ) := by
  intro i hi
  exact pTab_up (M := 25) (k := 43) (by norm_num) (by norm_num) (by norm_num) 74 ONE i ONE
    (by rwa [tW, length_pTab] at hi) O.le le_rfl

theorem tWl_low (i : ℕ) : (cf tWl i : ℝ) ≤ ONE * σ ^ i :=
  pTab_low (M := 25) (k := 43) (by norm_num) (by norm_num) 74 ONE i ONE le_rfl

theorem tV_up : ∀ i < tV.length, ONE * σ⁻¹ ^ i ≤ (cf tV i : ℝ) := by
  intro i hi
  exact pTab_up (M := 43) (k := 25) (by norm_num) (by norm_num) (by norm_num) 37 ONE i ONE
    (by rwa [tV, length_pTab] at hi) O.le le_rfl

/-- `A k p` as a fraction -/
def AQ (k p : ℕ) : ℚ := (((2 * (k + p))! * (k ! * p !) : ℕ) : ℚ) / (((2 * k)! * (2 * p)! * (k + p)! : ℕ) : ℚ)

theorem AQ_eq (k p : ℕ) : ((AQ k p : ℚ) : ℝ) = A k p := by
  unfold AQ; push_cast; rw [div_eq_iff (by positivity)]; exact (A_fact k p).symm

theorem tC_check : ∀ k < 37, (3149802625 / 10000000000 * (68 / 25) : ℚ) ^ (k + 37) * AQ k 37 * ONE
    ≤ cf tC k * (43 / 25) ^ 37 := by decide +kernel

theorem tab {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) : Tab κ σ 37 tD tKl tKh tW tV tC where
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
    have κl := κ_le h0 h
    have y0 : 0 ≤ κ * (σ + 1) := by positivity
    have h1 := A_dec (σ := σ) (y := κ * (σ + 1)) y0 (by norm_num) (K := 36) (P := 37)
      (by norm_num; linarith) (by norm_num; linarith) (k := k) (by omega) d
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have c := tC_check k hk
    have c' : ((3149802625 / 10000000000 * (68 / 25) : ℝ)) ^ (k + 37) * A k 37 * ONE ≤ cf tC k * (43 / 25) ^ 37 := by
      rw [← AQ_eq]; have c2 := (Rat.cast_le (K := ℝ)).2 c; push_cast at c2; exact c2
    rw [div_le_div_iff₀ (by positivity) O]
    refine le_trans ?_ c'
    have h2 : κ * (σ + 1) ≤ 3149802625 / 10000000000 * (68 / 25) := by norm_num; linarith
    gcongr
    exact A_nonneg _ _

/-! ### The matrix of the linear part -/

/-- a finite list as a sequence -/
noncomputable def sq (G : List ℕ) (l : ℕ) : ℝ := (cf G l : ℝ) / ONE

theorem sq_good (G : List ℕ) : Gd (pw σ) (sq G) :=
  (finite_size (s := range G.length) fun l hl => by
    unfold sq; rw [cf_big (by simpa using hl)]; simp).1

theorem sq_nonneg (G : List ℕ) (l : ℕ) : 0 ≤ sq G l := by unfold sq; positivity

/-- bounds for the product of the approximate limit with a finite sequence -/
theorem encl {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) {G : List ℕ} (l0 : 0 < G.length) (l1 : G.length ≤ 21) (m : ℕ) :
    (cf (quad 0 tD tKl bbN G) m : ℝ) ≤ Q κ bb (sq G) m * ONE
      ∧ Q κ bb (sq G) m * ONE ≤ (cf (quad 1 tD tKh bbN G) m : ℝ) := by
  have t := tab h0 h
  have e : ∀ (G : List ℕ) (i : ℕ), sq G i * ONE = cf G i := fun G i => by
    unfold sq; rw [div_mul_cancel₀ _ O.ne']
  constructor
  · exact quad_low h0 hσ (hs h0 h) t.hD t.hKl (sq_nonneg bbN) (sq_nonneg G) (sq_good bbN) (sq_good G)
      (fun i => (e _ i).ge) (fun i => (e _ i).ge) m
  · exact quad_up h0 hσ (hs h0 h) (a := 21) (b := G.length) (by norm_num) l0 t.hD (by have := t.lD; omega)
      (by have := t.lK; omega) t.hKh (sq_nonneg bbN) (sq_nonneg G) rfl rfl (fun i hi => bb_zero hi)
      (fun i hi => by unfold sq; rw [cf_big hi]; simp) (sq_good bbN) (sq_good G)
      (fun i _ => (e _ i).le) (fun i _ => (e _ i).le) m

/-- bound for `t (Q m - Q 0 · bb m) - l x` -/
def row (t l : ℕ) (hi lo : List ℕ) (xl xh m : ℕ) : ℕ :=
  max (t * cf hi m - (t * (cf lo 0 * cf bbN m / ONE) + l * xl)) (t * (cf hi 0 * cf bbN m / ONE + 1) + l * xh - t * cf lo m)

theorem row_spec {t l : ℕ} {hi lo : List ℕ} {xl xh m : ℕ} {Qm Q0 x : ℝ} (h1 : (cf lo m : ℝ) ≤ Qm * ONE)
    (h2 : Qm * ONE ≤ cf hi m) (h3 : (cf lo 0 : ℝ) ≤ Q0 * ONE) (h4 : Q0 * ONE ≤ cf hi 0) (h5 : (xl : ℝ) ≤ x * ONE)
    (h6 : x * ONE ≤ xh) : |t * (Qm - Q0 * bb m) - l * x| * ONE ≤ row t l hi lo xl xh m := by
  have O := O
  have b0 : (0 : ℝ) ≤ cf bbN m := Nat.cast_nonneg _
  have a1 : ((cf lo 0 * cf bbN m / ONE : ℕ) : ℝ) ≤ Q0 * bb m * ONE := by
    refine Nat.cast_div_le.trans ?_
    unfold bb; push_cast; rw [div_le_iff₀ O]
    calc _ ≤ Q0 * ONE * cf bbN m := mul_le_mul_of_nonneg_right h3 b0
      _ = _ := by field_simp
  have a2 : Q0 * bb m * ONE ≤ ((cf hi 0 * cf bbN m / ONE + 1 : ℕ) : ℝ) := by
    refine le_trans ?_ (div_up _ _ one_pos)
    unfold bb; push_cast; rw [le_div_iff₀ O]
    calc _ = Q0 * ONE * cf bbN m := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 b0
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have l0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have sub : ∀ a b : ℕ, (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := fun a b => by
    have : a ≤ (a - b) + b := by omega
    have : (a : ℝ) ≤ ((a - b : ℕ) : ℝ) + b := by exact_mod_cast this
    linarith
  rw [show |t * (Qm - Q0 * bb m) - l * x| * ONE = |t * (Qm - Q0 * bb m) - l * x| * |(ONE : ℝ)| by
    rw [abs_of_pos O], ← abs_mul]
  unfold row; rw [Nat.cast_max]
  refine abs_le'.2 ⟨le_max_of_le_left ?_, le_max_of_le_right ?_⟩
  · refine le_trans ?_ (sub _ _); push_cast at a1 ⊢
    have := mul_le_mul_of_nonneg_left h2 t0
    have := mul_le_mul_of_nonneg_left a1 t0
    have := mul_le_mul_of_nonneg_left h5 l0
    linarith
  · refine le_trans ?_ (sub _ _); push_cast at a2 ⊢
    have := mul_le_mul_of_nonneg_left h1 t0
    have := mul_le_mul_of_nonneg_left a2 t0
    have := mul_le_mul_of_nonneg_left h6 l0
    linarith

/-- a single `1` at the place `p` -/
def ep (p : ℕ) : List ℕ := List.replicate p 0 ++ [ONE]

theorem cf_ep (p i : ℕ) : cf (ep p) i = if i = p then ONE else 0 := by
  unfold cf ep
  rw [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_replicate]
  split_ifs with h1 h2 h2
  · omega
  · rw [List.getElem?_replicate, if_pos h1]; rfl
  · subst h2; simp
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

theorem sq_ep (p : ℕ) : sq (ep p) = fun i => if i = p then (1 : ℝ) else 0 := by
  funext i; unfold sq; rw [cf_ep]; split_ifs
  · exact div_self O.ne'
  · simp

theorem Kb_eq {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) (m p : ℕ) : Kb κ bb 21 m p = Q κ bb (sq (ep p)) m := by
  have h1 := Q_col h0 hσ (hs h0 h) (K := 21) (fun k hk => bb_zero hk) (sq_good bbN) (sq_good (ep p)) m
  refine HasSum.unique ?_ h1
  have : HasSum (fun q => Kb κ bb 21 m q * sq (ep p) q) (Kb κ bb 21 m p * sq (ep p) p) :=
    hasSum_single p fun q hq => by rw [sq_ep]; simp [hq]
  rwa [show sq (ep p) p = 1 by rw [sq_ep]; simp, mul_one] at this

noncomputable def qb : ℝ := 2 / (tauN / 2 ^ 20)
noncomputable def lam : ℝ := lamN / 2 ^ 20

theorem two_qb : 2 / qb = tauN / 2 ^ 20 := by unfold qb; norm_num [tauN]

noncomputable def colSum (hi lo : List ℕ) (p : ℕ) : ℕ := sumN (21 + p) fun m =>
  wtN m * cf tW m * row tauN lamN hi lo (cf vN m * cf ellN p / ONE) (cf vN m * cf ellN p / ONE + 1) m

noncomputable def colOK (p : ℕ) : Prop := colSum (quad 1 tD tKh bbN (ep p)) (quad 0 tD tKl bbN (ep p)) p * 1000
    ≤ 931 * (wtN p * cf tWl p) * 2 ^ 20 * ONE

noncomputable def ellOK (hi lo : List ℕ) (p : ℕ) : Prop :=
  tauN * dot ellN hi * ONE * 100000000
      ≤ (tauN * cf lo 0 * dot ellN bbN + lamN * cf ellN p * ONE ^ 2) * 100000000 + 21 * 2 ^ 20 * wtN p * cf tWl p * ONE ^ 2
    ∧ (tauN * cf hi 0 * dot ellN bbN + lamN * cf ellN p * ONE ^ 2) * 100000000
      ≤ tauN * dot ellN lo * ONE * 100000000 + 21 * 2 ^ 20 * wtN p * cf tWl p * ONE ^ 2

noncomputable instance (p : ℕ) : Decidable (colOK p) := by unfold colOK; infer_instance
noncomputable instance (hi lo : List ℕ) (p : ℕ) : Decidable (ellOK hi lo p) := by unfold ellOK; infer_instance

theorem cols1 : ∀ p < 20, 1 ≤ p → colOK p := by decide +kernel
theorem cols2 : ∀ p < 20, 1 ≤ p → ellOK (quad 1 tD tKh bbN (ep p)) (quad 0 tD tKl bbN (ep p)) p := by decide +kernel

/-! ### From the checks to the estimates -/

theorem pow20 : (0 : ℝ) < 2 ^ 20 := by norm_num

theorem Rm_eq {κ : ℝ} (m p : ℕ) : Rm κ qb lam bb vv ee 21 m p * 2 ^ 20
    = tauN * (Kb κ bb 21 m p - Kb κ bb 21 0 p * bb m) - lamN * (vv m * ee p) := by
  unfold Rm; rw [two_qb]; unfold lam; field_simp

theorem Rm_zero {κ : ℝ} {m p : ℕ} (h : 21 + p ≤ m) (hp : 1 ≤ p) : Rm κ qb lam bb vv ee 21 m p = 0 := by
  have h1 : Kb κ bb 21 m p = 0 := sum_eq_zero fun k hk => by
    rw [S_big κ (by have := mem_range.1 hk; omega), zero_mul]
  unfold Rm; rw [h1, bb_zero (by omega), vv_zero (by omega)]; ring

theorem Rm_row {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) {p : ℕ} (hp : p < 20) (m : ℕ) :
    |Rm κ qb lam bb vv ee 21 m p| * (2 ^ 20 * ONE) ≤ row tauN lamN (quad 1 tD tKh bbN (ep p)) (quad 0 tD tKl bbN (ep p))
      (cf vN m * cf ellN p / ONE) (cf vN m * cf ellN p / ONE + 1) m := by
  have l1 : (ep p).length = p + 1 := by simp [ep]
  have e1 := encl h0 h (G := ep p) (by omega) (by omega) m
  have e2 := encl h0 h (G := ep p) (by omega) (by omega) 0
  rw [← Kb_eq h0 h] at e1 e2
  have O := O
  have x1 : vv m * ee p * ONE = (cf vN m * cf ellN p : ℕ) / (ONE : ℝ) := by unfold vv ee; push_cast; field_simp
  have := row_spec (t := tauN) (l := lamN) (xl := cf vN m * cf ellN p / ONE) (xh := cf vN m * cf ellN p / ONE + 1)
    (x := vv m * ee p) e1.1 e1.2 e2.1 e2.2 (by rw [x1]; exact Nat.cast_div_le) (by rw [x1]; exact div_up _ _ one_pos)
  rw [← Rm_eq, abs_mul, abs_of_pos pow20] at this
  linarith

/-- column bounds for the first columns -/
theorem col_small {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) {p : ℕ} (hp : p < 20) (hp1 : 1 ≤ p) (s : Finset ℕ) :
    ∑ m ∈ s, uu m * |Rm κ qb lam bb vv ee 21 m p| ≤ 931 / 1000 * uu p := by
  have O := O
  have H : HasSum (fun m => uu m * |Rm κ qb lam bb vv ee 21 m p|)
      (∑ m ∈ range (21 + p), uu m * |Rm κ qb lam bb vv ee 21 m p|) :=
    hasSum_sum_of_ne_finset_zero fun m hm => by rw [Rm_zero (by simpa using hm) hp1]; simp
  refine (sum_le_hasSum s (fun m _ => mul_nonneg (uu_pos m).le (abs_nonneg _)) H).trans ?_
  have c := cols1 p hp hp1
  unfold colOK colSum at c
  rw [sumN_eq] at c
  have c' : (∑ m ∈ range (21 + p), (wtN m : ℝ) * cf tW m * row tauN lamN (quad 1 tD tKh bbN (ep p))
      (quad 0 tD tKl bbN (ep p)) (cf vN m * cf ellN p / ONE) (cf vN m * cf ellN p / ONE + 1) m) * 1000
      ≤ 931 * (wtN p * cf tWl p) * 2 ^ 20 * ONE := by exact_mod_cast c
  have t : ∀ m ∈ range (21 + p), uu m * |Rm κ qb lam bb vv ee 21 m p| * (100 * ONE * (2 ^ 20 * ONE))
      ≤ (wtN m : ℝ) * cf tW m * row tauN lamN (quad 1 tD tKh bbN (ep p)) (quad 0 tD tKl bbN (ep p))
        (cf vN m * cf ellN p / ONE) (cf vN m * cf ellN p / ONE + 1) m := by
    intro m hm
    have r := Rm_row h0 h hp m
    have w := tW_up m (by rw [tW, length_pTab]; have := mem_range.1 hm; omega)
    unfold uu
    calc _ = (wtN m * (ONE * σ ^ m)) * (|Rm κ qb lam bb vv ee 21 m p| * (2 ^ 20 * ONE)) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg _)) r (by positivity) (by positivity)
  have t2 := sum_le_sum t
  rw [← sum_mul] at t2
  have w2 := tWl_low p
  have w3 : 931 * ((wtN p : ℝ) * cf tWl p) * 2 ^ 20 * ONE ≤ 931 * (wtN p * (ONE * σ ^ p)) * 2 ^ 20 * ONE := by gcongr
  have fin : (∑ m ∈ range (21 + p), uu m * |Rm κ qb lam bb vv ee 21 m p|) * (100 * ONE * (2 ^ 20 * ONE)) * 1000
      ≤ (931 / 1000 * uu p) * (100 * ONE * (2 ^ 20 * ONE)) * 1000 := by
    unfold uu at t2 ⊢
    calc _ ≤ _ := mul_le_mul_of_nonneg_right t2 (by norm_num)
      _ ≤ _ := c'
      _ ≤ _ := w3
      _ = _ := by ring
  exact le_of_mul_le_mul_right (le_of_mul_le_mul_right fin (by norm_num)) (by positivity)

theorem lenEll : ellN.length ≤ 16 := by decide +kernel

theorem dot_up {F G : List ℕ} {g : ℕ → ℝ} (hg : ∀ m, g m * ONE ≤ cf G m) (lF : F.length ≤ 16) :
    (∑ m ∈ range 16, (cf F m : ℝ) / ONE * g m) * (ONE * ONE) ≤ dot F G := by
  have O := O
  rw [dot_eq F G 16 lF, sum_mul]; push_cast
  refine sum_le_sum fun m _ => ?_
  calc (cf F m : ℝ) / ONE * g m * (ONE * ONE) = cf F m * (g m * ONE) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hg m) (Nat.cast_nonneg _)

theorem dot_low {F G : List ℕ} {g : ℕ → ℝ} (hg : ∀ m, (cf G m : ℝ) ≤ g m * ONE) (lF : F.length ≤ 16) :
    (dot F G : ℝ) ≤ (∑ m ∈ range 16, (cf F m : ℝ) / ONE * g m) * (ONE * ONE) := by
  have O := O
  rw [dot_eq F G 16 lF, sum_mul]; push_cast
  refine sum_le_sum fun m _ => ?_
  calc _ ≤ (cf F m : ℝ) * (g m * ONE) := mul_le_mul_of_nonneg_left (hg m) (Nat.cast_nonneg _)
    _ = (cf F m : ℝ) / ONE * g m * (ONE * ONE) := by field_simp

/-- the functional of the first columns -/
theorem ell_small {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) {p : ℕ} (hp : p < 20) (hp1 : 1 ≤ p) :
    |∑ m ∈ range 16, ee m * (Rm κ qb lam bb vv ee 21 m p + lam * vv m * ee p) - lam * ee p| ≤ 21 / 1000000 * uu p := by
  have O := O
  have l1 : (ep p).length = p + 1 := by simp [ep]
  have e1 := fun m => encl h0 h (G := ep p) (by omega) (by omega) m
  simp only [← Kb_eq h0 h] at e1
  have c := cols2 p hp hp1
  set hi := quad 1 tD tKh bbN (ep p)
  set lo := quad 0 tD tKl bbN (ep p)
  have d1 := dot_up (F := ellN) (fun m => (e1 m).2) lenEll
  have d2 := dot_low (F := ellN) (fun m => (e1 m).1) lenEll
  have d3 : (∑ m ∈ range 16, ee m * bb m) * (ONE * ONE) = dot ellN bbN := by
    rw [dot_eq ellN bbN 16 lenEll, sum_mul]; push_cast
    refine sum_congr rfl fun m _ => ?_; unfold ee bb; field_simp
  change (∑ m ∈ range 16, ee m * Kb κ bb 21 m p) * (ONE * ONE) ≤ _ at d1
  change _ ≤ (∑ m ∈ range 16, ee m * Kb κ bb 21 m p) * (ONE * ONE) at d2
  set X := ∑ m ∈ range 16, ee m * Kb κ bb 21 m p
  set b := ∑ m ∈ range 16, ee m * bb m
  set K0 := Kb κ bb 21 0 p
  have eX : ∑ m ∈ range 16, ee m * (Rm κ qb lam bb vv ee 21 m p + lam * vv m * ee p) - lam * ee p
      = (tauN * (X - K0 * b) - lamN * ee p) / 2 ^ 20 := by
    have : ∀ m, ee m * (Rm κ qb lam bb vv ee 21 m p + lam * vv m * ee p)
        = tauN / 2 ^ 20 * (ee m * Kb κ bb 21 m p - K0 * (ee m * bb m)) := fun m => by
      unfold Rm; rw [two_qb]; ring
    rw [sum_congr rfl fun m _ => this m, ← mul_sum, sum_sub_distrib, ← mul_sum]; unfold lam; ring
  rw [eX, abs_div, abs_of_pos pow20, div_le_iff₀ pow20]
  obtain ⟨c1, c2⟩ := c
  have c1' : (tauN : ℝ) * dot ellN hi * ONE * 100000000 ≤ (tauN * cf lo 0 * dot ellN bbN + lamN * cf ellN p * ONE ^ 2)
      * 100000000 + 21 * 2 ^ 20 * wtN p * cf tWl p * ONE ^ 2 := by exact_mod_cast c1
  have c2' : ((tauN : ℝ) * cf hi 0 * dot ellN bbN + lamN * cf ellN p * ONE ^ 2) * 100000000
      ≤ tauN * dot ellN lo * ONE * 100000000 + 21 * 2 ^ 20 * wtN p * cf tWl p * ONE ^ 2 := by exact_mod_cast c2
  have b0 : 0 ≤ b := sum_nonneg fun m _ => mul_nonneg (ee_nonneg m) (bb_nonneg m)
  have k1 := (e1 0).1
  have k2 := (e1 0).2
  have w := tWl_low p
  have eel : ee p * ONE = cf ellN p := by unfold ee; rw [div_mul_cancel₀ _ O.ne']
  have ue : 21 / 1000000 * uu p * 2 ^ 20 * (ONE ^ 3 * 100000000) = 21 * 2 ^ 20 * wtN p * (ONE * σ ^ p) * ONE ^ 2 := by
    unfold uu; ring
  have w' : 21 * 2 ^ 20 * (wtN p : ℝ) * cf tWl p * ONE ^ 2 ≤ 21 / 1000000 * uu p * 2 ^ 20 * (ONE ^ 3 * 100000000) := by
    rw [ue]; gcongr
  have T0 : (0 : ℝ) ≤ tauN := Nat.cast_nonneg _
  have f1 : tauN * (X * (ONE * ONE)) * ONE ≤ tauN * dot ellN hi * ONE := by gcongr
  have f2 : tauN * dot ellN lo * ONE ≤ tauN * (X * (ONE * ONE)) * ONE := by gcongr
  have f3 : tauN * (cf lo 0 : ℝ) * dot ellN bbN ≤ tauN * (K0 * ONE) * (b * (ONE * ONE)) := by
    rw [d3]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k1 T0) (Nat.cast_nonneg _)
  have f4 : tauN * (K0 * ONE) * (b * (ONE * ONE)) ≤ tauN * (cf hi 0 : ℝ) * dot ellN bbN := by
    rw [d3]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k2 T0) (Nat.cast_nonneg _)
  have P : (0 : ℝ) < ONE ^ 3 * 100000000 := by positivity
  refine abs_le'.2 ⟨le_of_mul_le_mul_right ?_ P, le_of_mul_le_mul_right ?_ P⟩
  · have : (tauN * (X - K0 * b) - lamN * ee p) * (ONE ^ 3 * 100000000)
        = (tauN * (X * (ONE * ONE)) * ONE - tauN * (K0 * ONE) * (b * (ONE * ONE)) - lamN * (ee p * ONE) * ONE ^ 2)
          * 100000000 := by ring
    rw [this, eel]; linarith
  · have : -(tauN * (X - K0 * b) - lamN * ee p) * (ONE ^ 3 * 100000000)
        = (tauN * (K0 * ONE) * (b * (ONE * ONE)) + lamN * (ee p * ONE) * ONE ^ 2 - tauN * (X * (ONE * ONE)) * ONE)
          * 100000000 := by ring
    rw [this, eel]; linarith

/-! ### All other columns -/

def bbq (k : ℕ) : ℚ := (cf bbN k : ℚ) / ONE
def tailQ (y : ℚ) : ℚ := sumQ 21 fun k => y ^ (k + 20) * AQ k 20 * bbq k

theorem tail1 : (tauN : ℚ) / 2 ^ 20 * (396 / 100 + 566 / 100) * tailQ (3149802625 / 10000000000 * (68 / 25))
    ≤ 931 / 1000 * (43 / 25) ^ 20 := by decide +kernel
theorem tail2 : (tauN : ℚ) / 2 ^ 20 * (3643 + 164 / 1000) * tailQ (3149802625 / 10000000000 * (3 / 2))
    ≤ 21 / 1000000 * (43 / 25) ^ 20 := by decide +kernel
theorem ub_check : sumN 21 (fun m => wtN m * cf tW m * cf bbN m) ≤ 566 * ONE ^ 2 := by decide +kernel
theorem lb_check : dot ellN bbN * 1000 ≤ 164 * ONE ^ 2 := by decide +kernel
theorem lx_check : ∀ m < 16, cf ellN m * 2 ^ m ≤ 3643 * ONE := by decide +kernel

theorem tailQ_le {y : ℝ} (y0 : 0 ≤ y) {z : ℚ} (hz : y ≤ z) :
    ∑ k ∈ range (20 + 1), y ^ (k + 20) * A k 20 * bb k ≤ (tailQ z : ℚ) := by
  unfold tailQ; rw [sumQ_eq]; push_cast
  refine sum_le_sum fun k _ => ?_
  have e : ((bbq k : ℚ) : ℝ) = bb k := by unfold bbq bb; push_cast; rfl
  rw [AQ_eq, e]
  have := A_nonneg k 20; have := bb_nonneg k
  gcongr

theorem uu_big {p : ℕ} (hp : 8 ≤ p) : uu p = σ ^ p := by
  have : wtN p = 100 := by unfold wtN; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hp]; rfl
  unfold uu; rw [this]; norm_num

theorem ub_real (s : Finset ℕ) : ∑ m ∈ s, uu m * bb m ≤ 566 / 100 := by
  have O := O
  have H : HasSum (fun m => uu m * bb m) (∑ m ∈ range 21, uu m * bb m) :=
    hasSum_sum_of_ne_finset_zero fun m hm => by rw [bb_zero (by simpa using hm)]; simp
  refine (sum_le_hasSum s (fun m _ => mul_nonneg (uu_pos m).le (bb_nonneg m)) H).trans ?_
  have c := ub_check
  rw [sumN_eq] at c
  have c' : (∑ m ∈ range 21, (wtN m : ℝ) * cf tW m * cf bbN m) ≤ 566 * ONE ^ 2 := by exact_mod_cast c
  have t : ∀ m ∈ range 21, uu m * bb m * (100 * ONE ^ 2) ≤ (wtN m : ℝ) * cf tW m * cf bbN m := by
    intro m hm
    have w := tW_up m (by rw [tW, length_pTab]; have := mem_range.1 hm; omega)
    unfold uu bb
    calc _ = wtN m * (ONE * σ ^ m) * cf bbN m := by field_simp
      _ ≤ _ := by gcongr
  have t2 := sum_le_sum t
  rw [← sum_mul] at t2
  have P : (0 : ℝ) < 100 * ONE ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ P
  linarith

theorem lb_real : ∑ m ∈ range 16, ee m * bb m ≤ 164 / 1000 := by
  have O := O
  have d3 : (∑ m ∈ range 16, ee m * bb m) * (ONE ^ 2) = dot ellN bbN := by
    rw [dot_eq ellN bbN 16 lenEll, sum_mul]; push_cast
    refine sum_congr rfl fun m _ => ?_; unfold ee bb; field_simp
  have c : (dot ellN bbN : ℝ) * 1000 ≤ 164 * ONE ^ 2 := by exact_mod_cast lb_check
  have P : (0 : ℝ) < ONE ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ P
  linarith

theorem ee_le (m : ℕ) : ee m ≤ 3643 * (1 / 2) ^ m := by
  rcases lt_or_ge m 16 with hm | hm
  · have c : (cf ellN m : ℝ) * 2 ^ m ≤ 3643 * ONE := by exact_mod_cast lx_check m hm
    unfold ee; rw [div_le_iff₀ O, one_div, inv_pow]
    rw [show (3643 : ℝ) * (2 ^ m)⁻¹ * ONE = 3643 * ONE / 2 ^ m by ring, le_div_iff₀ (by positivity)]; exact c
  · rw [ee_zero hm]; positivity

theorem col_big {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) (d : ℕ) :
    (∀ s : Finset ℕ, ∑ m ∈ s, uu m * |Rm κ qb lam bb vv ee 21 m (20 + d)| ≤ 931 / 1000 * uu (20 + d))
      ∧ |∑ m ∈ range 16, ee m * (Rm κ qb lam bb vv ee 21 m (20 + d) + lam * vv m * ee (20 + d)) - lam * ee (20 + d)|
        ≤ 21 / 1000000 * uu (20 + d) := by
  have κl := κ_le h0 h
  have tau0 : (0 : ℝ) ≤ tauN / 2 ^ 20 := by positivity
  have R : ∀ m, Rm κ qb lam bb vv ee 21 m (20 + d)
      = tauN / 2 ^ 20 * (Kb κ bb 21 m (20 + d) - Kb κ bb 21 0 (20 + d) * bb m) := fun m => by
    unfold Rm; rw [two_qb, ee_zero (by omega)]; ring
  have kn := fun m => Kb_nonneg (κ := κ) (bb := bb) h0.le bb_nonneg 21 m (20 + d)
  rw [uu_big (by omega)]
  constructor
  · intro s
    have t := tail_col (κ := κ) (σ := σ) h0 (x := σ) (by norm_num) (by norm_num) (bb := bb) (c := uu) bb_nonneg
      (K := 20) (P := 20) (by norm_num; linarith) (by norm_num; linarith) (C := 396 / 100) (D := 566 / 100) (by norm_num)
      (fun m => (uu_pos m).le) uu_high (s := s) (ub_real s) d
    have q := tailQ_le (y := κ * (σ + 1)) (by positivity) (z := 3149802625 / 10000000000 * (68 / 25))
      (by push_cast; norm_num; linarith)
    have c := (Rat.cast_le (K := ℝ)).2 tail1
    push_cast at c
    calc ∑ m ∈ s, uu m * |Rm κ qb lam bb vv ee 21 m (20 + d)|
        ≤ tauN / 2 ^ 20 * ∑ m ∈ s, uu m * (Kb κ bb 21 m (20 + d) + Kb κ bb 21 0 (20 + d) * bb m) := by
          rw [mul_sum]; refine sum_le_sum fun m _ => ?_
          rw [R, abs_mul, abs_of_nonneg tau0]
          have h1 : |Kb κ bb 21 m (20 + d) - Kb κ bb 21 0 (20 + d) * bb m|
              ≤ Kb κ bb 21 m (20 + d) + Kb κ bb 21 0 (20 + d) * bb m := by
            have h2 : 0 ≤ Kb κ bb 21 0 (20 + d) * bb m := mul_nonneg (kn 0) (bb_nonneg m)
            have h3 := kn m
            exact abs_le.2 ⟨by linarith, by linarith⟩
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 tau0) (uu_pos m).le
          linarith
      _ ≤ tauN / 2 ^ 20 * _ := mul_le_mul_of_nonneg_left t tau0
      _ ≤ tauN / 2 ^ 20 * ((396 / 100 + 566 / 100) * (tailQ (3149802625 / 10000000000 * (68 / 25)) : ℚ) / σ ^ 20
            * σ ^ (20 + d)) := by gcongr
      _ = (tauN / 2 ^ 20 * (396 / 100 + 566 / 100) * (tailQ (3149802625 / 10000000000 * (68 / 25)) : ℚ))
            / σ ^ 20 * σ ^ (20 + d) := by ring
      _ ≤ (931 / 1000 * (43 / 25) ^ 20) / σ ^ 20 * σ ^ (20 + d) := by gcongr
      _ = _ := by rw [mul_div_assoc, div_self (by positivity), mul_one]
  · have t := tail_col (κ := κ) (σ := σ) h0 (x := 1 / 2) (by norm_num) (by norm_num) (bb := bb) (c := ee) bb_nonneg
      (K := 20) (P := 20) (by norm_num; linarith) (by norm_num; linarith) (C := 3643) (D := 164 / 1000) (by norm_num)
      ee_nonneg ee_le (s := range 16) lb_real d
    have q := tailQ_le (y := κ * (1 / 2 + 1)) (by positivity) (z := 3149802625 / 10000000000 * (3 / 2))
      (by push_cast; norm_num; linarith)
    have c := (Rat.cast_le (K := ℝ)).2 tail2
    push_cast at c
    rw [ee_zero (show 16 ≤ 20 + d by omega), mul_zero, sub_zero]
    calc |∑ m ∈ range 16, ee m * (Rm κ qb lam bb vv ee 21 m (20 + d) + lam * vv m * 0)|
        ≤ tauN / 2 ^ 20 * ∑ m ∈ range 16, ee m * (Kb κ bb 21 m (20 + d) + Kb κ bb 21 0 (20 + d) * bb m) := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          rw [mul_sum]; refine sum_le_sum fun m _ => ?_
          rw [mul_zero, add_zero, R, abs_mul, abs_mul, abs_of_nonneg tau0, abs_of_nonneg (ee_nonneg m)]
          have h1 : |Kb κ bb 21 m (20 + d) - Kb κ bb 21 0 (20 + d) * bb m|
              ≤ Kb κ bb 21 m (20 + d) + Kb κ bb 21 0 (20 + d) * bb m := by
            have h2 : 0 ≤ Kb κ bb 21 0 (20 + d) * bb m := mul_nonneg (kn 0) (bb_nonneg m)
            have h3 := kn m
            exact abs_le.2 ⟨by linarith, by linarith⟩
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 tau0) (ee_nonneg m)
          linarith
      _ ≤ tauN / 2 ^ 20 * _ := mul_le_mul_of_nonneg_left t tau0
      _ ≤ tauN / 2 ^ 20 * ((3643 + 164 / 1000) * (tailQ (3149802625 / 10000000000 * (3 / 2)) : ℚ) / σ ^ 20
            * σ ^ (20 + d)) := by gcongr
      _ = (tauN / 2 ^ 20 * (3643 + 164 / 1000) * (tailQ (3149802625 / 10000000000 * (3 / 2)) : ℚ))
            / σ ^ 20 * σ ^ (20 + d) := by ring
      _ ≤ (21 / 1000000 * (43 / 25) ^ 20) / σ ^ 20 * σ ^ (20 + d) := by gcongr
      _ = _ := by rw [mul_div_assoc, div_self (by positivity), mul_one]

end Dyson.Num

end

/-! ## 18. All constants together -/

section

open Finset
open scoped BigOperators Nat

namespace Dyson.Num

/-! ### The remaining checks -/

noncomputable def hiV : List ℕ := quad 1 tD tKh bbN vN
noncomputable def loV : List ℕ := quad 0 tD tKl bbN vN
noncomputable def hiB : List ℕ := quad 1 tD tKh bbN bbN
noncomputable def loB : List ℕ := quad 0 tD tKl bbN bbN
noncomputable def rowV (m : ℕ) : ℕ := row tauN lamN hiV loV (cf vN m) (cf vN m) m
noncomputable def rowB (m : ℕ) : ℕ := row 1 0 hiB loB 0 0 m

theorem k_Lv : dot ellN vN = ONE * ONE := by decide +kernel
theorem k_B : sumN 21 (fun m => cf tW m * cf bbN m) * 10000 ≤ 30438 * ONE ^ 2 := by decide +kernel
theorem k_Vs : sumN 16 (fun m => cf tW m * cf vN m) * 1000 ≤ 14157 * ONE ^ 2 := by decide +kernel
theorem k_Vu : sumN 16 (fun m => wtN m * cf tW m * cf vN m) * 1000 ≤ 26266 * (100 * ONE ^ 2) := by decide +kernel
theorem k_Ls : ∀ m < 16, cf ellN m * 10000 ≤ 1197 * cf tWl m := by decide +kernel
theorem k_vu : sumN 36 (fun m => wtN m * cf tW m * rowV m) * 10000 ≤ 18 * (100 * 2 ^ 20 * ONE ^ 2) := by
  decide +kernel
theorem k_vl : sumN 16 (fun m => cf ellN m * rowV m) * 10000000 ≤ 5 * (2 ^ 20 * ONE ^ 2) := by decide +kernel
theorem k_rs : sumN 41 (fun m => cf tW m * rowB m) * 10000000 ≤ 3 * ONE ^ 2 := by decide +kernel
theorem k_ru : sumN 41 (fun m => wtN m * cf tW m * rowB m) * 10000000 ≤ 3 * (100 * ONE ^ 2) := by decide +kernel
theorem k_rl : sumN 16 (fun m => cf ellN m * rowB m) * 1000000000000 ≤ ONE ^ 2 := by decide +kernel
theorem k_q1 : cf hiB 0 * tauN * 100000000 ≤ (2 ^ 21 * 100000000 + 24 * tauN) * ONE := by decide +kernel
theorem k_q2 : 2 ^ 21 * 100000000 * ONE ≤ (cf loB 0 * 100000000 + 24 * ONE) * tauN := by decide +kernel

/-! ### Sizes of finite sequences -/

/-- size of a finite sequence from bounds for its entries -/
theorem size_fin {w f : ℕ → ℝ} {n : ℕ} (_ : ∀ m, 0 < w m) (h0 : ∀ m, n ≤ m → f m = 0) {r : ℕ → ℕ} {c b : ℝ}
    (hc : 0 < c) (h : ∀ m < n, w m * |f m| * c ≤ r m) (hr : (sumN n r : ℝ) ≤ b * c) :
    Gd w f ∧ nr w f ≤ b := by
  have H := finite_size (v := w) (f := f) (s := range n) fun l hl => h0 l (by simpa using hl)
  refine ⟨H.1, ?_⟩
  rw [H.2]
  refine le_of_mul_le_mul_right (le_trans ?_ hr) hc
  rw [sum_mul, sumN_eq]; push_cast
  exact sum_le_sum fun m hm => h m (mem_range.1 hm)

theorem ell_fin {f : ℕ → ℝ} {r : ℕ → ℕ} {c b : ℝ} (hc : 0 < c) (h : ∀ m < 16, ee m * |f m| * c ≤ r m)
    (hr : (sumN 16 r : ℝ) ≤ b * c) : |∑ m ∈ range 16, ee m * f m| ≤ b := by
  refine le_of_mul_le_mul_right (le_trans ?_ hr) hc
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hc.le).trans ?_
  rw [sum_mul, sumN_eq]; push_cast
  refine sum_le_sum fun m hm => ?_
  rw [abs_mul, abs_of_nonneg (ee_nonneg m)]; exact h m (mem_range.1 hm)

theorem w_up {m : ℕ} (hm : m < 74) : pw σ m * ONE ≤ cf tW m := by
  have := tW_up m (by rw [tW, length_pTab]; exact hm)
  unfold pw; linarith

theorem uu_up {m : ℕ} (hm : m < 74) : uu m * (100 * ONE) ≤ wtN m * cf tW m := by
  have := w_up hm
  unfold uu; unfold pw at this
  calc _ = wtN m * (σ ^ m * ONE) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)

theorem bb_mul (m : ℕ) : |bb m| * ONE = cf bbN m := by
  rw [abs_of_nonneg (bb_nonneg m)]; unfold bb; rw [div_mul_cancel₀ _ O.ne']
theorem vv_mul (m : ℕ) : |vv m| * ONE = cf vN m := by
  rw [abs_of_nonneg (vv_nonneg m)]; unfold vv; rw [div_mul_cancel₀ _ O.ne']
theorem ee_mul (m : ℕ) : ee m * ONE = cf ellN m := by unfold ee; rw [div_mul_cancel₀ _ O.ne']

section
variable {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32)
include h0 h

theorem Q_zero_of {G : List ℕ} {m : ℕ} (hm : 20 + G.length ≤ m) :
    Q κ bb (sq G) m = 0 := by
  have h1 := Q_hasSum h0 hσ (hs h0 h) (sq_good bbN) (sq_good G) m
  refine h1.unique ?_
  have : (fun q => (q.choose m : ℝ) * (κ ^ q * ∑ z ∈ antidiagonal q, A z.1 z.2 * (sq bbN z.1 * sq G z.2))) = 0 := by
    funext q
    rcases lt_or_ge q m with hq | hq
    · rw [Nat.choose_eq_zero_of_lt hq]; simp
    · have : ∑ z ∈ antidiagonal q, A z.1 z.2 * (sq bbN z.1 * sq G z.2) = 0 := sum_eq_zero fun z hz => by
        have hz : z.1 + z.2 = q := mem_antidiagonal.1 hz
        rcases le_or_gt 21 z.1 with h2 | h2
        · rw [show sq bbN z.1 = 0 from bb_zero h2]; ring
        · rw [show sq G z.2 = 0 by unfold sq; rw [cf_big (by omega)]; simp]; ring
      rw [this]; simp
  rw [this]; exact hasSum_zero

/-- the error of the growing direction -/
theorem vec_entry (m : ℕ) : |((2 / qb) • (Q κ bb vv - Q κ bb vv 0 • bb) - lam • vv) m| * (2 ^ 20 * ONE) ≤ rowV m := by
  have e1 := encl h0 h (G := vN) (by decide) (by decide) m
  have e2 := encl h0 h (G := vN) (by decide) (by decide) 0
  have x : vv m * ONE = cf vN m := by unfold vv; rw [div_mul_cancel₀ _ O.ne']
  have r := row_spec (t := tauN) (l := lamN) (xl := cf vN m) (xh := cf vN m) (x := vv m) e1.1 e1.2 e2.1 e2.2 x.ge x.le
  have e : ((2 / qb) • (Q κ bb vv - Q κ bb vv 0 • bb) - lam • vv) m * 2 ^ 20
      = tauN * (Q κ bb (sq vN) m - Q κ bb (sq vN) 0 * bb m) - lamN * vv m := by
    change (2 / qb * (Q κ bb vv m - Q κ bb vv 0 * bb m) - lam * vv m) * 2 ^ 20 = _
    rw [two_qb]; unfold lam; change _ = tauN * (Q κ bb vv m - Q κ bb vv 0 * bb m) - lamN * vv m; field_simp
  rw [← e, abs_mul, abs_of_pos pow20] at r
  calc _ = _ := by ring
    _ ≤ _ := r

theorem vec_zero {m : ℕ} (hm : 36 ≤ m) : ((2 / qb) • (Q κ bb vv - Q κ bb vv 0 • bb) - lam • vv) m = 0 := by
  have : Q κ bb vv m = 0 := Q_zero_of h0 h (G := vN) (by exact hm)
  change 2 / qb * (Q κ bb vv m - Q κ bb vv 0 * bb m) - lam * vv m = 0
  rw [this, bb_zero (by omega), vv_zero (by omega)]; ring

theorem res_entry (m : ℕ) : |(Q κ bb bb - Q κ bb bb 0 • bb) m| * ONE ≤ rowB m := by
  have e1 := encl h0 h (G := bbN) (by decide) (by decide) m
  have e2 := encl h0 h (G := bbN) (by decide) (by decide) 0
  have r := row_spec (t := 1) (l := 0) (xl := 0) (xh := 0) (x := 0) e1.1 e1.2 e2.1 e2.2 (by simp) (by simp)
  have e : (Q κ bb bb - Q κ bb bb 0 • bb) m
      = (1 : ℕ) * (Q κ bb (sq bbN) m - Q κ bb (sq bbN) 0 * bb m) - (0 : ℕ) * (0 : ℝ) := by
    change Q κ bb bb m - Q κ bb bb 0 * bb m = (1 : ℕ) * (Q κ bb bb m - Q κ bb bb 0 * bb m) - (0 : ℕ) * (0 : ℝ)
    push_cast; ring
  rw [e]; exact r

theorem res_zero {m : ℕ} (hm : 41 ≤ m) : (Q κ bb bb - Q κ bb bb 0 • bb) m = 0 := by
  have : Q κ bb bb m = 0 := Q_zero_of h0 h (G := bbN) (by exact hm)
  change Q κ bb bb m - Q κ bb bb 0 * bb m = 0
  rw [this, bb_zero (by omega)]; ring

theorem kσ : 0 ≤ κ / σ ∧ κ / σ ≤ 18313 / 100000 := by
  have := κ_le h0 h
  exact ⟨by positivity, by rw [div_le_iff₀ (by norm_num)]; norm_num; linarith⟩

omit h0 h in
theorem qb_eq : qb = 2097152 / 1578861 := by unfold qb; norm_num [tauN]

/-- All constants of the proof together. -/
noncomputable def frame : Frame κ where
  σ := σ
  qb := qb
  lam := lam
  ν := 931 / 1000
  ε := 21 / 1000000
  Cu := 396 / 100
  B := 3.0438
  Vs := 14.157
  Vu := 26.266
  Ls := 0.1197
  Nρ := 0.0018
  lρ := 0.0000005
  rs := 0.0000003
  ru := 0.0000003
  rl := 0.000000000001
  eq := 0.00000024
  rx := 0.000004
  ry := 0.0004
  R := 0.00045663
  e0 := 0.0005094
  eN := 0.003262
  E := 0.006549
  axx := 0.0111
  axy := 0.000805
  ayx := 0.6605
  ayy := 0.97808
  resx := 0.000000000000754
  resy := 0.000000226
  bb := bb
  v := vv
  ell := ee
  u := uu
  N := 16
  hκ := h0
  hσ := hσ
  hs := hs h0 h
  u_lo := uu_low
  u_hi := uu_high
  hCu := by norm_num
  hqb := by rw [qb_eq]; norm_num
  bb0 := by
    have : cf bbN 0 = ONE := by decide +kernel
    unfold bb; rw [this]; exact div_self O.ne'
  v0 := by
    have : cf vN 0 = 0 := by decide +kernel
    unfold vv; rw [this]; simp
  gbb := sq_good bbN
  gv := sq_good vN
  Lv := by
    have O := O
    have k := k_Lv
    rw [dot_eq ellN vN 16 lenEll] at k
    have k' : ∑ m ∈ range 16, (cf ellN m : ℝ) * cf vN m = ONE * ONE := by exact_mod_cast k
    have e : ∀ m, ee m * vv m = (cf ellN m : ℝ) * cf vN m / (ONE * ONE) := fun m => by
      unfold ee vv; field_simp
    rw [sum_congr rfl fun m _ => e m, ← sum_div, k']; exact div_self (by positivity)
  hB := (size_fin (n := 21) (r := fun m => cf tW m * cf bbN m) (c := ONE * ONE) (pw_pos hσ)
    (fun m hm => bb_zero hm) (by have := O; positivity) (fun m hm => by
      calc _ = pw σ m * ONE * (|bb m| * ONE) := by ring
        _ ≤ _ := by rw [bb_mul]; push_cast; exact mul_le_mul_of_nonneg_right (w_up (by omega)) (Nat.cast_nonneg _))
    (by have k : (sumN 21 (fun m => cf tW m * cf bbN m) : ℝ) * 10000 ≤ 30438 * ONE ^ 2 := by exact_mod_cast k_B
        linarith)).2
  hVs := (size_fin (n := 16) (r := fun m => cf tW m * cf vN m) (c := ONE * ONE) (pw_pos hσ)
    (fun m hm => vv_zero hm) (by have := O; positivity) (fun m hm => by
      calc _ = pw σ m * ONE * (|vv m| * ONE) := by ring
        _ ≤ _ := by rw [vv_mul]; push_cast; exact mul_le_mul_of_nonneg_right (w_up (by omega)) (Nat.cast_nonneg _))
    (by have k : (sumN 16 (fun m => cf tW m * cf vN m) : ℝ) * 1000 ≤ 14157 * ONE ^ 2 := by exact_mod_cast k_Vs
        linarith)).2
  hVu := (size_fin (n := 16) (r := fun m => wtN m * cf tW m * cf vN m) (c := 100 * ONE * ONE) uu_pos
    (fun m hm => vv_zero hm) (by have := O; positivity) (fun m hm => by
      calc _ = uu m * (100 * ONE) * (|vv m| * ONE) := by ring
        _ ≤ _ := by rw [vv_mul]; push_cast; exact mul_le_mul_of_nonneg_right (uu_up (by omega)) (Nat.cast_nonneg _))
    (by have k : (sumN 16 (fun m => wtN m * cf tW m * cf vN m) : ℝ) * 1000 ≤ 26266 * (100 * ONE ^ 2) := by
          exact_mod_cast k_Vu
        linarith)).2
  hLs0 := by norm_num
  hLs := by
    intro f gf
    have O := O
    have l : ∀ m < 16, ee m ≤ 0.1197 * pw σ m := by
      intro m hm
      have k : (cf ellN m : ℝ) * 10000 ≤ 1197 * cf tWl m := by exact_mod_cast k_Ls m hm
      have w := tWl_low m
      unfold ee pw; rw [div_le_iff₀ O]; linarith
    calc _ ≤ ∑ m ∈ range 16, |ee m * f m| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ range 16, 0.1197 * (pw σ m * |f m|) := sum_le_sum fun m hm => by
          rw [abs_mul, abs_of_nonneg (ee_nonneg m), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (l m (mem_range.1 hm)) (abs_nonneg _)
      _ = 0.1197 * ∑ m ∈ range 16, pw σ m * |f m| := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (gf.sum_le_tsum _ fun m _ => mul_nonneg (pw_pos hσ m).le (abs_nonneg _)) (by norm_num)
  main_u := by
    intro y gy y0 Ly
    have gyu : Gd uu y := Summable.of_nonneg_of_le (fun l => mul_nonneg (uu_pos l).le (abs_nonneg _))
      (fun l => by
        have := mul_le_mul_of_nonneg_right (uu_high l) (abs_nonneg (y l))
        calc _ ≤ 396 / 100 * σ ^ l * |y l| := this
          _ = 396 / 100 * (pw σ l * |y l|) := by unfold pw; ring) (Summable.mul_left (396 / 100) gy)
    refine (main_bounds (K := 21) (N := 16) (v := vv) (ell := ee) (lam := lam) (ε := 21 / 1000000) h0 hσ (hs h0 h)
      (fun k hk => bb_zero hk) (sq_good bbN) (fun p hp => ee_zero hp) ?_ uu_pos gy gyu y0 Ly
      (fun p hp s => ?_) fun p hp => ?_).1
    · have O := O
      have k := k_Lv
      rw [dot_eq ellN vN 16 lenEll] at k
      have k' : ∑ m ∈ range 16, (cf ellN m : ℝ) * cf vN m = ONE * ONE := by exact_mod_cast k
      have e : ∀ m, ee m * vv m = (cf ellN m : ℝ) * cf vN m / (ONE * ONE) := fun m => by
        unfold ee vv; field_simp
      rw [sum_congr rfl fun m _ => e m, ← sum_div, k']; exact div_self (by positivity)
    · rcases lt_or_ge p 20 with h1 | h1
      · exact col_small h0 h h1 hp s
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1; exact (col_big h0 h d).1 s
    · rcases lt_or_ge p 20 with h1 | h1
      · exact ell_small h0 h h1 hp
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1; exact (col_big h0 h d).2
  main_l := by
    intro y gy y0 Ly
    have gyu : Gd uu y := Summable.of_nonneg_of_le (fun l => mul_nonneg (uu_pos l).le (abs_nonneg _))
      (fun l => by
        have := mul_le_mul_of_nonneg_right (uu_high l) (abs_nonneg (y l))
        calc _ ≤ 396 / 100 * σ ^ l * |y l| := this
          _ = 396 / 100 * (pw σ l * |y l|) := by unfold pw; ring) (Summable.mul_left (396 / 100) gy)
    refine (main_bounds (K := 21) (N := 16) (v := vv) (ell := ee) (lam := lam) (ν := 931 / 1000) h0 hσ (hs h0 h)
      (fun k hk => bb_zero hk) (sq_good bbN) (fun p hp => ee_zero hp) ?_ uu_pos gy gyu y0 Ly
      (fun p hp s => ?_) fun p hp => ?_).2
    · have O := O
      have k := k_Lv
      rw [dot_eq ellN vN 16 lenEll] at k
      have k' : ∑ m ∈ range 16, (cf ellN m : ℝ) * cf vN m = ONE * ONE := by exact_mod_cast k
      have e : ∀ m, ee m * vv m = (cf ellN m : ℝ) * cf vN m / (ONE * ONE) := fun m => by
        unfold ee vv; field_simp
      rw [sum_congr rfl fun m _ => e m, ← sum_div, k']; exact div_self (by positivity)
    · rcases lt_or_ge p 20 with h1 | h1
      · exact col_small h0 h h1 hp s
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1; exact (col_big h0 h d).1 s
    · rcases lt_or_ge p 20 with h1 | h1
      · exact ell_small h0 h h1 hp
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1; exact (col_big h0 h d).2
  vec_u := (size_fin (n := 36) (r := fun m => wtN m * cf tW m * rowV m) (c := 100 * ONE * (2 ^ 20 * ONE)) uu_pos
    (fun m hm => vec_zero h0 h hm) (by have := O; positivity) (fun m hm => by
      have O := O
      calc _ = uu m * (100 * ONE) * (|((2 / qb) • (Q κ bb vv - Q κ bb vv 0 • bb) - lam • vv) m| * (2 ^ 20 * ONE)) := by
            ring
        _ ≤ _ := by push_cast; exact mul_le_mul (uu_up (by omega)) (vec_entry h0 h m) (by positivity) (by positivity))
    (by have k : (sumN 36 (fun m => wtN m * cf tW m * rowV m) : ℝ) * 10000 ≤ 18 * (100 * 2 ^ 20 * ONE ^ 2) := by
          exact_mod_cast k_vu
        linarith)).2
  vec_l := ell_fin (r := fun m => cf ellN m * rowV m) (c := ONE * (2 ^ 20 * ONE)) (by have := O; positivity)
    (fun m _ => by
      calc _ = ee m * ONE * (|((2 / qb) • (Q κ bb vv - Q κ bb vv 0 • bb) - lam • vv) m| * (2 ^ 20 * ONE)) := by ring
        _ ≤ _ := by rw [ee_mul]; push_cast; exact mul_le_mul_of_nonneg_left (vec_entry h0 h m) (Nat.cast_nonneg _))
    (by have k : (sumN 16 (fun m => cf ellN m * rowV m) : ℝ) * 10000000 ≤ 5 * (2 ^ 20 * ONE ^ 2) := by
          exact_mod_cast k_vl
        linarith)
  res_s := (size_fin (n := 41) (r := fun m => cf tW m * rowB m) (c := ONE * ONE) (pw_pos hσ)
    (fun m hm => res_zero h0 h hm) (by have := O; positivity) (fun m hm => by
      have O := O
      calc _ = pw σ m * ONE * (|(Q κ bb bb - Q κ bb bb 0 • bb) m| * ONE) := by ring
        _ ≤ _ := by push_cast; exact mul_le_mul (w_up (by omega)) (res_entry h0 h m) (by positivity) (by positivity))
    (by have k : (sumN 41 (fun m => cf tW m * rowB m) : ℝ) * 10000000 ≤ 3 * ONE ^ 2 := by exact_mod_cast k_rs
        linarith)).2
  res_u := (size_fin (n := 41) (r := fun m => wtN m * cf tW m * rowB m) (c := 100 * ONE * ONE) uu_pos
    (fun m hm => res_zero h0 h hm) (by have := O; positivity) (fun m hm => by
      have O := O
      calc _ = uu m * (100 * ONE) * (|(Q κ bb bb - Q κ bb bb 0 • bb) m| * ONE) := by ring
        _ ≤ _ := by push_cast; exact mul_le_mul (uu_up (by omega)) (res_entry h0 h m) (by positivity) (by positivity))
    (by have k : (sumN 41 (fun m => wtN m * cf tW m * rowB m) : ℝ) * 10000000 ≤ 3 * (100 * ONE ^ 2) := by
          exact_mod_cast k_ru
        linarith)).2
  res_l := ell_fin (r := fun m => cf ellN m * rowB m) (c := ONE * ONE) (by have := O; positivity)
    (fun m _ => by
      calc _ = ee m * ONE * (|(Q κ bb bb - Q κ bb bb 0 • bb) m| * ONE) := by ring
        _ ≤ _ := by rw [ee_mul]; push_cast; exact mul_le_mul_of_nonneg_left (res_entry h0 h m) (Nat.cast_nonneg _))
    (by have k : (sumN 16 (fun m => cf ellN m * rowB m) : ℝ) * 1000000000000 ≤ ONE ^ 2 := by exact_mod_cast k_rl
        linarith)
  res_q := by
    have O := O
    have e2 := encl h0 h (G := bbN) (by decide) (by decide) 0
    change (cf loB 0 : ℝ) ≤ Q κ bb bb 0 * ONE ∧ Q κ bb bb 0 * ONE ≤ cf hiB 0 at e2
    have k1 : (cf hiB 0 : ℝ) * tauN * 100000000 ≤ (2 ^ 21 * 100000000 + 24 * tauN) * ONE := by exact_mod_cast k_q1
    have k2 : (2 : ℝ) ^ 21 * 100000000 * ONE ≤ (cf loB 0 * 100000000 + 24 * ONE) * tauN := by exact_mod_cast k_q2
    have t : (tauN : ℝ) = 1578861 := by norm_num [tauN]
    rw [t] at k1 k2
    rw [qb_eq]
    refine abs_le.2 ⟨le_of_mul_le_mul_right ?_ O, le_of_mul_le_mul_right ?_ O⟩ <;> norm_num at * <;> linarith [e2.1, e2.2]
  hrx := by norm_num
  hry := by norm_num
  hR := by norm_num
  he0 := by obtain ⟨k0, k1⟩ := kσ h0 h; generalize κ / σ = k at *; norm_num; linarith
  he1 := by rw [qb_eq]; norm_num
  heN := by
    obtain ⟨k0, k1⟩ := kσ h0 h; generalize κ / σ = k at *
    rw [qb_eq, div_le_iff₀ (by norm_num)]; norm_num; linarith
  hE := by
    obtain ⟨k0, k1⟩ := kσ h0 h; generalize κ / σ = k at *
    rw [qb_eq]
    have a1 : (2 * 0.00045663 * (1 + k * 3.0438) + k * (2 * 3.0438 + 2 * 0.00045663) * 0.003262)
        / (2097152 / 1578861 - 0.0005094) ≤ (0.0038185 : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]; norm_num; linarith
    have a2 : 0.0005094 / (2097152 / 1578861 * (2097152 / 1578861 - 0.0005094)) * (2 * 3.0438 * (1 + k * 3.0438))
        ≤ (0.0027388 : ℝ) := by norm_num; linarith
    norm_num at a1 a2 ⊢; linarith
  hE0 := by norm_num
  hν := by norm_num
  hε := by norm_num
  haxx := by norm_num
  haxy := by norm_num
  hayy := by norm_num
  hayx := by norm_num
  hresx := by rw [qb_eq]; norm_num
  hresy := by rw [qb_eq]; norm_num
  hinv := by norm_num

end
end Dyson.Num

end

/-! ## 19. A certificate for one magnet -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson.Num

/-! ### The start: one atom -/

/-- `Σ (b sᵢ) ^ l / (k (2 · 10 ^ 20) ^ l l!)`, multiplied by `2 ^ 192`; `sᵢ` are the squares of the spins and
`β = b / 10 ^ 20` -/
def ent (k : ℕ) (s : ℕ → ℕ) (b l : ℕ) : ℕ :=
  sumN k (fun i => (b * s i) ^ l) * ONE / (k * (200000000000000000000 ^ l * l !))

def start (k : ℕ) (s : ℕ → ℕ) (b : ℕ) : St :=
  ⟨(List.range 37).map fun l => ent k s b l, (List.range 37).map fun l => ent k s b l + 1, 2 ^ 100, 1⟩

theorem cancel_pow {t : ℝ} (ht : 0 < t) {c D L : ℝ} (hc : 0 < c) (hD : 0 < D) (hL : 0 < L) (x : ℝ) (l : ℕ) :
    t ^ l * ((c * (x / t * D) ^ l) / (c * (D ^ l * L))) = x ^ l / L := by
  rw [mul_pow, div_pow]; field_simp

theorem cf_range (f : ℕ → ℕ) (n i : ℕ) : cf ((List.range n).map f) i = if i < n then f i else 0 := by
  unfold cf; rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  split_ifs with h
  · rw [List.getElem?_range h]; rfl
  · rw [List.getElem?_eq_none (by simpa using h)]; rfl

section
variable {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) (s : ℕ → ℕ)
  (hs' : ∀ i : Fin k, a i ^ 2 = s i)

include hk hs' in
theorem start_real (b l : ℕ) : hh κ a ((b : ℝ) / 100000000000000000000) 0 l
    = (∑ i ∈ range k, ((b * s i : ℕ) : ℝ) ^ l) / (k * (200000000000000000000 ^ l * l !)) := by
  have kp : (0 : ℝ) < k := by exact_mod_cast hk
  have e0 : mom κ a ((b : ℝ) / 100000000000000000000) 0 0 = k := by
    unfold mom
    change ∑ x : Fin k, Real.exp (_ * 0) * _ = _
    simp
  have e1 : mom κ a ((b : ℝ) / 100000000000000000000) 0 l
      = (∑ i ∈ range k, ((b * s i : ℕ) : ℝ) ^ l) / (200000000000000000000 ^ l * l !) := by
    unfold mom
    change ∑ x : Fin k, Real.exp (_ * 0) * ((_ * κ ^ 0 * a x ^ 2 / 2) ^ l / l !) = _
    rw [← Fin.sum_univ_eq_sum_range (fun i => ((b * s i : ℕ) : ℝ) ^ l) k, sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [hs' x, mul_zero, Real.exp_zero, one_mul, pow_zero, mul_one]
    have : ((b : ℝ) / 100000000000000000000 * (s x : ℝ) / 2) = ((b * s x : ℕ) : ℝ) / 200000000000000000000 := by
      push_cast; ring
    rw [this, div_pow]; field_simp
  change 1 / mom κ a _ 0 0 * mom κ a _ 0 l = _
  rw [e0, e1]; field_simp

include hk hs' in
theorem start_ok (b : ℕ) (hb : ∀ i < k, b * s i * 43 ≤ 11000000000000000000000) :
    Ok σ 37 (hh κ a ((b : ℝ) / 100000000000000000000) 0) (start k s b) := by
  have O := O
  have kp : (0 : ℝ) < k := by exact_mod_cast hk
  set f := hh κ a ((b : ℝ) / 100000000000000000000) 0 with hf
  have fr : ∀ l, f l = (∑ i ∈ range k, ((b * s i : ℕ) : ℝ) ^ l) / (k * (200000000000000000000 ^ l * l !)) :=
    start_real hk a s hs' b
  have fpos : ∀ l, 0 ≤ f l := fun l => by rw [fr]; positivity
  have dpos : ∀ l, 0 < k * (200000000000000000000 ^ l * l !) := fun l => by positivity
  have fe : ∀ l, f l * ONE = ((sumN k (fun i => (b * s i) ^ l) * ONE : ℕ) : ℝ)
      / ((k * (200000000000000000000 ^ l * l !) : ℕ) : ℝ) := fun l => by
    rw [fr, sumN_eq]; push_cast; ring
  refine ⟨by simp [start], fun i => ?_, fun i hi => ?_, ?_⟩
  · change ((cf ((List.range 37).map _) i : ℕ) : ℝ) ≤ _
    rw [cf_range]; split_ifs
    · rw [fe]; exact Nat.cast_div_le
    · have := fpos i; simp only [Nat.cast_zero]; positivity
  · change _ ≤ ((cf ((List.range 37).map fun l => ent k s b l + 1) i : ℕ) : ℝ)
    rw [cf_range, if_pos hi, fe]; exact div_up _ _ (dpos i)
  · -- the rest of the series
    have X0 : (0 : ℝ) ≤ 11 / 5 := by norm_num
    have term : ∀ l, σ ^ l * f l ≤ (11 / 5) ^ l / l ! := by
      intro l
      have lf : (0 : ℝ) < l ! := by positivity
      rw [fr]
      have e : ∑ i ∈ range k, ((b * s i : ℕ) : ℝ) ^ l ≤ k * (11 / 5 / σ * 200000000000000000000) ^ l := by
        calc _ ≤ ∑ i ∈ range k, (11 / 5 / σ * 200000000000000000000 : ℝ) ^ l := by
              refine sum_le_sum fun i hi => pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
              have c : ((b * s i : ℕ) : ℝ) * 43 ≤ 11000000000000000000000 := by exact_mod_cast hb i (mem_range.1 hi)
              norm_num at c ⊢; linarith
          _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
      calc σ ^ l * ((∑ i ∈ range k, ((b * s i : ℕ) : ℝ) ^ l) / (k * (200000000000000000000 ^ l * l !)))
          ≤ σ ^ l * ((k * (11 / 5 / σ * 200000000000000000000) ^ l) / (k * (200000000000000000000 ^ l * l !))) := by
            gcongr
        _ = _ := cancel_pow (by norm_num) kp (by norm_num) lf _ _
    have H := mul_exp (11 / 5) 37
    have le1 : ∀ l, pw σ l * |tl 37 f l| ≤ (l.choose 37 : ℝ) * ((11 / 5) ^ l / l !) := by
      intro l
      unfold tl; split_ifs with hl
      · simp only [abs_zero, mul_zero]; positivity
      · rw [abs_of_nonneg (fpos l)]
        have c : (1 : ℝ) ≤ l.choose 37 := by exact_mod_cast Nat.choose_pos (by omega)
        have t0 : (0 : ℝ) ≤ (11 / 5) ^ l / l ! := by positivity
        calc _ ≤ _ := term l
          _ ≤ _ := by nlinarith
    have S1 : Summable fun l => pw σ l * |tl 37 f l| :=
      Summable.of_nonneg_of_le (fun l => mul_nonneg (pw_pos hσ l).le (abs_nonneg _)) le1 H.summable
    have b1 : nr (pw σ) (tl 37 f) ≤ Real.exp (11 / 5) * ((11 / 5) ^ 37 / 37 !) := by
      rw [← H.tsum_eq]; exact Summable.tsum_le_tsum le1 S1 H.summable
    have b2 : Real.exp (11 / 5) ≤ 27 := by
      have e1 := Real.add_one_le_exp (-(1 / 5 : ℝ))
      have e2 : Real.exp (1 / 5) ≤ 5 / 4 := by
        have p := Real.exp_pos (1 / 5 : ℝ)
        have : Real.exp (-(1 / 5 : ℝ)) * Real.exp (1 / 5) = 1 := by rw [← Real.exp_add]; simp
        nlinarith
      calc Real.exp (11 / 5) = Real.exp (1 / 5) ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (5 / 4) ^ 11 := pow_le_pow_left₀ (Real.exp_pos _).le e2 _
        _ ≤ 27 := by norm_num
    change nr (pw σ) (tl 37 f) * ONE ≤ ((2 ^ 100 : ℕ) : ℝ)
    calc nr (pw σ) (tl 37 f) * ONE ≤ 27 * ((11 / 5) ^ 37 / 37 !) * (ONE : ℝ) := by
          refine mul_le_mul_of_nonneg_right (b1.trans ?_) O.le
          exact mul_le_mul_of_nonneg_right b2 (by positivity)
      _ ≤ _ := by
          have : (37 ! : ℕ) = 13763753091226345046315979581580902400000000 := by decide +kernel
          rw [this]; norm_num [ONE]

include h0 in
omit hs' in
theorem hh_nonneg {β : ℝ} (hβ : 0 ≤ β) [Nonempty (Fin k)] (n l : ℕ) : 0 ≤ hh κ a β n l := by
  change 0 ≤ 1 / mom κ a β n 0 * mom κ a β n l
  have := mom_zero_pos κ a β n; have := mom_nonneg h0.le a hβ n l; positivity

omit hs' in
theorem hh_zero [Nonempty (Fin k)] (β : ℝ) (n : ℕ) : hh κ a β n 0 = 1 := by
  change 1 / mom κ a β n 0 * mom κ a β n 0 = 1
  have := mom_zero_pos κ a β n; field_simp

include h0 in
omit hs' in
theorem hh_good [Nonempty (Fin k)] {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) : Gd (pw σ) (hh κ a β n) :=
  (mom_good h0 hσ a hβ n).smul _

include h0 in
omit hs' in
/-- colder magnets have larger moments -/
theorem hh_mono [Nonempty (Fin k)] (τ : Fin k ≃ Fin k) (ht : ∀ i, a (τ i) = -a i) {β β' : ℝ} (hβ : 0 ≤ β)
    (hb : β ≤ β') (n l : ℕ) : hh κ a β n l ≤ hh κ a β' n l := by
  have e : ∀ β : ℝ, hh κ a β n l
      = (β * κ ^ n / 2) ^ l / l ! * mean κ a β n (fun x => (spin a n x ^ 2) ^ l) := by
    intro β
    change 1 / mom κ a β n 0 * mom κ a β n l = _
    have e0 : ∑ x : Conf (Fin k) n, Real.exp (β * bond κ a n x) = mom κ a β n 0 := by unfold mom; simp
    unfold mean; rw [mom_eq κ a β n l, e0]
    simp only [pow_mul]; ring
  rw [e, e]
  have m := mean_mono h0.le a τ ht hβ hb n l
  have m0 : 0 ≤ mean κ a β n (fun x => (spin a n x ^ 2) ^ l) := by
    unfold mean; positivity
  have c : (β * κ ^ n / 2) ^ l / l ! ≤ (β' * κ ^ n / 2) ^ l / l ! := by gcongr
  exact mul_le_mul c m m0 (by have := hβ.trans hb; positivity)

end

/-! ### The certificate -/

noncomputable def run (k : ℕ) (s : ℕ → ℕ) (b : ℕ) : St := iter 37 tD tKl tKh tW tV tC 58 (start k s b)

/-- what the kernel checks for one magnet; `s1` and `s2` are the bounds after 58 doublings, at two temperatures -/
def Good (s1 s2 : St) : Prop :=
  s1.ok ≠ 0 ∧ s2.ok ≠ 0
    ∧ dot ellN s2.hi * 10000000 ≤ dot ellN bbN * 10000000 + 18 * ONE ^ 2
    ∧ dot ellN bbN * 10000000 ≤ dot ellN s1.lo * 10000000 + 18 * ONE ^ 2
    ∧ dot ellN bbN * 10000000 + 8 * ONE ^ 2 ≤ dot ellN s2.lo * 10000000
    ∧ dot ellN s1.hi * 10000000 + 8 * ONE ^ 2 ≤ dot ellN bbN * 10000000
    ∧ sumN 37 (fun m => wtN m * cf tW m * max (cf s2.hi m - cf bbN m) (cf bbN m - cf s1.lo m)) * 1000000
        + 396 * s2.T * ONE * 1000000 ≤ 352 * (100 * ONE ^ 2)

noncomputable instance (s1 s2 : St) : Decidable (Good s1 s2) := by unfold Good; infer_instance

theorem P1 : (0 : ℝ) < ONE ^ 2 := pow_pos O 2
theorem P2 : (0 : ℝ) < ONE ^ 2 * 10000000 := mul_pos P1 (by norm_num)
theorem P3 : (0 : ℝ) < 100 * ONE * ONE := mul_pos (mul_pos (by norm_num) O) O
theorem P4 : (0 : ℝ) < 100 * ONE := mul_pos (by norm_num) O

theorem ell_bounds {f : ℕ → ℝ} {F : List ℕ} : (∀ i < 16, f i * ONE ≤ cf F i) →
    (∑ m ∈ range 16, ee m * f m) * ONE ^ 2 ≤ dot ellN F := by
  intro hf
  rw [dot_eq ellN F 16 lenEll, sum_mul]; push_cast
  refine sum_le_sum fun m hm => ?_
  calc ee m * f m * ONE ^ 2 = (ee m * ONE) * (f m * ONE) := by ring
    _ ≤ _ := by rw [ee_mul]; exact mul_le_mul_of_nonneg_left (hf m (mem_range.1 hm)) (Nat.cast_nonneg _)

theorem ell_bounds' {f : ℕ → ℝ} {F : List ℕ} : (∀ i, (cf F i : ℝ) ≤ f i * ONE) →
    (dot ellN F : ℝ) ≤ (∑ m ∈ range 16, ee m * f m) * ONE ^ 2 := by
  intro hf
  rw [dot_eq ellN F 16 lenEll, sum_mul]; push_cast
  refine sum_le_sum fun m hm => ?_
  calc _ ≤ (ee m * ONE) * (f m * ONE) := by rw [ee_mul]; exact mul_le_mul_of_nonneg_left (hf m) (Nat.cast_nonneg _)
    _ = _ := by ring

theorem certificate {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) (s : ℕ → ℕ)
    (hs' : ∀ i : Fin k, a i ^ 2 = s i) (τ : Fin k ≃ Fin k) (ht : ∀ i, a (τ i) = -a i) {b1 b2 : ℕ} (hb1 : 0 < b1)
    (hb : b1 ≤ b2) (hb2 : ∀ i < k, b2 * s i * 43 ≤ 11000000000000000000000) (good : Good (run k s b1) (run k s b2)) :
    ∃ β : ℝ, (b1 : ℝ) / 100000000000000000000 ≤ β ∧ β ≤ (b2 : ℝ) / 100000000000000000000
      ∧ ∀ n, (frame h0 h).In (hh κ a β (58 + n)) := by
  have O := O
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨ok1, ok2, g1, g2, g3, g4, g5⟩ := good
  set β₁ : ℝ := (b1 : ℝ) / 100000000000000000000 with hβ₁
  set β₂ : ℝ := (b2 : ℝ) / 100000000000000000000 with hβ₂
  have p1 : 0 < β₁ := by have : (0 : ℝ) < b1 := by exact_mod_cast hb1
                         positivity
  have p12 : β₁ ≤ β₂ := by have : (b1 : ℝ) ≤ b2 := by exact_mod_cast hb
                           exact div_le_div_of_nonneg_right this (by norm_num)
  have O1 : Ok σ 37 (hh κ a β₁ 58) (run k s b1) :=
    iter_ok h0 hσ (hs h0 h) (tab h0 h) 58 (fun n => hh κ a β₁ n) _ (hh_zero a β₁) (hh_nonneg h0 a p1.le)
      (hh_good h0 a p1.le) (fun n => hh_succ h0 hσ (hs h0 h) a τ ht p1.le n)
      (start_ok hk a s hs' b1 fun i hi => le_trans (by gcongr) (hb2 i hi)) ok1
  have p2 : 0 < β₂ := p1.trans_le p12
  have O2 : Ok σ 37 (hh κ a β₂ 58) (run k s b2) :=
    iter_ok h0 hσ (hs h0 h) (tab h0 h) 58 (fun n => hh κ a β₂ n) _ (hh_zero a β₂) (hh_nonneg h0 a p2.le)
      (hh_good h0 a p2.le) (fun n => hh_succ h0 hσ (hs h0 h) a τ ht p2.le n) (start_ok hk a s hs' b2 hb2) ok2
  obtain ⟨-, lo1, hi1, -⟩ := O1
  obtain ⟨-, lo2, hi2, T2⟩ := O2
  have eB : (∑ m ∈ range 16, ee m * bb m) * ONE ^ 2 = dot ellN bbN := by
    rw [dot_eq ellN bbN 16 lenEll, sum_mul]; push_cast
    refine sum_congr rfl fun m _ => ?_; unfold ee bb; field_simp
  have L_eq : ∀ f : ℕ → ℝ, (frame h0 h).L (f - bb) = ∑ m ∈ range 16, ee m * f m - ∑ m ∈ range 16, ee m * bb m := by
    intro f
    change ∑ m ∈ range 16, ee m * (f m - bb m) = _
    rw [← sum_sub_distrib]; refine sum_congr rfl fun m _ => ?_; ring
  have g1' : (dot ellN (run k s b2).hi : ℝ) * 10000000 ≤ dot ellN bbN * 10000000 + 18 * ONE ^ 2 := by exact_mod_cast g1
  have g2' : (dot ellN bbN : ℝ) * 10000000 ≤ dot ellN (run k s b1).lo * 10000000 + 18 * ONE ^ 2 := by exact_mod_cast g2
  have g3' : (dot ellN bbN : ℝ) * 10000000 + 8 * ONE ^ 2 ≤ dot ellN (run k s b2).lo * 10000000 := by exact_mod_cast g3
  have g4' : (dot ellN (run k s b1).hi : ℝ) * 10000000 + 8 * ONE ^ 2 ≤ dot ellN bbN * 10000000 := by exact_mod_cast g4
  have P := P2
  have g5' : (sumN 37 (fun m => wtN m * cf tW m * max (cf (run k s b2).hi m - cf bbN m) (cf bbN m - cf (run k s b1).lo m)) : ℝ)
      * 1000000 + 396 * (run k s b2).T * ONE * 1000000 ≤ 352 * (100 * ONE ^ 2) := by exact_mod_cast g5
  clear g1 g2 g3 g4 g5
  have inside : ∀ β ∈ Set.Icc β₁ β₂, (frame h0 h).In (hh κ a β 58) := by
    intro β hβ
    have pβ : 0 < β := p1.trans_le hβ.1
    set f := hh κ a β 58 with hf
    have f1 : ∀ l, hh κ a β₁ 58 l ≤ f l := hh_mono h0 a τ ht p1.le hβ.1 58
    have f2 : ∀ l, f l ≤ hh κ a β₂ 58 l := hh_mono h0 a τ ht pβ.le hβ.2 58
    have fpos : ∀ l, 0 ≤ f l := hh_nonneg h0 a pβ.le 58
    have gf : Gd (pw σ) f := hh_good h0 a pβ.le 58
    have up : ∀ i < 37, f i * ONE ≤ cf (run k s b2).hi i := fun i hi =>
      (mul_le_mul_of_nonneg_right (f2 i) O.le).trans (hi2 i hi)
    have dn : ∀ i, (cf (run k s b1).lo i : ℝ) ≤ f i * ONE := fun i =>
      (lo1 i).trans (mul_le_mul_of_nonneg_right (f1 i) O.le)
    have x1 := ell_bounds (f := f) (F := (run k s b2).hi) fun i hi => up i (by omega)
    have x2 := ell_bounds' (f := f) (F := (run k s b1).lo) dn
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
    have T3 : nr (pw σ) (tl 37 f) * ONE ≤ (run k s b2).T := by
      refine le_trans (mul_le_mul_of_nonneg_right (nr_mono (pw_pos hσ) (fun l => ?_)
        (Gd_mono (pw_pos hσ) (tl_abs 37 _) (hh_good h0 a p2.le 58))) O.le) T2
      unfold tl; split_ifs
      · simp
      · rw [abs_of_nonneg (fpos l), abs_of_nonneg ((fpos l).trans (f2 l))]; exact f2 l
    have sz : nr uu (f - bb) ≤ 0.000352 := by
      have a1 := nr_add_le uu_pos ((frame h0 h).good_u gh) ((frame h0 h).good_u gt)
      have a2 := (frame h0 h).nr_u_le gt
      change nr uu (tl 37 f) ≤ 396 / 100 * nr (pw σ) (tl 37 f) at a2
      change nr uu (hd 37 (f - bb) + tl 37 f) ≤ nr uu (hd 37 (f - bb)) + nr uu (tl 37 f) at a1
      rw [← split] at a1
      set r : ℕ → ℕ := fun m => wtN m * cf tW m * max (cf (run k s b2).hi m - cf bbN m) (cf bbN m - cf (run k s b1).lo m)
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
            ≤ ((max (cf (run k s b2).hi m - cf bbN m) (cf bbN m - cf (run k s b1).lo m) : ℕ) : ℝ) := by
          rw [show |f m - bb m| * ONE = |f m - bb m| * |(ONE : ℝ)| by rw [abs_of_pos O], ← abs_mul, Nat.cast_max]
          refine abs_le'.2 ⟨le_max_of_le_left (le_trans ?_ (sub _ _)), le_max_of_le_right (le_trans ?_ (sub _ _))⟩
          · have := up m hm; linarith
          · have := dn m; linarith
        calc _ = uu m * (100 * ONE) * (|f m - bb m| * ONE) := by ring
          _ ≤ _ := by
            rw [hr]; push_cast at e2 ⊢
            exact mul_le_mul (uu_up (by omega)) e2 (mul_nonneg (abs_nonneg _) O.le)
              (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have a4 : nr (pw σ) (tl 37 f) ≤ ((run k s b2).T : ℝ) / ONE := by rw [le_div_iff₀ O]; exact T3
      have a5 : (sumN 37 r : ℝ) / (100 * ONE * ONE) + 396 / 100 * (((run k s b2).T : ℝ) / ONE) ≤ 0.000352 := by
        rw [div_add' _ _ _ P3.ne', div_le_iff₀ P3]
        have : 396 / 100 * (((run k s b2).T : ℝ) / ONE) * (100 * ONE * ONE) = 396 * (run k s b2).T * ONE := by
          field_simp
        rw [this]; linarith
      linarith
    refine ⟨gf, hh_zero a β 58, xL.trans ?_, ?_⟩
    · change (0.0000018 : ℝ) ≤ 0.000004; norm_num
    · change nr uu (f - bb - (frame h0 h).L (f - bb) • vv) ≤ 0.0004
      have a1 := nr_sub_le uu_pos ((frame h0 h).good_u gd) (((frame h0 h).good_u (sq_good vN)).smul ((frame h0 h).L (f - bb)))
      rw [nr_smul] at a1
      change nr uu (f - bb - (frame h0 h).L (f - bb) • vv) ≤ nr uu (f - bb) + |(frame h0 h).L (f - bb)| * nr uu vv at a1
      have a2 : nr uu vv ≤ 26.266 := (frame h0 h).hVu
      have a3 : |(frame h0 h).L (f - bb)| * nr uu vv ≤ 0.0000018 * 26.266 :=
        mul_le_mul xL a2 (nr_nonneg uu_pos) (by norm_num)
      norm_num at a3 sz ⊢; linarith
  have hlo : (frame h0 h).L (hh κ a β₁ 58 - bb) ≤ -0.0000008 := by
    rw [L_eq]
    have x1 := ell_bounds (f := hh κ a β₁ 58) (F := (run k s b1).hi) fun i hi => hi1 i (by omega)
    refine le_of_mul_le_mul_right ?_ P
    have : (∑ m ∈ range 16, ee m * hh κ a β₁ 58 m - ∑ m ∈ range 16, ee m * bb m) * (ONE ^ 2 * 10000000)
        = (∑ m ∈ range 16, ee m * hh κ a β₁ 58 m) * ONE ^ 2 * 10000000
          - (∑ m ∈ range 16, ee m * bb m) * ONE ^ 2 * 10000000 := by ring
    rw [this, eB]; linarith
  have hhi : 0.0000008 ≤ (frame h0 h).L (hh κ a β₂ 58 - bb) := by
    rw [L_eq]
    have x1 := ell_bounds' (f := hh κ a β₂ 58) (F := (run k s b2).lo) lo2
    refine le_of_mul_le_mul_right ?_ P
    have : (∑ m ∈ range 16, ee m * hh κ a β₂ 58 m - ∑ m ∈ range 16, ee m * bb m) * (ONE ^ 2 * 10000000)
        = (∑ m ∈ range 16, ee m * hh κ a β₂ 58 m) * ONE ^ 2 * 10000000
          - (∑ m ∈ range 16, ee m * bb m) * ONE ^ 2 * 10000000 := by ring
    rw [this, eB]; linarith
  obtain ⟨β, hβ, hin⟩ := critical (frame h0 h) a τ ht p1 p12 58 inside (ζ := 0.0000008) (μ := 1.005)
    (by norm_num) (by change (0.0000008 : ℝ) ≤ 0.000004; norm_num) (by norm_num)
    (by
      change (0.000805 : ℝ) * 0.0004 + 0.000000000000754 ≤ (lam - 0.0111 - 1.005) * 0.0000008
      unfold lam; norm_num [lamN]) hlo hhi
  exact ⟨β, hβ.1, hβ.2, hin⟩

end Dyson.Num

end

/-! ## 20. Small portions for the kernel -/

section

/-! ### Doing the calculation in small portions

`lit% e` runs the calculation `e` in compiled code and puts the resulting numbers into the file. Nothing has to be
believed here: Lean's kernel does the same calculation once more and compares. -/

namespace Dyson.Num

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
  ⟨ONE :: ((cl.take 37).drop 1).map fun c => c * ONE / h0,
   ONE :: List.zipWith (fun c v => (c + (E * v / ONE + 1)) * ONE / l0 + 1) ((ch.take 37).drop 1) (tV.drop 1),
   ((List.zipWith (· * ·) (ch.drop 37) (tW.drop 37)).sum / ONE + 1 + E) * ONE / l0 + 1,
   s.ok * min 1 l0⟩

def iter : ℕ → St → St
  | 0, s => s
  | k + 1, s => iter k (dbl s)

end Fast

unsafe def evalStUnsafe (e : Expr) : MetaM St := evalExpr St (mkConst ``St) e
@[implemented_by evalStUnsafe] opaque evalSt (e : Expr) : MetaM St

elab "lit% " t:term : term => do
  let e ← elabTermEnsuringType t (mkConst ``St)
  synthesizeSyntheticMVarsNoPostponing
  return toExpr (← evalSt (← instantiateMVars e))

/-- the calculation of the kernel, `n` doublings -/
noncomputable def it (n : ℕ) (s : St) : St := iter 37 tD tKl tKh tW tV tC n s

theorem it_add (i j : ℕ) (s : St) : it (i + j) s = it j (it i s) := by
  induction i generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.succ_add]; exact ih _

theorem run_eq (k : ℕ) (s : ℕ → ℕ) (b : ℕ) {s1 s2 s3 s4 s5 s6 : St} (h1 : it 10 (start k s b) = s1) (h2 : it 10 s1 = s2)
    (h3 : it 10 s2 = s3) (h4 : it 10 s3 = s4) (h5 : it 9 s4 = s5) (h6 : it 9 s5 = s6) : run k s b = s6 := by
  change it 58 _ = _
  rw [show (58 : ℕ) = 10 + (10 + (10 + (10 + (9 + 9)))) from rfl, it_add, h1, it_add, h2, it_add, h3, it_add, h4, it_add,
    h5, h6]

/-- `calculate n := k s b` : the magnet with `k` states, the squares `s` of the spins and the temperature `b / 10 ^ 20`;
the numbers after 58 doublings are called `n_6`, and `n : run k s b = n_6` -/
macro "calculate " n:ident " := " k:num ppSpace s:term:max ppSpace b:num : command => do
  let nm (i : ℕ) := mkIdent (n.getId.appendAfter s!"_{i}")
  let eq (i : ℕ) := mkIdent (n.getId.appendAfter s!"_eq{i}")
  let cmds ← `(
    def $(nm 1) : St := lit% (Fast.iter 10 (start $k $s $b))
    theorem $(eq 1) : it 10 (start $k $s $b) = $(nm 1) := by decide +kernel
    def $(nm 2) : St := lit% (Fast.iter 10 $(nm 1))
    theorem $(eq 2) : it 10 $(nm 1) = $(nm 2) := by decide +kernel
    def $(nm 3) : St := lit% (Fast.iter 10 $(nm 2))
    theorem $(eq 3) : it 10 $(nm 2) = $(nm 3) := by decide +kernel
    def $(nm 4) : St := lit% (Fast.iter 10 $(nm 3))
    theorem $(eq 4) : it 10 $(nm 3) = $(nm 4) := by decide +kernel
    def $(nm 5) : St := lit% (Fast.iter 9 $(nm 4))
    theorem $(eq 5) : it 9 $(nm 4) = $(nm 5) := by decide +kernel
    def $(nm 6) : St := lit% (Fast.iter 9 $(nm 5))
    theorem $(eq 6) : it 9 $(nm 5) = $(nm 6) := by decide +kernel
    theorem $n : run $k $s $b = $(nm 6) :=
      run_eq $k $s $b $(eq 1) $(eq 2) $(eq 3) $(eq 4) $(eq 5) $(eq 6))
  return cmds

end calculation

end Dyson.Num

end

/-! ## 21. The magnet with the spins 1, -1 reaches the region -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson

/-- Consequence: the mean value of `S ^ 4` divided by the square of the mean value of `S ^ 2` converges to
`W 2 / W 1 ^ 2`. If two magnets have the same limit `W`, they also share this number. -/
theorem HasLimit.ratio {κ : ℝ} (h0 : 0 < κ) {k : ℕ} {a : Fin k → ℝ} {β : ℝ} (hβ : 0 < β) {W : ℕ → ℝ}
    (h : HasLimit κ a β W) (w : 0 < W 1) :
    Tendsto (fun n => mean κ a β n (fun x => spin a n x ^ 4) / mean κ a β n (fun x => spin a n x ^ 2) ^ 2) atTop
      (𝓝 (W 2 / W 1 ^ 2)) := by
  have pull : ∀ n l : ℕ, mean κ a β n (fun x => (β * κ ^ n * spin a n x ^ 2) ^ l)
      = (β * κ ^ n) ^ l * mean κ a β n (fun x => spin a n x ^ (2 * l)) := by
    intro n l; unfold mean
    rw [← mul_div_assoc, mul_sum]; congr 1; refine sum_congr rfl fun x _ => ?_
    change Real.exp (β * bond κ a n x) * (β * κ ^ n * spin a n x ^ 2) ^ l
      = (β * κ ^ n) ^ l * (Real.exp (β * bond κ a n x) * spin a n x ^ (2 * l))
    rw [mul_pow, pow_mul]; ring
  refine ((h 2).div ((h 1).pow 2) (by positivity)).congr fun n => ?_
  have c : 0 < β * κ ^ n := by positivity
  change mean κ a β n (fun x => (β * κ ^ n * spin a n x ^ 2) ^ 2)
    / mean κ a β n (fun x => (β * κ ^ n * spin a n x ^ 2) ^ 1) ^ 2 = _
  rw [pull n 2, pull n 1, pow_one, mul_pow (β * κ ^ n), mul_div_mul_left _ _ (by positivity)]

namespace Num

variable {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32)

/-- a sequence that follows the doubling and stays in the region has a limit in the region -/
theorem has_limit {b : ℕ → ℕ → ℝ} (hb : ∀ n, (frame h0 h).In (b n)) (sb : ∀ n, b (n + 1) = step κ (b n)) (l : ℕ) :
    ∃ w, Tendsto (fun n => b n l) atTop (𝓝 w) := by
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (r := 0.985)
    (C := (0.01 * (frame h0 h).Vs + 1) * (2 * (frame h0 h).ry)) (by norm_num) fun n => ?_)
  rw [Real.dist_eq]
  exact Frame.same_limit (F := frame h0 h) (a := 0.01) (q := 0.985) (μ := 1.3) (by norm_num)
    (by change (0.97808 : ℝ) + 0.6605 * 0.01 ≤ 0.985; norm_num) (by norm_num) (by norm_num)
    (by change (1.3 : ℝ) + 0.000805 / 0.01 ≤ lam - 0.0111; unfold lam; norm_num [lamN])
    hb (fun n => hb (n + 1)) sb (fun n => sb (n + 1)) l n

/-- two such sequences have the same limit -/
theorem limit_eq {b b' : ℕ → ℕ → ℝ} (hb : ∀ n, (frame h0 h).In (b n)) (sb : ∀ n, b (n + 1) = step κ (b n))
    (hb' : ∀ n, (frame h0 h).In (b' n)) (sb' : ∀ n, b' (n + 1) = step κ (b' n)) {l : ℕ} {w : ℝ}
    (hw : Tendsto (fun n => b n l) atTop (𝓝 w)) : Tendsto (fun n => b' n l) atTop (𝓝 w) := by
  have d := Frame.same_limit (F := frame h0 h) (a := 0.01) (q := 0.985) (μ := 1.3) (by norm_num)
    (by change (0.97808 : ℝ) + 0.6605 * 0.01 ≤ 0.985; norm_num) (by norm_num) (by norm_num)
    (by change (1.3 : ℝ) + 0.000805 / 0.01 ≤ lam - 0.0111; unfold lam; norm_num [lamN]) hb' hb sb' sb l
  have g : Tendsto (fun n : ℕ => (0.01 * (frame h0 h).Vs + 1) * (2 * (frame h0 h).ry) * (0.985 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul
      ((0.01 * (frame h0 h).Vs + 1) * (2 * (frame h0 h).ry))
  have t : Tendsto (fun n => b' n l - b n l) atTop (𝓝 0) := squeeze_zero_norm d g
  simpa using t.add hw

/-! ### The magnet with the spins 1 and -1 -/

set_option Elab.async false

calculate ising_warm := 2 (fun _ => 1) 117903017044625401791
calculate ising_cold := 2 (fun _ => 1) 117903017044628544848

theorem good_ising : Good (run 2 (fun _ => 1) 117903017044625401791) (run 2 (fun _ => 1) 117903017044628544848) := by
  rw [ising_warm, ising_cold]; decide +kernel

/-- reversing the order of the spins -/
def rev (k : ℕ) : Fin k ≃ Fin k := Fin.revPerm

section
variable {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) (s : ℕ → ℕ) (hs' : ∀ i : Fin k, a i ^ 2 = s i)
  (ht : ∀ i, a (rev k i) = -a i) {b1 b2 : ℕ} (hb1 : 0 < b1) (hb : b1 ≤ b2)
  (hb2 : ∀ i < k, b2 * s i * 43 ≤ 11000000000000000000000) (good : Good (run k s b1) (run k s b2))
include hk hs' ht hb1 hb hb2 good

theorem exists_critical : ∃ β : ℝ, (b1 : ℝ) / 100000000000000000000 ≤ β ∧ β ≤ (b2 : ℝ) / 100000000000000000000
    ∧ ∀ n, (frame h0 h).In (hh κ a β (58 + n)) :=
  certificate h0 h hk a s hs' (rev k) ht hb1 hb hb2 good

end

end Num

end Dyson

end

/-! ## 22. Inequalities for all magnets -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson

/-! ### Inequalities for all magnets -/

/-- Chebyshev's sum inequality: two quantities that grow together have a mean product at least as large as the product of
the mean values. -/
theorem cheb {α : Type} (s : Finset α) (W f g : α → ℝ) (hW : ∀ x, 0 ≤ W x)
    (h : ∀ x y, 0 ≤ (f x - f y) * (g x - g y)) :
    (∑ x ∈ s, W x * f x) * (∑ x ∈ s, W x * g x) ≤ (∑ x ∈ s, W x) * ∑ x ∈ s, W x * (f x * g x) := by
  have e : ∑ x ∈ s, ∑ y ∈ s, W x * W y * ((f x - f y) * (g x - g y))
      = 2 * ((∑ x ∈ s, W x) * (∑ x ∈ s, W x * (f x * g x)) - (∑ x ∈ s, W x * f x) * (∑ x ∈ s, W x * g x)) := by
    have e1 : ∀ x y, W x * W y * ((f x - f y) * (g x - g y)) = (W x * (f x * g x)) * W y
        - (W x * f x) * (W y * g y) - (W x * g x) * (W y * f y) + W x * (W y * (f y * g y)) := fun x y => by ring
    simp only [e1, sum_add_distrib, sum_sub_distrib, ← sum_mul_sum]; ring
  have p : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, W x * W y * ((f x - f y) * (g x - g y)) :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (hW x) (hW y)) (h x y)
  linarith

section
variable {ι : Type} [Fintype ι] [Nonempty ι] (κ : ℝ) (a : ι → ℝ) (β : ℝ)

theorem weight_pos (n : ℕ) : 0 < ∑ x : Conf ι n, Real.exp (β * bond κ a n x) := by
  have := conf_nonempty (ι := ι) n
  exact sum_pos (fun x _ => Real.exp_pos _) univ_nonempty

/-- Twice as many atoms have at least twice the mean square of the spin. -/
theorem mean_sq_double {κ β : ℝ} (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (n : ℕ) :
    2 * mean κ a β n (fun x => spin a n x ^ 2) ≤ mean κ a β (n + 1) fun x => spin a (n + 1) x ^ 2 := by
  let w : Conf ι n → ℝ := fun x => Real.exp (β * bond κ a n x)
  let s : Conf ι n → ℝ := spin a n
  let W : Conf ι n × Conf ι n → ℝ := fun x => w x.1 * w x.2
  let f : Conf ι n × Conf ι n → ℝ := fun x => (s x.1 + s x.2) ^ 2
  let t := β * κ ^ (n + 1) / 2
  have t0 : 0 ≤ t := by positivity
  have hW : ∀ x, 0 ≤ W x := fun x => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have Z := weight_pos κ a β n
  have Z' := weight_pos κ a β (n + 1)
  have e1 : ∀ x : Conf ι n × Conf ι n, Real.exp (β * bond κ a (n + 1) x) = W x * Real.exp (t * f x) := by
    intro x
    change Real.exp (β * (bond κ a n x.1 + bond κ a n x.2 + κ ^ (n + 1) / 2 * (s x.1 + s x.2) ^ 2)) = _
    simp only [W, w, f, t]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have c := cheb univ W f (fun x => Real.exp (t * f x)) hW fun x y => by
    rcases le_total (f x) (f y) with h | h
    · have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h t0)
      nlinarith
    · have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h t0)
      nlinarith
  have eW : ∑ x, W x = (∑ x, w x) * ∑ x, w x := by
    simp only [W]; rw [Fintype.sum_prod_type, sum_mul_sum]
  have eWf : 2 * (∑ x, w x * s x ^ 2) * (∑ x, w x) ≤ ∑ x, W x * f x := by
    have : ∑ x, W x * f x = 2 * (∑ x, w x * s x ^ 2) * (∑ x, w x) + 2 * (∑ x, w x * s x) ^ 2 := by
      simp only [W, f]; rw [Fintype.sum_prod_type]
      have e : ∀ x y, w x * w y * (s x + s y) ^ 2
          = (w x * s x ^ 2) * w y + 2 * ((w x * s x) * (w y * s y)) + w x * (w y * s y ^ 2) := fun x y => by ring
      simp only [e, sum_add_distrib, ← mul_sum, ← sum_mul]; ring
    rw [this]; nlinarith [sq_nonneg (∑ x, w x * s x)]
  have num : mean κ a β (n + 1) (fun x => spin a (n + 1) x ^ 2)
      = (∑ x, W x * (f x * Real.exp (t * f x))) / ∑ x, W x * Real.exp (t * f x) := by
    unfold mean
    change (∑ x : Conf ι n × Conf ι n, _) / (∑ x : Conf ι n × Conf ι n, _) = _
    congr 1
    · refine sum_congr rfl fun x _ => ?_
      rw [e1]; change _ * f x = _; ring
    · exact sum_congr rfl fun x _ => e1 x
  have den : 0 < ∑ x, W x * Real.exp (t * f x) := by
    have : ∑ x, W x * Real.exp (t * f x) = ∑ x : Conf ι (n + 1), Real.exp (β * bond κ a (n + 1) x) :=
      sum_congr rfl fun x _ => (e1 x).symm
    rw [this]; exact Z'
  rw [num, le_div_iff₀ den]
  have hz : 0 < ∑ x, w x := Z
  unfold mean
  change 2 * ((∑ x, w x * s x ^ 2) / ∑ x, w x) * _ ≤ _
  have h3 : 2 * (∑ x, w x * s x ^ 2) * (∑ x, w x) * (∑ x, W x * Real.exp (t * f x))
      ≤ (∑ x, w x) * (∑ x, w x) * ∑ x, W x * (f x * Real.exp (t * f x)) := by
    rw [← eW]; exact (mul_le_mul_of_nonneg_right eWf den.le).trans c
  rw [show 2 * ((∑ x, w x * s x ^ 2) / ∑ x, w x) * (∑ x, W x * Real.exp (t * f x))
    = 2 * (∑ x, w x * s x ^ 2) * (∑ x, w x) * (∑ x, W x * Real.exp (t * f x)) / ((∑ x, w x) * ∑ x, w x) by
      field_simp]
  rw [div_le_iff₀ (mul_pos hz hz)]; linarith

/-- the moments grow at least like those of a constant -/
theorem mean_pow {κ β : ℝ} (n j : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    mean κ a β n (fun x => (c * spin a n x ^ 2) ^ 1) * mean κ a β n (fun x => (c * spin a n x ^ 2) ^ j)
      ≤ mean κ a β n fun x => (c * spin a n x ^ 2) ^ (j + 1) := by
  have Z := weight_pos κ a β n
  have h := cheb univ (fun x : Conf ι n => Real.exp (β * bond κ a n x)) (fun x => (c * spin a n x ^ 2) ^ 1)
    (fun x => (c * spin a n x ^ 2) ^ j) (fun x => (Real.exp_pos _).le) fun x y => by
      have h1 : 0 ≤ c * spin a n x ^ 2 := by positivity
      have h2 : 0 ≤ c * spin a n y ^ 2 := by positivity
      rw [pow_one, pow_one]
      rcases le_total (c * spin a n x ^ 2) (c * spin a n y ^ 2) with h | h
      · have := pow_le_pow_left₀ h1 h j; nlinarith
      · have := pow_le_pow_left₀ h2 h j; nlinarith
  unfold mean
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos Z Z) Z]
  have e : ∑ x : Conf ι n, Real.exp (β * bond κ a n x) * (c * spin a n x ^ 2) ^ (j + 1)
      = ∑ x : Conf ι n, Real.exp (β * bond κ a n x) * ((c * spin a n x ^ 2) ^ 1 * (c * spin a n x ^ 2) ^ j) :=
    sum_congr rfl fun x _ => by ring
  rw [e]; nlinarith

end

end Dyson

end

/-! ## 23. Cold magnets: a lower bound for one doubling -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson

/-! ### The cold side: a lower bound for one doubling -/

/-- the moments of the sum of two independent equal spins, up to a factor -/
noncomputable def Zm (M : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ z ∈ antidiagonal q, ((2 * q).choose (2 * z.1) : ℝ) * (M z.1 * M z.2)

/-- part of the binomial coefficient -/
def bin (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => (2 * l + 1).choose (2 * j + 1)

theorem bin_split (l j : ℕ) : (2 * (l + 2)).choose (2 * (j + 1))
    = ((2 * (l + 1)).choose (2 * (j + 1)) + 2 * bin l (j + 1))
      + ((2 * (l + 1)).choose (2 * j) + 2 * (2 * l + 1).choose (2 * j)) := by
  have h1 := Nat.choose_succ_succ (2 * l + 3) (2 * j + 1)
  have h2 := Nat.choose_succ_succ (2 * l + 2) (2 * j)
  have h3 := Nat.choose_succ_succ (2 * l + 2) (2 * j + 1)
  have h4 := Nat.choose_succ_succ (2 * l + 1) (2 * j)
  simp only [Nat.succ_eq_add_one] at h1 h2 h3 h4
  change (2 * l + 3 + 1).choose (2 * j + 1 + 1)
    = ((2 * l + 2).choose (2 * j + 1 + 1) + 2 * (2 * l + 1).choose (2 * j + 1))
      + ((2 * l + 2).choose (2 * j) + 2 * (2 * l + 1).choose (2 * j))
  rw [show 2 * l + 2 + 1 = 2 * l + 3 by ring] at h2 h3
  rw [show 2 * l + 1 + 1 = 2 * l + 2 by ring] at h4
  omega

theorem bin_join (l j : ℕ) : ((2 * (l + 1)).choose (2 * j) + 2 * bin l j)
    + ((2 * (l + 1)).choose (2 * j) + 2 * (2 * l + 1).choose (2 * j)) = 4 * (2 * (l + 1)).choose (2 * j) := by
  cases j with
  | zero => simp [bin]
  | succ j =>
    have h := Nat.choose_succ_succ (2 * l + 1) (2 * j + 1)
    simp only [Nat.succ_eq_add_one] at h
    change ((2 * l + 1 + 1).choose (2 * j + 1 + 1) + 2 * (2 * l + 1).choose (2 * j + 1))
      + ((2 * l + 1 + 1).choose (2 * j + 1 + 1) + 2 * (2 * l + 1).choose (2 * j + 1 + 1))
      = 4 * (2 * l + 1 + 1).choose (2 * j + 1 + 1)
    omega

theorem transport {M : ℕ → ℝ} (Mp : ∀ j, 0 ≤ M j) (h : ∀ j, M 1 * M j ≤ M (j + 1)) (l : ℕ) :
    4 * M 1 * Zm M (l + 1) ≤ Zm M (l + 2) := by
  let b : ℕ → ℝ := fun j => ((2 * (l + 1)).choose (2 * j) + 2 * bin l j : ℕ)
  let c : ℕ → ℝ := fun j => ((2 * (l + 1)).choose (2 * j) + 2 * (2 * l + 1).choose (2 * j) : ℕ)
  have b0 : ∀ j, 0 ≤ b j := fun j => Nat.cast_nonneg _
  have c0 : ∀ j, 0 ≤ c j := fun j => Nat.cast_nonneg _
  have e1 : Zm M (l + 2) = ∑ z ∈ antidiagonal (l + 2), b z.1 * (M z.1 * M z.2)
      + ∑ z ∈ antidiagonal (l + 1), c z.1 * (M (z.1 + 1) * M z.2) := by
    have k1 := Finset.Nat.sum_antidiagonal_succ (n := l + 1)
      (f := fun z => ((2 * (l + 2)).choose (2 * z.1) : ℝ) * (M z.1 * M z.2))
    have k2 := Finset.Nat.sum_antidiagonal_succ (n := l + 1) (f := fun z => b z.1 * (M z.1 * M z.2))
    have t : ∑ z ∈ antidiagonal (l + 1), ((2 * (l + 2)).choose (2 * (z.1 + 1)) : ℝ) * (M (z.1 + 1) * M z.2)
        = ∑ z ∈ antidiagonal (l + 1), b (z.1 + 1) * (M (z.1 + 1) * M z.2)
          + ∑ z ∈ antidiagonal (l + 1), c z.1 * (M (z.1 + 1) * M z.2) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun z _ => ?_
      have : ((2 * (l + 2)).choose (2 * (z.1 + 1)) : ℝ) = b (z.1 + 1) + c z.1 := by
        simp only [b, c]; exact_mod_cast bin_split l z.1
      rw [this]; ring
    have z : ((2 * (l + 2)).choose (2 * 0) : ℝ) = b 0 := by simp [b, bin]
    simp only at k1 k2
    unfold Zm
    rw [show l + 2 = l + 1 + 1 from rfl] at t z ⊢
    rw [k1, k2, t, z]; ring
  have e2 : ∑ z ∈ antidiagonal (l + 1), b z.1 * (M z.1 * M (z.2 + 1))
      ≤ ∑ z ∈ antidiagonal (l + 2), b z.1 * (M z.1 * M z.2) := by
    rw [Finset.Nat.sum_antidiagonal_succ' (n := l + 1)]
    have := mul_nonneg (b0 (l + 1 + 1)) (mul_nonneg (Mp (l + 1 + 1)) (Mp 0))
    linarith
  have e3 : ∑ z ∈ antidiagonal (l + 1), b z.1 * (M 1 * (M z.1 * M z.2))
      ≤ ∑ z ∈ antidiagonal (l + 1), b z.1 * (M z.1 * M (z.2 + 1)) :=
    sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (by have := mul_le_mul_of_nonneg_left (h z.2) (Mp z.1); linarith) (b0 _)
  have e4 : ∑ z ∈ antidiagonal (l + 1), c z.1 * (M 1 * (M z.1 * M z.2))
      ≤ ∑ z ∈ antidiagonal (l + 1), c z.1 * (M (z.1 + 1) * M z.2) :=
    sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (by have := mul_le_mul_of_nonneg_right (h z.1) (Mp z.2); linarith) (c0 _)
  have e5 : 4 * M 1 * Zm M (l + 1) = ∑ z ∈ antidiagonal (l + 1), b z.1 * (M 1 * (M z.1 * M z.2))
      + ∑ z ∈ antidiagonal (l + 1), c z.1 * (M 1 * (M z.1 * M z.2)) := by
    unfold Zm; rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    have t : b z.1 + c z.1 = 4 * ((2 * (l + 1)).choose (2 * z.1) : ℝ) := by
      simp only [b, c]; exact_mod_cast bin_join l z.1
    linear_combination (-(M 1 * (M z.1 * M z.2))) * t
  rw [e1, e5]; linarith

section
variable {κ σ : ℝ} (hκ : 0 < κ) (hσ : 1 ≤ σ) (hs : 2 * (κ * (σ + 1)) ≤ σ)
include hκ hσ hs

/-- One doubling multiplies the mean square of the spin by `4 κ`, except for a bounded loss. -/
theorem cold_step {f : ℕ → ℝ} (f0 : f 0 = 1) (fp : ∀ i, 0 ≤ f i) (gf : Gd (pw σ) f)
    (h : ∀ j, 2 * f 1 * (2 ^ j * j ! * f j) ≤ 2 ^ (j + 1) * (j + 1)! * f (j + 1)) :
    4 * κ * (2 * f 1) - 2 / 3 ≤ 2 * step κ f 1 := by
  let M : ℕ → ℝ := fun j => 2 ^ j * j ! * f j
  have Mp : ∀ j, 0 ≤ M j := fun j => by have := fp j; positivity
  have M0 : M 0 = 1 := by simp [M, f0]
  have M1 : M 1 = 2 * f 1 := by simp [M]
  have hM : ∀ j, M 1 * M j ≤ M (j + 1) := fun j => by rw [M1]; exact h j
  let c : ℕ → ℝ := fun q => ∑ z ∈ antidiagonal q, A z.1 z.2 * (f z.1 * f z.2)
  have cZ : ∀ q, c q = Zm M q / (2 ^ q * q !) := by
    intro q
    simp only [c, Zm]; rw [sum_div]
    refine sum_congr rfl fun z hz => ?_
    have hz : z.1 + z.2 = q := mem_antidiagonal.1 hz
    subst hz
    have n1 : (z.1 ! : ℝ) ≠ 0 := by positivity
    have n2 : (z.2 ! : ℝ) ≠ 0 := by positivity
    have n3 : ((z.1 + z.2)! : ℝ) ≠ 0 := by positivity
    simp only [A, M]; rw [pow_add]; field_simp
  have H0 : HasSum (fun q => κ ^ q * c q) (Q κ f f 0) := by
    convert Num.Q_hasSum hκ hσ hs gf gf 0 using 2 with q; simp [c]
  have H1 : HasSum (fun q : ℕ => (q : ℝ) * (κ ^ q * c q)) (Q κ f f 1) := by
    convert Num.Q_hasSum hκ hσ hs gf gf 1 using 2 with q; simp [c]
  have H2 : HasSum (fun q : ℕ => ((q + 1 : ℕ) : ℝ) * (κ ^ (q + 1) * c (q + 1))) (Q κ f f 1) := by
    have := (hasSum_nat_add_iff' 1).2 H1; simpa using this
  set w := 4 * κ * f 1 with hw
  have w0 : 0 ≤ w := by have := fp 1; positivity
  have c0 : c 0 = 1 := by rw [cZ]; simp [Zm, M0]
  have Z1 : Zm M 1 = 2 * M 1 := by
    unfold Zm; rw [Finset.Nat.sum_antidiagonal_succ]; simp [M0]; ring
  have c1 : κ * c 1 = w / 2 := by rw [cZ, Z1, M1, hw]; simp; ring
  have term : ∀ q : ℕ, w * (κ ^ q * c q) - (if q = 0 then w / 2 else 0)
      ≤ ((q + 1 : ℕ) : ℝ) * (κ ^ (q + 1) * c (q + 1)) := by
    intro q
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · rw [if_pos rfl, c0]; simp only [pow_zero, zero_add, pow_one, Nat.cast_one, one_mul, mul_one]
      rw [c1]; linarith
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hq
      rw [if_neg (by omega), sub_zero, cZ, cZ]
      have t := transport Mp hM l
      have q1 : ((l + 1)! : ℝ) ≠ 0 := by positivity
      have q2 : ((l + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have e : ((l + 1 + 1 : ℕ) : ℝ) * (κ ^ (l + 1 + 1) * (Zm M (l + 1 + 1) / (2 ^ (l + 1 + 1) * (l + 1 + 1)!)))
          = κ ^ (l + 1 + 1) / (2 ^ (l + 1 + 1) * (l + 1)!) * Zm M (l + 2) := by
        rw [Nat.factorial_succ (l + 1)]; push_cast; push_cast at q2; field_simp
      rw [e]
      calc w * (κ ^ (l + 1) * (Zm M (l + 1) / (2 ^ (l + 1) * (l + 1)!)))
          = κ ^ (l + 1 + 1) / (2 ^ (l + 1 + 1) * (l + 1)!) * (4 * M 1 * Zm M (l + 1)) := by
            rw [hw, M1, pow_succ κ (l + 1), pow_succ 2 (l + 1)]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left t (by positivity)
  have S1 : w * Q κ f f 0 - w / 2 ≤ Q κ f f 1 :=
    hasSum_le term ((H0.mul_left w).sub (hasSum_ite_eq 0 (w / 2))) H2
  have cp : ∀ q, 0 ≤ κ ^ q * c q := fun q => by
    have : 0 ≤ c q := sum_nonneg fun z _ => mul_nonneg (A_nonneg _ _) (mul_nonneg (fp _) (fp _))
    positivity
  have c2 : w ^ 2 / 4 ≤ κ ^ 2 * c 2 := by
    have t := transport Mp hM 0
    rw [show (0 : ℕ) + 1 = 1 from rfl, show (0 : ℕ) + 2 = 2 from rfl, Z1] at t
    rw [cZ, show ((2 : ℕ)! : ℝ) = 2 by norm_num [Nat.factorial]]
    have : κ ^ 2 * (4 * M 1 * (2 * M 1)) ≤ κ ^ 2 * Zm M 2 := mul_le_mul_of_nonneg_left t (by positivity)
    rw [M1] at this
    rw [hw]; nlinarith
  have S0 : 1 + w / 2 + w ^ 2 / 4 ≤ Q κ f f 0 := by
    have t := sum_le_hasSum (range 3) (fun q _ => cp q) H0
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one, one_mul, c0] at t
    linarith
  have Q0 : 0 < Q κ f f 0 := by have := sq_nonneg w; linarith
  change 4 * κ * (2 * f 1) - 2 / 3 ≤ 2 * (1 / Q κ f f 0 * Q κ f f 1)
  have key : 3 * w ≤ 2 * Q κ f f 0 := by nlinarith [sq_nonneg (1 - w / 2)]
  rw [show 2 * (1 / Q κ f f 0 * Q κ f f 1) = 2 * Q κ f f 1 / Q κ f f 0 by ring, le_div_iff₀ Q0]
  rw [show 4 * κ * (2 * f 1) = 2 * w by rw [hw]; ring]
  nlinarith
end

end Dyson

end

/-! ## 24. Warm magnets: small moments become smaller -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson

/-! ### The warm side: small moments become smaller -/

/-- the sequence `1, 0, 0, …` (a total spin that is zero) -/
def ez : ℕ → ℝ := fun l => if l = 0 then 1 else 0

theorem ez_zero : ez 0 = 1 := if_pos rfl
theorem ez_pos {l : ℕ} (h : l ≠ 0) : ez l = 0 := if_neg h

theorem ez_good (v : ℕ → ℝ) : Gd v ez :=
  (finite_size (v := v) (s := {0}) fun l hl => ez_pos (by simpa using hl)).1

section
variable {κ σ : ℝ} (hκ : 0 < κ) (hσ : 1 ≤ σ) (hs : 2 * (κ * (σ + 1)) ≤ σ)
include hκ hσ hs

theorem col_small (p : ℕ) : κ ^ p * ((σ + 1) ^ p - 1) ≤ κ * σ ^ p := by
  have h4 : 4 * κ ≤ σ := by nlinarith
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [hκ.le]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hp
  clear hp
  induction n with
  | zero => simp
  | succ n ih =>
    have p1 : 0 ≤ κ ^ (n + 1) * ((σ + 1) ^ (n + 1) - 1) :=
      mul_nonneg (by positivity) (by have := one_le_pow₀ (n := n + 1) (show (1 : ℝ) ≤ σ + 1 by linarith); linarith)
    have e : κ ^ (n + 1 + 1) * ((σ + 1) ^ (n + 1 + 1) - 1)
        = κ * (σ + 1) * (κ ^ (n + 1) * ((σ + 1) ^ (n + 1) - 1)) + κ * σ * κ ^ (n + 1) := by
      rw [pow_succ κ (n + 1), pow_succ (σ + 1) (n + 1)]; ring
    have k1 : κ ^ (n + 1) ≤ σ ^ (n + 1) / 2 := by
      have t1 : κ ^ n ≤ σ ^ n := pow_le_pow_left₀ hκ.le (by linarith) n
      have t2 : 0 ≤ σ ^ n := by positivity
      rw [pow_succ, pow_succ]
      have t3 := mul_le_mul t1 (show κ ≤ σ / 4 by linarith) hκ.le t2
      have t4 : 0 ≤ σ ^ n * σ := by positivity
      linarith
    have s1 : κ * (σ + 1) * (κ ^ (n + 1) * ((σ + 1) ^ (n + 1) - 1)) ≤ σ / 2 * (κ * σ ^ (n + 1)) :=
      mul_le_mul (by linarith) ih p1 (by linarith)
    have s2 : κ * σ * κ ^ (n + 1) ≤ κ * σ * (σ ^ (n + 1) / 2) := mul_le_mul_of_nonneg_left k1 (by positivity)
    rw [e, pow_succ σ (n + 1)]; linarith

/-- the doubling when one of the two magnets has the total spin zero -/
theorem Q_ez {g : ℕ → ℝ} (gg : Gd (pw σ) g) (m : ℕ) :
    HasSum (fun q : ℕ => (q.choose m : ℝ) * κ ^ q * g q) (Q κ ez g m) := by
  convert Num.Q_hasSum hκ hσ hs (ez_good _) gg m using 2 with q
  rw [mul_assoc]; congr 2
  cases q with
  | zero => simp [ez_zero, A_zero]
  | succ q =>
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [ez_zero, A_zero, one_mul]
    rw [sum_eq_zero fun z _ => by rw [ez_pos (Nat.succ_ne_zero _)]; ring, add_zero]

theorem Q_ez_small {g : ℕ → ℝ} (gg : Gd (pw σ) g) :
    Gd (pw σ) (Q κ ez g - Q κ ez g 0 • ez) ∧ nr (pw σ) (Q κ ez g - Q κ ez g 0 • ez) ≤ κ * nr (pw σ) g := by
  have h := op_bound (fun l => pw_pos hσ l) (G := fun m p : ℕ => if m = 0 then 0 else (p.choose m : ℝ) * κ ^ p * g p)
    (F := fun p => κ * (pw σ p * |g p|)) (gg.mul_left κ) fun p s => by
      have t0 : ∀ m, 0 ≤ if m = 0 then 0 else σ ^ m * (p.choose m : ℝ) := fun m => by split_ifs <;> positivity
      have e : ∑ m ∈ s, pw σ m * |if m = 0 then 0 else (p.choose m : ℝ) * κ ^ p * g p|
          = (∑ m ∈ s, if m = 0 then 0 else σ ^ m * (p.choose m : ℝ)) * (κ ^ p * |g p|) := by
        rw [sum_mul]; refine sum_congr rfl fun m _ => ?_
        split_ifs with hm
        · simp
        · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (p.choose m : ℝ) * κ ^ p)]; unfold pw; ring
      have b : ∑ m ∈ s, (if m = 0 then 0 else σ ^ m * (p.choose m : ℝ)) ≤ (σ + 1) ^ p - 1 := by
        calc _ ≤ ∑ m ∈ s ∪ range (p + 1), (if m = 0 then 0 else σ ^ m * (p.choose m : ℝ)) :=
              sum_le_sum_of_subset_of_nonneg subset_union_left fun m _ _ => t0 m
          _ = ∑ m ∈ range (p + 1), (if m = 0 then 0 else σ ^ m * (p.choose m : ℝ)) := by
              refine (sum_subset subset_union_right fun m _ hm => ?_).symm
              have : p < m := by simpa using hm
              rw [Nat.choose_eq_zero_of_lt this]; simp
          _ = (σ + 1) ^ p - 1 := by
              rw [add_pow, sum_range_succ', sum_range_succ' (fun m => σ ^ m * 1 ^ (p - m) * (p.choose m : ℝ))]
              simp
      rw [e]
      calc _ ≤ ((σ + 1) ^ p - 1) * (κ ^ p * |g p|) := mul_le_mul_of_nonneg_right b (by positivity)
        _ = κ ^ p * ((σ + 1) ^ p - 1) * |g p| := by ring
        _ ≤ κ * σ ^ p * |g p| := mul_le_mul_of_nonneg_right (col_small hκ hσ hs p) (abs_nonneg _)
        _ = _ := by unfold pw; ring
  have e : Q κ ez g - Q κ ez g 0 • ez = fun m => ∑' p : ℕ, if m = 0 then 0 else (p.choose m : ℝ) * κ ^ p * g p := by
    funext m
    change Q κ ez g m - Q κ ez g 0 * ez m = _
    by_cases hm : m = 0
    · subst hm; simp [ez_zero]
    · simp only [if_neg hm]; rw [(Q_ez hκ hσ hs gg m).tsum_eq, ez_pos hm]; ring
  rw [tsum_mul_left] at h
  rw [e]; exact ⟨h.2.1, h.2.2⟩

/-- how much larger than `1, 0, 0, …` a sequence is -/
noncomputable def _root_.Dyson.excess (σ : ℝ) (f : ℕ → ℝ) : ℝ := nr (pw σ) (f - ez)

/-- **One doubling of a warm magnet.** -/
theorem warm_step {f : ℕ → ℝ} (f0 : f 0 = 1) (fp : ∀ i, 0 ≤ f i) (gf : Gd (pw σ) f) :
    excess σ (step κ f) ≤ 2 * κ * excess σ f + excess σ f ^ 2 := by
  have pp := pw_pos hσ
  set g := f - ez with hg
  have gg : Gd (pw σ) g := gf.sub pp (ez_good _)
  have g0 : g 0 = 0 := by change f 0 - ez 0 = 0; rw [f0, ez_zero, sub_self]
  have gp : ∀ i, 0 ≤ g i := by
    intro i
    by_cases h : i = 0
    · rw [h, g0]
    · change 0 ≤ f i - ez i; rw [ez_pos h, sub_zero]; exact fp i
  have ef : f = ez + g := by rw [hg]; abel
  have e1 : Q κ ez ez = ez := by
    funext m
    refine (Q_ez hκ hσ hs (ez_good _) m).unique ?_
    have : (fun q : ℕ => (q.choose m : ℝ) * κ ^ q * ez q) = fun q => if q = 0 then ez m else 0 := by
      funext q
      by_cases h : q = 0
      · subst h; rw [if_pos rfl, ez_zero]
        by_cases hm : m = 0
        · subst hm; simp [ez_zero]
        · rw [ez_pos hm, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hm)]; simp
      · rw [if_neg h, ez_pos h, mul_zero]
    rw [this]; exact hasSum_ite_eq 0 (ez m)
  have e2 : Q κ f f = ez + (2 : ℝ) • Q κ ez g + Q κ g g := by
    have a1 := Q_add_left hκ hσ hs (ez_good (pw σ)) gg gf
    have a2 := Q_add_right hκ hσ hs (ez_good (pw σ)) (ez_good (pw σ)) gg
    have a3 := Q_add_right hκ hσ hs gg (ez_good (pw σ)) gg
    rw [← ef] at a1 a2 a3
    rw [a1, a2, a3, e1, Q_comm g ez, two_smul]; abel
  have q1 : 0 ≤ Q κ ez g 0 := (Q_ez hκ hσ hs gg 0).nonneg fun q => by have := gp q; positivity
  have q2 : 0 ≤ Q κ g g 0 := (Num.Q_hasSum hκ hσ hs gg gg 0).nonneg fun q =>
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity)
      (sum_nonneg fun z _ => mul_nonneg (A_nonneg _ _) (mul_nonneg (gp _) (gp _))))
  have e3 : Q κ f f 0 = 1 + 2 * Q κ ez g 0 + Q κ g g 0 := by
    have := congrFun e2 0
    simpa [ez_zero] using this
  have q0 : 1 ≤ Q κ f f 0 := by rw [e3]; linarith
  have s1 := Q_ez_small hκ hσ hs gg
  obtain ⟨-, m2, m3⟩ := Q_main hκ hσ hs gg gg
  have s2 : Gd (pw σ) (Q κ g g - Q κ g g 0 • ez) := m2.sub pp ((ez_good _).smul _)
  have s3 : nr (pw σ) (Q κ g g - Q κ g g 0 • ez) ≤ nr (pw σ) g ^ 2 := by
    refine le_trans (Summable.tsum_le_tsum (fun l => mul_le_mul_of_nonneg_left ?_ (pp l).le) s2 m2) (by rw [sq]; exact m3)
    change |Q κ g g l - Q κ g g 0 * ez l| ≤ |Q κ g g l|
    by_cases h : l = 0
    · subst h; rw [ez_zero, mul_one, sub_self, abs_zero]; exact abs_nonneg _
    · rw [ez_pos h, mul_zero, sub_zero]
  have e4 : step κ f - ez = (1 / Q κ f f 0) • ((2 : ℝ) • (Q κ ez g - Q κ ez g 0 • ez) + (Q κ g g - Q κ g g 0 • ez)) := by
    have q3 : Q κ f f 0 ≠ 0 := by linarith
    funext m
    have em := congrFun e2 m
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at em
    simp only [step, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [em]; field_simp; rw [e3]; ring
  unfold excess
  rw [e4, nr_smul, abs_of_pos (by positivity)]
  have t := nr_add_le pp (s1.1.smul 2) s2
  rw [nr_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t
  have N0 : 0 ≤ nr (pw σ) ((2 : ℝ) • (Q κ ez g - Q κ ez g 0 • ez) + (Q κ g g - Q κ g g 0 • ez)) := nr_nonneg pp
  have i1 : 1 / Q κ f f 0 ≤ 1 := by rw [div_le_one (by linarith)]; exact q0
  calc _ ≤ 1 * nr (pw σ) ((2 : ℝ) • (Q κ ez g - Q κ ez g 0 • ez) + (Q κ g g - Q κ g g 0 • ez)) :=
        mul_le_mul_of_nonneg_right i1 N0
    _ ≤ _ := by linarith [s1.2]

end

/-- numbers that shrink by the factor `k`, except for a square -/
theorem warm_iter {N : ℕ → ℝ} {k θ η : ℝ} (hk : 0 < k) (hN : ∀ n, 0 ≤ N n) (h : ∀ n, N (n + 1) ≤ k * N n + N n ^ 2)
    (h0 : N 0 ≤ θ) (hη : 0 < η) (hθ : k + θ ≤ 1 - η) (n : ℕ) : N n ≤ k ^ n * (θ * Real.exp (θ / (k * η))) := by
  have key : ∀ n, N n ≤ N 0 ∧ N n ≤ k ^ n * (N 0 * Real.exp ((N 0 - N n) / (k * η))) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨i1, i2⟩ := ih
      have p := hN n
      have d : η * N n ≤ N n - N (n + 1) := by nlinarith [h n]
      have d0 : 0 ≤ η * N n := by positivity
      refine ⟨by linarith, ?_⟩
      have e1 : N n / k ≤ (N n - N (n + 1)) / (k * η) := by
        rw [div_le_div_iff₀ hk (by positivity)]; nlinarith
      have e2 : N (n + 1) ≤ k * N n * Real.exp ((N n - N (n + 1)) / (k * η)) := by
        have t := Real.add_one_le_exp (N n / k)
        have t2 := Real.exp_le_exp.2 e1
        have t3 : k * N n * (N n / k + 1) = k * N n + N n ^ 2 := by field_simp; ring
        have t4 := mul_le_mul_of_nonneg_left (t.trans t2) (by positivity : 0 ≤ k * N n)
        linarith [h n]
      calc _ ≤ _ := e2
        _ ≤ k * (k ^ n * (N 0 * Real.exp ((N 0 - N n) / (k * η)))) * Real.exp ((N n - N (n + 1)) / (k * η)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left i2 hk.le) (Real.exp_pos _).le
        _ = k ^ (n + 1) * (N 0 * (Real.exp ((N 0 - N n) / (k * η)) * Real.exp ((N n - N (n + 1)) / (k * η)))) := by
            rw [pow_succ]; ring
        _ = _ := by rw [← Real.exp_add]; congr 4; ring
  refine (key n).2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have θ0 : 0 ≤ θ := (hN 0).trans h0
  refine mul_le_mul h0 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le θ0
  exact div_le_div_of_nonneg_right (by linarith [hN n]) (by positivity)

end Dyson

end

/-! ## 25. Exponential moments and an upper bound -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson

section
variable {ι : Type} [Fintype ι] [Nonempty ι] {κ : ℝ} (a : ι → ℝ) {β : ℝ}

/-! ### Exponential moments -/

theorem bond_nonneg {ι : Type} {κ : ℝ} (hκ : 0 ≤ κ) (a : ι → ℝ) : ∀ (n : ℕ) (x : Conf ι n), 0 ≤ bond κ a n x
  | 0, _ => le_rfl
  | n + 1, x => by
      have h1 := bond_nonneg hκ a n x.1; have h2 := bond_nonneg hκ a n x.2
      change 0 ≤ bond κ a n x.1 + bond κ a n x.2 + κ ^ (n + 1) / 2 * (spin a (n + 1) x) ^ 2
      positivity

/-- the mean value of `exp (t S ^ 2)` -/
noncomputable def Gf (κ : ℝ) (a : ι → ℝ) (β : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  mean κ a β n fun x => Real.exp (t * spin a n x ^ 2)

omit [Nonempty ι] in
theorem Gf_nonneg (n : ℕ) (t : ℝ) : 0 ≤ Gf κ a β n t := by unfold Gf mean; positivity

theorem Gf_mono (n : ℕ) {t t' : ℝ} (h : t ≤ t') : Gf κ a β n t ≤ Gf κ a β n t' := by
  have Z := weight_pos κ a β n
  unfold Gf mean
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) Z.le
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h (sq_nonneg _))

/-- one doubling -/
theorem Gf_succ (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Gf κ a β (n + 1) t ≤ Gf κ a β n (2 * t + β * κ ^ (n + 1)) ^ 2 := by
  let w : Conf ι n → ℝ := fun x => Real.exp (β * bond κ a n x)
  let s : Conf ι n → ℝ := spin a n
  let T := 2 * t + β * κ ^ (n + 1)
  have k0 : 0 ≤ β * κ ^ (n + 1) := by positivity
  have Z : 0 < ∑ x, w x := weight_pos κ a β n
  have num : ∑ x : Conf ι (n + 1), Real.exp (β * bond κ a (n + 1) x) * Real.exp (t * spin a (n + 1) x ^ 2)
      ≤ (∑ x, w x * Real.exp (T * s x ^ 2)) ^ 2 := by
    rw [sq, sum_mul_sum, ← Fintype.sum_prod_type (f := fun x : Conf ι n × Conf ι n =>
      w x.1 * Real.exp (T * s x.1 ^ 2) * (w x.2 * Real.exp (T * s x.2 ^ 2)))]
    change ∑ x : Conf ι n × Conf ι n, _ ≤ _
    refine sum_le_sum fun x _ => ?_
    change Real.exp (β * (bond κ a n x.1 + bond κ a n x.2 + κ ^ (n + 1) / 2 * (s x.1 + s x.2) ^ 2))
      * Real.exp (t * (s x.1 + s x.2) ^ 2) ≤ _
    simp only [w]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : (s x.1 + s x.2) ^ 2 ≤ 2 * (s x.1 ^ 2 + s x.2 ^ 2) := by nlinarith [sq_nonneg (s x.1 - s x.2)]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ β * κ ^ (n + 1) / 2 + t by positivity)
    simp only [T]; nlinarith
  have den : (∑ x, w x) ^ 2 ≤ ∑ x : Conf ι (n + 1), Real.exp (β * bond κ a (n + 1) x) := by
    rw [sq, sum_mul_sum, ← Fintype.sum_prod_type (f := fun x : Conf ι n × Conf ι n => w x.1 * w x.2)]
    change _ ≤ ∑ x : Conf ι n × Conf ι n, _
    refine sum_le_sum fun x _ => ?_
    change _ ≤ Real.exp (β * (bond κ a n x.1 + bond κ a n x.2 + κ ^ (n + 1) / 2 * (s x.1 + s x.2) ^ 2))
    simp only [w]; rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ β * (κ ^ (n + 1) / 2 * (s x.1 + s x.2) ^ 2) := by positivity
    linarith
  unfold Gf mean
  rw [div_pow]
  exact div_le_div₀ (sq_nonneg _) num (by positivity) den

/-- many doublings -/
theorem Gf_iter (hκ : 0 ≤ κ) (hκ2 : 2 * κ < 1) (hβ : 0 ≤ β) : ∀ (i n : ℕ) {t : ℝ}, 0 ≤ t →
    Gf κ a β (n + i) t ≤ Gf κ a β n (2 ^ i * t + β * κ ^ n * (κ / (1 - 2 * κ))) ^ 2 ^ i
  | 0, n, t, ht => by
      have k : 0 < 1 - 2 * κ := by linarith
      rw [pow_zero, one_mul, pow_zero, pow_one]
      exact Gf_mono a n (by have : 0 ≤ β * κ ^ n * (κ / (1 - 2 * κ)) := by positivity
                            linarith)
  | i + 1, n, t, ht => by
      have k : 0 < 1 - 2 * κ := by linarith
      have h1 := Gf_iter hκ hκ2 hβ i (n + 1) ht
      have h2 := Gf_succ a hκ hβ n (t := 2 ^ i * t + β * κ ^ (n + 1) * (κ / (1 - 2 * κ))) (by positivity)
      have e : 2 * (2 ^ i * t + β * κ ^ (n + 1) * (κ / (1 - 2 * κ))) + β * κ ^ (n + 1)
          = 2 ^ (i + 1) * t + β * κ ^ n * (κ / (1 - 2 * κ)) := by
        rw [pow_succ κ n, pow_succ 2 i]; field_simp; ring
      rw [e] at h2
      rw [show n + (i + 1) = n + 1 + i by ring]
      calc _ ≤ _ := h1
        _ ≤ (Gf κ a β n (2 ^ (i + 1) * t + β * κ ^ n * (κ / (1 - 2 * κ))) ^ 2) ^ 2 ^ i :=
            pow_le_pow_left₀ (Gf_nonneg a _ _) h2 _
        _ = _ := by rw [← pow_mul]; congr 1; ring

/-- Jensen's inequality -/
theorem jensen (n : ℕ) (t : ℝ) :
    Real.exp (t * mean κ a β n fun x => spin a n x ^ 2) ≤ Gf κ a β n t := by
  have Z := weight_pos κ a β n
  set m := t * mean κ a β n fun x => spin a n x ^ 2 with hm
  unfold Gf
  have h : ∀ x : Conf ι n, Real.exp (β * bond κ a n x) * (Real.exp m * (1 + (t * spin a n x ^ 2 - m)))
      ≤ Real.exp (β * bond κ a n x) * Real.exp (t * spin a n x ^ 2) := by
    intro x
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have := Real.add_one_le_exp (t * spin a n x ^ 2 - m)
    have e : Real.exp (t * spin a n x ^ 2) = Real.exp m * Real.exp (t * spin a n x ^ 2 - m) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have s := sum_le_sum fun (x : Conf ι n) (_ : x ∈ univ) => h x
  unfold mean
  rw [le_div_iff₀ Z]
  refine le_trans (le_of_eq ?_) s
  have e : ∀ x : Conf ι n, Real.exp (β * bond κ a n x) * (Real.exp m * (1 + (t * spin a n x ^ 2 - m)))
      = Real.exp m * (1 - m) * Real.exp (β * bond κ a n x)
        + Real.exp m * t * (Real.exp (β * bond κ a n x) * spin a n x ^ 2) := fun x => by ring
  simp only [e, sum_add_distrib, ← mul_sum]
  have : t * ∑ x : Conf ι n, Real.exp (β * bond κ a n x) * spin a n x ^ 2
      = m * ∑ x : Conf ι n, Real.exp (β * bond κ a n x) := by
    rw [hm]; unfold mean; field_simp
  linear_combination (-Real.exp m) * this

/-- **An upper bound for all larger magnets** from the exponential moment of one of them. -/
theorem upper (hκ : 0 < κ) (hκ2 : 2 * κ < 1) (hβ : 0 < β) {s₀ : ℝ} (hs : κ / (1 - 2 * κ) < s₀) (n i : ℕ) :
    (s₀ - κ / (1 - 2 * κ)) * (β * κ ^ n) * (mean κ a β (n + i) fun x => spin a (n + i) x ^ 2)
      ≤ 4 ^ i * Gf κ a β n (β * κ ^ n * s₀) := by
  set d := s₀ - κ / (1 - 2 * κ) with hd
  have d0 : 0 < d := by rw [hd]; linarith
  have p : 0 < β * κ ^ n := by positivity
  have h1 := jensen a (κ := κ) (β := β) (n + i) (β * κ ^ n * d / 2 ^ i)
  have h2 := Gf_iter a hκ.le hκ2 hβ.le i n (t := β * κ ^ n * d / 2 ^ i) (by positivity)
  have e : 2 ^ i * (β * κ ^ n * d / 2 ^ i) + β * κ ^ n * (κ / (1 - 2 * κ)) = β * κ ^ n * s₀ := by
    rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ i ≠ 0), hd]; ring
  rw [e] at h2
  set G := Gf κ a β n (β * κ ^ n * s₀) with hG
  have G0 : 0 ≤ G := Gf_nonneg a n _
  have h3 : G ^ 2 ^ i ≤ Real.exp (2 ^ i * G) := by
    have : G ≤ Real.exp G := by linarith [Real.add_one_le_exp G]
    calc G ^ 2 ^ i ≤ Real.exp G ^ 2 ^ i := pow_le_pow_left₀ G0 this _
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; rfl
  have h4 := Real.exp_le_exp.1 ((h1.trans h2).trans h3)
  have e2 : (4 : ℝ) ^ i = 2 ^ i * 2 ^ i := by rw [← mul_pow]; norm_num
  have p2 : (0 : ℝ) < 2 ^ i := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ p2] at h4
  rw [e2]; linarith

/-! ### The size of the sequence of moments -/

omit [Nonempty ι] in
/-- the first moment and the mean square of the spin -/
theorem hh_one (κ : ℝ) (a : ι → ℝ) (β : ℝ) (n : ℕ) :
    2 * hh κ a β n 1 = β * κ ^ n * mean κ a β n fun x => spin a n x ^ 2 := by
  have h := mean_eq κ a β n 1
  norm_num at h
  rw [← h]; unfold mean; rw [← mul_div_assoc, mul_sum]; congr 1
  refine sum_congr rfl fun x _ => ?_; ring

omit [Nonempty ι] in
theorem mom_zero (n : ℕ) : mom κ a β n 0 = ∑ x : Conf ι n, Real.exp (β * bond κ a n x) := by unfold mom; simp

/-- the size of the sequence of moments is an exponential moment -/
theorem size_eq (hκ : 0 < κ) (σ : ℝ) (hβ : 0 ≤ β) (n : ℕ) :
    nr (pw σ) (hh κ a β n) = Gf κ a β n (β * κ ^ n * (σ / 2)) := by
  have m0 := mom_zero_pos κ a β n
  have h := (hasSum_sum (s := (univ : Finset (Conf ι n))) fun x _ =>
    (hasSum_exp (σ * (β * κ ^ n * spin a n x ^ 2 / 2))).mul_left (Real.exp (β * bond κ a n x))).div_const
      (mom κ a β n 0)
  have e : (fun l => pw σ l * |hh κ a β n l|) = fun l => (∑ x : Conf ι n, Real.exp (β * bond κ a n x)
      * ((σ * (β * κ ^ n * spin a n x ^ 2 / 2)) ^ l / l !)) / mom κ a β n 0 := by
    funext l
    have p : 0 ≤ hh κ a β n l := by
      change 0 ≤ 1 / mom κ a β n 0 * mom κ a β n l
      have := mom_nonneg hκ.le a hβ n l; positivity
    rw [abs_of_nonneg p]
    change pw σ l * (1 / mom κ a β n 0 * mom κ a β n l) = _
    rw [show ∑ x : Conf ι n, Real.exp (β * bond κ a n x) * ((σ * (β * κ ^ n * spin a n x ^ 2 / 2)) ^ l / l !)
      = pw σ l * mom κ a β n l by
        unfold mom pw; rw [mul_sum]; refine sum_congr rfl fun x _ => ?_; rw [mul_pow]; ring]
    ring
  unfold nr; rw [e, h.tsum_eq, mom_zero]
  unfold Gf mean; congr 1
  refine sum_congr rfl fun x _ => ?_
  congr 2; ring

/-- At a fixed size the magnet changes smoothly with the temperature. -/
theorem smooth (hκ : 0 < κ) {σ : ℝ} (hσ : 0 ≤ σ) (n : ℕ) (B : ℝ) : ∃ C, 0 ≤ C ∧ ∀ lo hi, 0 ≤ lo → lo ≤ hi → hi ≤ B →
    nr (pw σ) (hh κ a hi n) - nr (pw σ) (hh κ a lo n) ≤ C * (hi - lo) := by
  let p : Conf ι n → ℝ := fun x => bond κ a n x + κ ^ n * (σ / 2) * spin a n x ^ 2
  have p0 : ∀ x, 0 ≤ p x := fun x => by have := bond_nonneg hκ.le a n x; positivity
  refine ⟨∑ x, p x * Real.exp (B * p x), sum_nonneg fun x _ => mul_nonneg (p0 x) (Real.exp_pos _).le,
    fun lo hi h0 h1 h2 => ?_⟩
  have G : ∀ β : ℝ, 0 ≤ β → nr (pw σ) (hh κ a β n)
      = (∑ x, Real.exp (β * p x)) / ∑ x : Conf ι n, Real.exp (β * bond κ a n x) := by
    intro β hβ
    rw [size_eq a hκ σ hβ n]; unfold Gf mean; congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [← Real.exp_add]; congr 1; simp only [p]; ring
  rw [G hi (h0.trans h1), G lo h0]
  have Zl := weight_pos κ a lo n
  have Z1 : 1 ≤ ∑ x : Conf ι n, Real.exp (lo * bond κ a n x) := by
    obtain ⟨x0⟩ := conf_nonempty (ι := ι) n
    have : Real.exp (lo * bond κ a n x0) ≤ ∑ x : Conf ι n, Real.exp (lo * bond κ a n x) :=
      single_le_sum (f := fun x => Real.exp (lo * bond κ a n x)) (fun x _ => (Real.exp_pos _).le) (mem_univ x0)
    exact (Real.one_le_exp (mul_nonneg h0 (bond_nonneg hκ.le a n x0))).trans this
  have Zm : ∑ x : Conf ι n, Real.exp (lo * bond κ a n x) ≤ ∑ x : Conf ι n, Real.exp (hi * bond κ a n x) :=
    sum_le_sum fun x _ => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h1 (bond_nonneg hκ.le a n x))
  have N0 : 0 ≤ ∑ x, Real.exp (hi * p x) := sum_nonneg fun x _ => (Real.exp_pos _).le
  have s1 : (∑ x, Real.exp (hi * p x)) / ∑ x : Conf ι n, Real.exp (hi * bond κ a n x)
      ≤ (∑ x, Real.exp (hi * p x)) / ∑ x : Conf ι n, Real.exp (lo * bond κ a n x) :=
    div_le_div_of_nonneg_left N0 Zl Zm
  have s2 : ∑ x, Real.exp (hi * p x) - ∑ x, Real.exp (lo * p x) ≤ (∑ x, p x * Real.exp (B * p x)) * (hi - lo) := by
    rw [← sum_sub_distrib, sum_mul]
    refine sum_le_sum fun x _ => ?_
    have px := p0 x
    have h3 := Real.add_one_le_exp (lo * p x - hi * p x)
    have h4 : Real.exp (lo * p x) = Real.exp (hi * p x) * Real.exp (lo * p x - hi * p x) := by
      rw [← Real.exp_add]; congr 1; ring
    have h5 : Real.exp (hi * p x) ≤ Real.exp (B * p x) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h2 px)
    have h6 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (hi * p x)).le
    have h7 : 0 ≤ (hi - lo) * p x := mul_nonneg (by linarith) px
    have h8 := mul_le_mul_of_nonneg_left h5 h7
    rw [h4]; nlinarith
  have s3 : 0 ≤ ∑ x, Real.exp (hi * p x) - ∑ x, Real.exp (lo * p x) := by
    rw [sub_nonneg]
    exact sum_le_sum fun x _ => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h1 (p0 x))
  calc _ ≤ (∑ x, Real.exp (hi * p x)) / (∑ x : Conf ι n, Real.exp (lo * bond κ a n x))
        - (∑ x, Real.exp (lo * p x)) / ∑ x : Conf ι n, Real.exp (lo * bond κ a n x) := by linarith
    _ = (∑ x, Real.exp (hi * p x) - ∑ x, Real.exp (lo * p x)) / ∑ x : Conf ι n, Real.exp (lo * bond κ a n x) := by
        rw [sub_div]
    _ ≤ ∑ x, Real.exp (hi * p x) - ∑ x, Real.exp (lo * p x) := div_le_self s3 Z1
    _ ≤ _ := s2

end
end Dyson

end

/-! ## 26. Susceptibility and magnetization -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson.Num

/-! ### Magnets of infinite size -/

section
variable {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) {k : ℕ} [Nonempty (Fin k)] (a : Fin k → ℝ) (τ : Fin k ≃ Fin k)
  (ht : ∀ i, a (τ i) = -a i) {β : ℝ} (hβ : 0 < β)

include h0 h in
theorem κ_ge : 3149802624 / 10000000000 ≤ κ := by
  by_contra! hc
  have := pow_lt_pow_left₀ hc h0.le (n := 3) (by norm_num)
  rw [h] at this; norm_num at this

/-- constant for the warm side -/
noncomputable def Kw (κ : ℝ) : ℝ := 2 * (0.36 * Real.exp (0.36 / (2 * κ * 0.01))) / σ

include h0 h ht hβ in
/-- **The susceptibility.** If the moments are small at the level `m`, the mean square of the spin per atom has a limit. -/
theorem warm_volume {m : ℕ} (hm : excess σ (hh κ a β m) ≤ 0.36) : ∃ χ : ℝ,
    Tendsto (fun n => mean κ a β n (fun x => spin a n x ^ 2) / 2 ^ n) atTop (𝓝 χ)
      ∧ χ ≤ Kw κ / β * (1 / (2 * κ)) ^ m ∧ ∀ n, mean κ a β n (fun x => spin a n x ^ 2) / 2 ^ n ≤ χ := by
  set u : ℕ → ℝ := fun n => mean κ a β n (fun x => spin a n x ^ 2) / 2 ^ n with hu
  have mono : Monotone u := monotone_nat_of_le_succ fun n => by
    have := mean_sq_double a h0.le hβ.le n (κ := κ) (β := β)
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
        rw [← hh_succ h0 hσ (hs h0 h) a τ ht hβ.le (m + i)] at this
        exact this) hm (by norm_num) (by norm_num; linarith) n
    have c := coord (pw_pos hσ) ((good (m + n)).sub (pw_pos hσ) (ez_good _)) 1
    have e1 : (hh κ a β (m + n) - ez) 1 = hh κ a β (m + n) 1 := by
      change _ - ez 1 = _; rw [ez_pos one_ne_zero, sub_zero]
    have p1 : pw σ 1 = σ := by unfold pw; rw [pow_one]
    rw [e1, p1, abs_of_nonneg (hh_nonneg h0 a hβ.le (m + n) 1)] at c
    have f := hh_one κ a β (m + n)
    set W := 0.36 * Real.exp (0.36 / (2 * κ * 0.01)) with hW
    have s0 : (0 : ℝ) < σ := by norm_num
    have t1 : σ * hh κ a β (m + n) 1 ≤ (2 * κ) ^ n * W := c.trans it
    have t2 : mean κ a β (m + n) (fun x => spin a (m + n) x ^ 2) = 2 * hh κ a β (m + n) 1 / (β * κ ^ (m + n)) := by
      rw [f]; field_simp
    simp only [hu]
    rw [t2, div_div, div_le_iff₀ (by positivity)]
    unfold Kw; rw [← hW]
    have e3 : 2 * W / σ / β * (1 / (2 * κ)) ^ m * (β * κ ^ (m + n) * 2 ^ (m + n)) = 2 * ((2 * κ) ^ n * W) / σ := by
      rw [one_div, inv_pow, mul_pow, mul_pow, pow_add, pow_add]; field_simp
    rw [e3, le_div_iff₀ s0]; linarith
  have bdd : BddAbove (Set.range u) := ⟨_, by rintro _ ⟨n, rfl⟩; exact bound n⟩
  exact ⟨⨆ n, u n, tendsto_atTop_ciSup mono bdd, ciSup_le bound, fun n => le_ciSup bdd n⟩

/-- constant for the cold side -/
noncomputable def Kc (κ : ℝ) (B : ℝ) : ℝ := B / (σ / 2 - κ / (1 - 2 * κ))

include h0 h ht hβ in
/-- **The magnetization.** The mean square of the spin per atom has a limit at every temperature. It is positive if the first
moment is large at some level `m`, and it is small if the moments are not large at a late level `m'`. -/
theorem cold_volume {m' : ℕ} {B : ℝ} (hB : nr (pw σ) (hh κ a β m') ≤ B) : ∃ M2 : ℝ,
    0 ≤ M2 ∧ Tendsto (fun n => mean κ a β n (fun x => (spin a n x / 2 ^ n) ^ 2)) atTop (𝓝 M2)
      ∧ (∀ m, (2 * hh κ a β m 1 - 2.57) / β * (1 / (4 * κ)) ^ m ≤ M2) ∧ M2 ≤ Kc κ B / β * (1 / (4 * κ)) ^ m' := by
  have κu := κ_le h0 h
  have κl := κ_ge h0 h
  have k1 : 1 < 4 * κ := by linarith
  have k0 : 0 < 4 * κ := by linarith
  have k2 : 0 < 4 * κ - 1 := by linarith
  set A := 2 / 3 / (4 * κ - 1) with hA
  have A1 : A ≤ 2.57 := by rw [hA, div_le_iff₀ k2]; norm_num; linarith
  let v : ℕ → ℝ := fun n => 2 * hh κ a β n 1
  let w : ℕ → ℝ := fun n => mean κ a β n (fun x => (spin a n x / 2 ^ n) ^ 2)
  have wS : ∀ n, w n = mean κ a β n (fun x => spin a n x ^ 2) / 4 ^ n := by
    intro n; simp only [w]; unfold mean
    have e : ∑ x : Conf (Fin k) n, Real.exp (β * bond κ a n x) * (spin a n x / 2 ^ n) ^ 2
        = (∑ x : Conf (Fin k) n, Real.exp (β * bond κ a n x) * spin a n x ^ 2) / 4 ^ n := by
      rw [sum_div]; refine sum_congr rfl fun x _ => ?_
      rw [div_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num; ring
    rw [e]; ring
  have wv : ∀ n, w n = v n / (β * (4 * κ) ^ n) := by
    intro n; rw [wS]; simp only [v]; rw [hh_one, mul_pow]; field_simp
  -- the growth of the first moment
  have grow : ∀ n, 4 * κ * v n - 2 / 3 ≤ v (n + 1) := by
    intro n
    have := cold_step h0 hσ (hs h0 h) (hh_zero a β n) (hh_nonneg h0 a hβ.le n) (hh_good h0 a hβ.le n) fun j => by
      have t := mean_pow a (κ := κ) (β := β) n j (c := β * κ ^ n) (by positivity)
      rw [mean_eq, mean_eq, mean_eq] at t
      simpa using t
    rw [← hh_succ h0 hσ (hs h0 h) a τ ht hβ.le n] at this; exact this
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
    have t := upper a h0 (by linarith) hβ s2 m' i
    rw [← size_eq a h0 σ hβ.le m'] at t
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
  · simp only [w]; unfold mean; positivity
  · have t := le_ciSup bdd m
    rw [le_div_iff₀ hβ]
    refine le_trans ?_ t
    simp only [s, v]
    rw [one_div, inv_pow, mul_right_comm, div_mul_cancel₀ _ hβ.ne', ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · rw [div_le_iff₀ hβ, mul_comm]; exact ciSup_le bs

end
end Dyson.Num

end

/-! ## 27. The number of doublings near the critical point -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson
open Num

/-! ### Magnets close to the critical temperature -/

/-- What the next proofs use about the region: the common limit lies inside, the growing coordinate sees the first
moment, and the first moment is not small. -/
structure Setting {κ : ℝ} (F : Frame κ) (g : ℕ → ℝ) where
  (η c : ℝ)
  ig : F.In g
  hg : step κ g = g
  hη : 0 < η
  hrx : 0 < F.rx
  hc : 0 < c
  near : ∀ f, Gd (pw F.σ) f → f 0 = 1 → nr (pw F.σ) (f - g) ≤ η → F.In f ∧ |F.L (f - F.bb)| ≤ F.rx / 4
  low : ∀ f : ℕ → ℝ, (∀ m, 0 ≤ f m) → c * f 1 ≤ F.L f
  first : ∀ f, F.In f → c ≤ f 1

theorem nr_sub_of_le {v f g : ℕ → ℝ} (gf : Gd v f) (gg : Gd v g) (f0 : ∀ l, 0 ≤ f l) (h : ∀ l, f l ≤ g l) :
    nr v (g - f) = nr v g - nr v f := by
  unfold nr; rw [← Summable.tsum_sub gg gf]; congr 1; funext l
  change v l * |g l - f l| = v l * |g l| - v l * |f l|
  rw [abs_of_nonneg (by linarith [h l]), abs_of_nonneg (f0 l), abs_of_nonneg ((f0 l).trans (h l))]; ring

section
variable {κ : ℝ} {F : Frame κ} (R : Rates F) {g : ℕ → ℝ} (S : Setting F g)
  {k : ℕ} [Nonempty (Fin k)] (a : Fin k → ℝ) (τ : Fin k ≃ Fin k) (ht : ∀ i, a (τ i) = -a i)

omit [Nonempty (Fin k)] in
theorem hh_good' {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) : Gd (pw F.σ) (hh κ a β n) := (mom_good F.hκ F.hσ a hβ n).smul _

include ht in
theorem hh_step (F : Frame κ) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) : hh κ a β (n + 1) = step κ (hh κ a β n) :=
  hh_succ F.hκ F.hσ F.hs a τ ht hβ n

include ht in
/-- The first moment grows at least in proportion to the inverse temperature. -/
theorem hh_ratio (hκ : 0 < κ) {lo hi : ℝ} (h1 : 0 < lo) (h2 : lo ≤ hi) (n : ℕ) : hi * hh κ a lo n 1 ≤ lo * hh κ a hi n 1 := by
  have m := mean_mono hκ.le a τ ht h1.le h2 n 1
  simp only [pow_one] at m
  have e1 := hh_one κ a lo n; have e2 := hh_one κ a hi n
  have p : 0 ≤ lo * hi * κ ^ n := by have := h1.trans_le h2; positivity
  have := mul_le_mul_of_nonneg_left m p
  nlinarith

include S ht in
/-- lower bound for the difference of two magnets -/
theorem diff_low {lo hi : ℝ} (h1 : 0 < lo) (h2 : lo ≤ hi) (n : ℕ) (hi' : F.In (hh κ a lo n)) :
    S.c * S.c / lo * (hi - lo) ≤ F.L (hh κ a hi n - hh κ a lo n) := by
  have m := hh_mono F.hκ a τ ht h1.le h2 n
  refine le_trans ?_ (S.low _ fun l => by change 0 ≤ hh κ a hi n l - hh κ a lo n l; linarith [m l])
  change _ ≤ S.c * (hh κ a hi n 1 - hh κ a lo n 1)
  have r := hh_ratio a τ ht F.hκ h1 h2 n
  have f := S.first _ hi'
  have c0 := S.hc
  have e : S.c * S.c / lo * (hi - lo) = S.c * (S.c * (hi - lo) / lo) := by ring
  rw [e]; refine mul_le_mul_of_nonneg_left ?_ c0.le
  rw [div_le_iff₀ h1]
  have := mul_le_mul_of_nonneg_right f (show 0 ≤ hi - lo by linarith)
  nlinarith

include ht in
/-- at a fixed size the difference is at most proportional to the difference of the temperatures -/
theorem diff_up (n : ℕ) (B : ℝ) : ∃ C, 0 ≤ C ∧ ∀ lo hi, 0 ≤ lo → lo ≤ hi → hi ≤ B →
    nr (pw F.σ) (hh κ a hi n - hh κ a lo n) ≤ C * (hi - lo) := by
  obtain ⟨C, C0, hC⟩ := smooth a F.hκ (σ := F.σ) (by linarith [F.hσ]) n B
  refine ⟨C, C0, fun lo hi h1 h2 h3 => ?_⟩
  rw [nr_sub_of_le (hh_good' (F := F) a h1 n) (hh_good' (F := F) a (h1.trans h2) n) (hh_nonneg F.hκ a h1 n)
    (hh_mono F.hκ a τ ht h1 h2 n)]
  exact hC lo hi h1 h2 h3

include ht in
theorem diff_up_all (B : ℝ) (n₁ : ℕ) : ∀ M : ℕ, ∃ C, 0 ≤ C ∧ ∀ n ≤ M, ∀ lo hi, 0 ≤ lo → lo ≤ hi → hi ≤ B →
    nr (pw F.σ) (hh κ a hi (n₁ + n) - hh κ a lo (n₁ + n)) ≤ C * (hi - lo)
  | 0 => by
      obtain ⟨C, C0, hC⟩ := diff_up (F := F) a τ ht n₁ B
      exact ⟨C, C0, fun n hn => by rw [Nat.le_zero.1 hn]; exact hC⟩
  | M + 1 => by
      obtain ⟨C, C0, hC⟩ := diff_up_all B n₁ M
      obtain ⟨C', C0', hC'⟩ := diff_up (F := F) a τ ht (n₁ + (M + 1)) B
      refine ⟨C + C', add_nonneg C0 C0', fun n hn lo hi h1 h2 h3 => ?_⟩
      have d : 0 ≤ hi - lo := by linarith
      rcases Nat.lt_or_ge n (M + 1) with hl | hl
      · have := hC n (by omega) lo hi h1 h2 h3; nlinarith [mul_nonneg C0' d]
      · rw [show n = M + 1 by omega]; have := hC' lo hi h1 h2 h3; nlinarith [mul_nonneg C0 d]

variable {βc : ℝ} (hβ : 0 < βc) {n₁ : ℕ} (hin : ∀ n, F.In (hh κ a βc (n₁ + n)))
  (hcl : ∀ n, nr (pw F.σ) (hh κ a βc (n₁ + n) - g) ≤ S.η / 2)

/-- `lo` or `hi` is the critical temperature, the other one is not far -/
def Pair (βc lo hi t : ℝ) : Prop := lo < hi ∧ (lo = βc ∨ hi = βc) ∧ hi - lo < t ∧ t ≤ βc / 2

theorem Pair.bounds {βc lo hi t : ℝ} (p : Pair βc lo hi t) (hβ : 0 < βc) : βc / 2 ≤ lo ∧ 0 < lo ∧ hi ≤ 2 * βc := by
  obtain ⟨p1, p2, p3, p4⟩ := p
  rcases p2 with rfl | rfl
  · exact ⟨by linarith, hβ, by linarith⟩
  · exact ⟨by linarith, by linarith, by linarith⟩

theorem Pair.mono {βc lo hi t t' : ℝ} (p : Pair βc lo hi t) (h : t ≤ t') (h' : t' ≤ βc / 2) : Pair βc lo hi t' :=
  ⟨p.1, p.2.1, p.2.2.1.trans_le h, h'⟩

include ht hβ hcl in
/-- Both magnets stay in the region for `M` doublings if the temperatures are close enough. -/
theorem stay_in (M : ℕ) : ∃ t, 0 < t ∧ t ≤ βc / 2 ∧ ∀ lo hi, Pair βc lo hi t → ∀ n ≤ M,
    F.In (hh κ a lo (n₁ + n)) ∧ F.In (hh κ a hi (n₁ + n)) := by
  obtain ⟨C, C0, hC⟩ := diff_up_all (F := F) a τ ht (2 * βc) n₁ M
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

include R S ht hβ hcl in
/-- After a fixed number of doublings the difference points into the growing direction. -/
theorem entry : ∃ (n₀ : ℕ) (t c₁ c₂ : ℝ), 0 < t ∧ t ≤ βc / 2 ∧ 0 < c₁ ∧ 0 < c₂ ∧ ∀ lo hi, Pair βc lo hi t →
    R.a * nr F.u (F.P (hh κ a hi (n₁ + n₀) - hh κ a lo (n₁ + n₀))) < F.L (hh κ a hi (n₁ + n₀) - hh κ a lo (n₁ + n₀))
      ∧ c₁ * (hi - lo) ≤ F.L (hh κ a hi (n₁ + n₀) - hh κ a lo (n₁ + n₀))
      ∧ F.L (hh κ a hi (n₁ + n₀) - hh κ a lo (n₁ + n₀)) ≤ c₂ * (hi - lo) := by
  have c0 := S.hc
  have a0 := R.ha
  set c₁ := S.c * S.c / (2 * βc) with hc₁
  have c10 : 0 < c₁ := by positivity
  obtain ⟨C₀, C00, hC₀⟩ := diff_up (F := F) a τ ht n₁ (2 * βc)
  obtain ⟨n₀, hn₀⟩ := ((geom_zero R.q0 R.hq1 (R.a * (F.KP * C₀))).eventually_lt_const c10).exists
  obtain ⟨C, C0, hC⟩ := diff_up_all (F := F) a τ ht (2 * βc) n₁ n₀
  obtain ⟨t, t0, t1, hin'⟩ := stay_in S a τ ht hβ hcl n₀
  refine ⟨n₀, t, c₁, F.Ls * C + 1, t0, t1, c10, by have := F.hLs0; positivity, fun lo hi p => ?_⟩
  obtain ⟨b1, b2, b3⟩ := p.bounds hβ
  have d0 : 0 < hi - lo := by linarith [p.1]
  have hi0 : 0 < hi := b2.trans p.1
  have inn := hin' lo hi p
  let D : ℕ → ℕ → ℝ := fun n => hh κ a hi (n₁ + n) - hh κ a lo (n₁ + n)
  have low : ∀ n ≤ n₀, c₁ * (hi - lo) ≤ F.L (D n) := by
    intro n hn
    refine le_trans ?_ (diff_low S a τ ht b2 p.1.le (n₁ + n) (inn n hn).1)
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
          rw [← hh_step a τ ht F hi0.le, ← hh_step a τ ht F b2.le] at c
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
      (fun j _ => hh_step a τ ht F hi0.le _) (fun j _ => hh_step a τ ht F b2.le _) hc m le_rfl).1
    rw [← add_assoc]; exact s
  · have h1 : |F.L (D n₀)| ≤ F.Ls * nr (pw F.σ) (D n₀) := F.hLs _ (gD n₀)
    have h2 := mul_le_mul_of_nonneg_left (hC n₀ le_rfl lo hi b2.le p.1.le b3) F.hLs0
    have h3 := le_abs_self (F.L (D n₀))
    change F.L (D n₀) ≤ _
    nlinarith

include R S ht hβ hcl in
/-- Every magnet that is not critical leaves the region, and late if it is close to critical. -/
theorem last (M : ℕ) : ∃ t, 0 < t ∧ t ≤ βc / 2 ∧ ∀ lo hi, Pair βc lo hi t → ∃ N, M ≤ N
    ∧ (∀ n ≤ N, F.In (hh κ a lo (n₁ + n)) ∧ F.In (hh κ a hi (n₁ + n)))
    ∧ ¬(F.In (hh κ a lo (n₁ + (N + 1))) ∧ F.In (hh κ a hi (n₁ + (N + 1)))) := by
  obtain ⟨t, t0, t1, hin'⟩ := stay_in S a τ ht hβ hcl M
  refine ⟨t, t0, t1, fun lo hi p => ?_⟩
  obtain ⟨b1, b2, b3⟩ := p.bounds hβ
  have d0 : 0 < hi - lo := by linarith [p.1]
  have hi0 : 0 < hi := b2.trans p.1
  have ex : ∃ n, ¬(F.In (hh κ a lo (n₁ + n)) ∧ F.In (hh κ a hi (n₁ + n))) := by
    by_contra! hall
    have low := fun n => diff_low S a τ ht b2 p.1.le (n₁ + n) (hall n).1
    have f1 := Frame.to_fixed R S.ig S.hg (b := fun n => hh κ a lo (n₁ + n)) (fun n => (hall n).1)
      (fun n => hh_step a τ ht F b2.le _)
    have f2 := Frame.to_fixed R S.ig S.hg (b := fun n => hh κ a hi (n₁ + n)) (fun n => (hall n).2)
      (fun n => hh_step a τ ht F hi0.le _)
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

/-- a sum that telescopes -/
theorem sum_growing {X : ℕ → ℝ} {μ : ℝ} (hμ : 1 < μ) (X0 : 0 ≤ X 0) : ∀ m : ℕ, (∀ n < m, μ * X n ≤ X (n + 1)) →
    ∑ n ∈ range m, X n ≤ X m / (μ - 1)
  | 0, _ => by have : 0 < μ - 1 := by linarith
               simp only [range_zero, sum_empty]; positivity
  | m + 1, h => by
      have i := sum_growing hμ X0 m fun n hn => h n (by omega)
      have s := h m (by omega)
      have p : 0 < μ - 1 := by linarith
      rw [sum_range_succ, le_div_iff₀ p]; rw [le_div_iff₀ p] at i
      nlinarith

theorem sum_shrinking {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) (m : ℕ) : ∑ n ∈ range m, q ^ n ≤ 1 / (1 - q) := by
  have p : 0 < 1 - q := by linarith
  have h : ∑ n ∈ range m, q ^ n = (1 - q ^ m) / (1 - q) := by
    rw [eq_div_iff p.ne']
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, add_mul, ih, pow_succ]; ring
  rw [h]; exact div_le_div_of_nonneg_right (by have := pow_nonneg hq0 m; linarith) p.le

include R S ht hβ hin hcl in
/-- **The number of doublings near the critical point.** If two magnets, one of them critical, stay in the region for exactly
`N` doublings, then `(1 / l) ^ N` is proportional to the difference of their temperatures. -/
theorem scaling {vs : ℕ → ℝ} {l : ℝ} (dvs : F.Dir R.ρ vs) (ev : Frame.D κ g g vs = l • vs) (hl : R.μ ≤ l) (M : ℕ) :
    ∃ t C₁ C₂ : ℝ, 0 < t ∧ t ≤ βc / 2 ∧ 0 < C₁ ∧ 0 < C₂ ∧ ∀ lo hi, Pair βc lo hi t → ∃ N, M ≤ N
      ∧ (∀ n ≤ N, F.In (hh κ a lo (n₁ + n)) ∧ F.In (hh κ a hi (n₁ + n)))
      ∧ ¬(F.In (hh κ a lo (n₁ + (N + 1))) ∧ F.In (hh κ a hi (n₁ + (N + 1))))
      ∧ C₁ * (hi - lo) ≤ (1 / l) ^ N ∧ (1 / l) ^ N ≤ C₂ * (hi - lo) := by
  obtain ⟨n₀, t₁, c₁, c₂, t₁0, t₁1, c₁0, c₂0, hen⟩ := entry R S a τ ht hβ hcl
  obtain ⟨t₂, t₂0, t₂1, hla⟩ := last R S a τ ht hβ hcl (M + n₀)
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
  have sb : ∀ j < m, b (j + 1) = step κ (b j) := fun j _ => hh_step a τ ht F hi0.le _
  have sb' : ∀ j < m, b' (j + 1) = step κ (b' j) := fun j _ => hh_step a τ ht F b2.le _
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
    have := Frame.to_fixed R S.ig S.hg (b := fun n => hh κ a βc (n₁ + n)) hin (fun n => hh_step a τ ht F hβ.le _) (n₀ + j)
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
    have e4 : step κ (b m) = hh κ a hi (n₁ + (n₀ + m + 1)) := (hh_step a τ ht F hi0.le _).symm.trans (by congr 1; ring)
    have e5 : step κ (b' m) = hh κ a lo (n₁ + (n₀ + m + 1)) := (hh_step a τ ht F b2.le _).symm.trans (by congr 1; ring)
    have crit : |F.L (hh κ a βc (n₁ + (n₀ + m + 1)) - F.bb)| ≤ F.rx / 4 :=
      (S.near _ (hh_good' a hβ.le _) (hh_zero a βc _) ((hcl _).trans (by linarith [S.hη]))).2
    have mono := hh_mono F.hκ a τ ht b2.le p.1.le (n₁ + (n₀ + m + 1))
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
end Dyson

end

/-! ## 28. The explicit way out of the region -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson.Num

/-! ### The explicit way out of the region -/

/-- the common limit, more precisely than `bbN` (multiplied by `2 ^ 192`) -/
def limN : List ℕ := [6277101735386680763835789423207666416102355444464034512896, 2251667636848413791968861282706156652642439994188122933078, 1008177014517003512892337946581448516393934221064052550962, 434058138669895008514564465567945905821300211498399309924, 174283463683266460584574886785436216082087790403793846525, 65108254296397187957681292418492404507681757511343680765, 22712588397754410754596858883437301112028695381098709597, 7434601120275691781766248180951642333141687154667590295, 2294521952483069416180557610907613484259386809954550788, 670616608824815033821227409192277450211667508539823793, 186337724123133055533607374598551383411609039397352557, 49393797530554649631162274592146898389498644573850471, 12528987414673082113359719474450138357216731628941119, 3049352283064731731834269658189513489563641597864686, 713828929340437122071521942280182286647156724411996, 161068874558100255265412724887338170496942100504540, 35099495106667551360655403259921173066457178483383, 7399811482871425699325499434826713733288384159475, 1511675956033569583569318703351021459076329767249, 299668377475085797884307507610172121448836153195, 57721702406653947639068907760999005743007415804, 10816274576139996536476302279498637853712309787, 1973963286464476603003098367565095168165184537, 351211327153551443838990165446131798616618554, 60978710091449265253463887094655163799883940, 10340721977100666099280741702677069880270344, 1714125067760006518623920060553814883141881, 277961975425957385415425896817772982118068, 44125552655451916136353993654292769201028, 6861955590816207213482374755683301433529, 1046000621215838347165483609886355319266, 156386546887604271123742775975615137307, 22945237163688286315468367081355204598, 3305522808084535780053709453067710460, 467798128268581611791712072843375522, 65065730106413901714075426538573162, 8898480303117274884920777028362828]

/-- a point near the limit on the warm side -/
def warmN : List ℕ := [6277101735386680763835789423207666416102355444464034512896, 2251667636848399817605315777047313077961222134952974356110, 1008177014516992234475051370904515756940600152303258605110, 434058138669888326703151541019047572951906050368460535709, 174283463683263136917521828953343511747647884968904045333, 65108254296395732098289859455695545877630748530043756651, 22712588397753834864058632586984715488090688080973137456, 7434601120275482743122306041655905233243861147567224692, 2294521952482999000906179132766223123621062140972749329, 670616608824792835192147289797420436568686010870167724, 186337724123126462656378507685427155566521319261134622, 49393797530552795104816882428844366957121704604034301, 12528987414672585841593842933676343402229542038414796, 3049352283064604922088098490358963468922854121858605, 713828929340406082426259530693658030968051674454366, 161068874558092957136482340174674230519772788520364, 35099495106665899066740629290621425697446583951965, 7399811482871064728627458494952992151487928643927, 1511675956033493342044480275753523773654039056953, 299668377475070202837472749966326762805493649851, 57721702406650853605229727509221135314209084473, 10816274576139400308797172296130322955364623456, 1973963286464364865372408531370864678395710649, 351211327153531055038095094653770857060086976, 60978710091445639048246141460187869558162122, 10340721977100036870039421275285848073928913, 1714125067759899894243869798438858706089592, 277961975425939726583847946493332849739086, 44125552655449055475256835332087390074423, 6861955590815753597765640797596446471354, 1046000621215767890096473300412170377933, 156386546887593544706297971766407613744, 22945237163686684766137820268908850654, 3305522808084301126117684328955646975, 467798128268547855904168637733995130, 65065730106409131644482808731866856, 8898480303116612423108928460392536]

/-- a point near the limit on the cold side -/
def coldN : List ℕ := [6277101735386680763835789423207666416102355444464034512896, 2251667636848427766332406788365000227323657853423271510046, 1008177014517014791309624522258381275847268289824846496814, 434058138669901690325977390116844238690694372628338084139, 174283463683269784251627944617528920416527695838683647717, 65108254296398643817072725381289263137732766492643604879, 22712588397754986645135085179889886735966702681224281738, 7434601120275900820410190320247379433039513161767955898, 2294521952483139831454936089049003844897711478936352247, 670616608824837232450307528587134463854649006209479862, 186337724123139648410836241511675611256696759533570492, 49393797530556504157507666755449429821875584543666641, 12528987414673578385125596015223933312203921219467442, 3049352283064858541580440826020063510204429073870767, 713828929340468161716784353866706542326261774369626, 161068874558107553394343109600002110474111412488716, 35099495106669203654570177229220920435467773014801, 7399811482871786670023540374700435315088839675023, 1511675956033645825094157130948519144498620477545, 299668377475101392931142265254017480092178656539, 57721702406657041672908088012776876171805747135, 10816274576140592764155432262866952752059996118, 1973963286464588340633788203759325657934658425, 351211327153571832639885236238492740173150132, 60978710091452891458681632729122458041605758, 10340721977101295328522062130068291686611775, 1714125067760113143003970322668771060194170, 277961975425975044247003847142213114497050, 44125552655454776797451151976498148327633, 6861955590816660829199108713770156395704, 1046000621215908804234493919360540260599, 156386546887614997541187580184822660870, 22945237163689887864798913893801558542, 3305522808084770433989734577179773945, 467798128268615367679255507952755914, 65065730106418671783668044345279468, 8898480303117937346732625596333120]

/-- the distance of two whole numbers -/
def gap (a b : ℕ) : ℕ := (a - b) + (b - a)

theorem gap_eq (a b : ℕ) : ((gap a b : ℕ) : ℝ) = |(a : ℝ) - b| := by
  unfold gap
  rcases le_total a b with h | h
  · have h' : (a : ℝ) ≤ b := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (by linarith)]; ring
  · have h' : (b : ℝ) ≤ a := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by linarith)]

/-- bound for the distance between a sequence enclosed by `d` and the finite sequence `G`, for the weights `uu` -/
def far (d : St) (G : List ℕ) : ℕ :=
  sumN 37 (fun m => wtN m * cf tW m * ((cf d.hi m - cf G m) + (cf G m - cf d.lo m))) + 396 * d.T * ONE

theorem far_ok {f : ℕ → ℝ} {d : St} {G : List ℕ} (hd' : Ok σ 37 f d) (gf : Gd (pw σ) f)
    (hG : ∀ i, 37 ≤ i → cf G i = 0) : nr uu (f - sq G) * (100 * ONE * ONE) ≤ far d G := by
  have O := O
  obtain ⟨-, lo, hi, T⟩ := hd'
  have gd : Gd (pw σ) (f - sq G) := gf.sub (pw_pos hσ) (sq_good G)
  have gt := Gd_mono (pw_pos hσ) (tl_abs 37 f) gf
  have gh := Gd_mono (pw_pos hσ) (hd_abs 37 (f - sq G)) gd
  have good : ∀ {f : ℕ → ℝ}, Gd (pw σ) f → Gd uu f ∧ nr uu f ≤ 396 / 100 * nr (pw σ) f := by
    intro f hf
    have h1 : ∀ l, uu l * |f l| ≤ 396 / 100 * (pw σ l * |f l|) := fun l => by
      have := mul_le_mul_of_nonneg_right (uu_high l) (abs_nonneg (f l))
      unfold pw; linarith
    have h2 : Gd uu f := Summable.of_nonneg_of_le (fun l => mul_nonneg (uu_pos l).le (abs_nonneg _)) h1
      (hf.mul_left (396 / 100))
    refine ⟨h2, ?_⟩
    unfold nr; rw [← tsum_mul_left]; exact Summable.tsum_le_tsum h1 h2 (hf.mul_left (396 / 100))
  have split : f - sq G = hd 37 (f - sq G) + tl 37 f := by
    funext l; change f l - sq G l = hd 37 (f - sq G) l + tl 37 f l
    unfold hd tl; split_ifs with hl
    · rw [add_zero]; rfl
    · have : sq G l = 0 := by unfold sq; rw [hG l (by omega)]; simp
      rw [this]; ring
  have a1 := nr_add_le uu_pos (good gh).1 (good gt).1
  rw [← split] at a1
  have sub : ∀ a b : ℕ, (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := fun a b => by
    have : a ≤ (a - b) + b := by omega
    have : (a : ℝ) ≤ ((a - b : ℕ) : ℝ) + b := by exact_mod_cast this
    linarith
  set r : ℕ → ℕ := fun m => wtN m * cf tW m * ((cf d.hi m - cf G m) + (cf G m - cf d.lo m)) with hr
  have a3 : nr uu (hd 37 (f - sq G)) ≤ (sumN 37 r : ℝ) / (100 * ONE * ONE) := by
    refine (size_fin (n := 37) (r := r) (c := 100 * ONE * ONE) uu_pos
      (fun m hm => by unfold hd; rw [if_neg (by omega)]) P3 (fun m hm => ?_) (by rw [div_mul_cancel₀ _ P3.ne'])).2
    have e1 : hd 37 (f - sq G) m = f m - sq G m := by unfold hd; rw [if_pos hm]; rfl
    rw [e1]
    have b1 : sq G m * ONE = cf G m := by unfold sq; rw [div_mul_cancel₀ _ O.ne']
    have e2 : |f m - sq G m| * ONE ≤ (((cf d.hi m - cf G m) + (cf G m - cf d.lo m) : ℕ) : ℝ) := by
      rw [show |f m - sq G m| * ONE = |f m - sq G m| * |(ONE : ℝ)| by rw [abs_of_pos O], ← abs_mul, Nat.cast_add]
      have p1 : (0 : ℝ) ≤ ((cf d.hi m - cf G m : ℕ) : ℝ) := Nat.cast_nonneg _
      have p2 : (0 : ℝ) ≤ ((cf G m - cf d.lo m : ℕ) : ℝ) := Nat.cast_nonneg _
      have s1 := sub (cf d.hi m) (cf G m)
      have s2 := sub (cf G m) (cf d.lo m)
      have h1 := hi m hm; have h2 := lo m
      refine abs_le'.2 ⟨?_, ?_⟩ <;> linarith
    calc _ = uu m * (100 * ONE) * (|f m - sq G m| * ONE) := by ring
      _ ≤ _ := by
        rw [hr]; push_cast at e2 ⊢
        exact mul_le_mul (uu_up (by omega)) e2 (mul_nonneg (abs_nonneg _) O.le)
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have a4 : nr (pw σ) (tl 37 f) ≤ (d.T : ℝ) / ONE := by rw [le_div_iff₀ O]; exact T
  have a5 := (good gt).2
  have a6 : nr uu (f - sq G) ≤ (sumN 37 r : ℝ) / (100 * ONE * ONE) + 396 / 100 * ((d.T : ℝ) / ONE) := by linarith
  refine (mul_le_mul_of_nonneg_right a6 P3.le).trans (le_of_eq ?_)
  unfold far; push_cast; rw [← hr]; field_simp

/-- a finite sequence as a state, without any error -/
def plain (G : List ℕ) (c : ℕ) : St := ⟨G, G, 0, c⟩

theorem plain_ok {G : List ℕ} (hG : G.length = 37) (c : ℕ) : Ok σ 37 (sq G) (plain G c) := by
  have O := O
  have e : ∀ i, sq G i * ONE = cf G i := fun i => by unfold sq; rw [div_mul_cancel₀ _ O.ne']
  refine ⟨hG, fun i => (e i).ge, fun i _ => (e i).le, ?_⟩
  have : tl 37 (sq G) = 0 := by
    funext i; unfold tl; split_ifs with h
    · rfl
    · unfold sq; rw [cf_big (by omega)]; simp
  rw [this]; simp [nr, plain]

/-- what the kernel checks for a point: it lies in the region -/
def Reg (G : List ℕ) : Prop := G.length = 37 ∧ cf G 0 = ONE
  ∧ sumN 16 (fun m => cf ellN m * gap (cf G m) (cf bbN m)) * 1000000 ≤ 4 * ONE ^ 2
  ∧ far (plain G 1) bbN * 100000 ≤ 29 * (100 * ONE ^ 2)

instance (G : List ℕ) : Decidable (Reg G) := by unfold Reg; infer_instance

theorem reg_in {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) {G : List ℕ} (hG : Reg G) : (frame h0 h).In (sq G) := by
  have O := O
  obtain ⟨len, z, l1, l2⟩ := hG
  have gd : Gd (pw σ) (sq G - bb) := (sq_good G).sub (pw_pos hσ) (sq_good bbN)
  have l1' : (sumN 16 (fun m => cf ellN m * gap (cf G m) (cf bbN m)) : ℝ) * 1000000 ≤ 4 * ONE ^ 2 := by exact_mod_cast l1
  have l2' : (far (plain G 1) bbN : ℝ) * 100000 ≤ 29 * (100 * ONE ^ 2) := by exact_mod_cast l2
  have xL : |(frame h0 h).L (sq G - bb)| ≤ 0.000004 := by
    refine ell_fin (f := sq G - bb) (r := fun m => cf ellN m * gap (cf G m) (cf bbN m)) (c := ONE * ONE) (mul_pos O O)
      (fun m _ => ?_) (by linarith)
    push_cast; rw [gap_eq, ← ee_mul]
    have e1 : ((cf G m : ℝ) - cf bbN m) = (sq G m - bb m) * ONE := by unfold sq bb; field_simp
    rw [e1, abs_mul, abs_of_pos O]
    exact le_of_eq (by change _ * |sq G m - bb m| * _ = _; ring)
  have sz : nr uu (sq G - bb) ≤ 0.00029 := by
    have t := far_ok (plain_ok len 1) (sq_good G) (G := bbN) fun i hi => cf_big (by change 21 ≤ i; omega)
    refine le_of_mul_le_mul_right (t.trans ?_) P3
    linarith
  refine ⟨sq_good G, ?_, xL, ?_⟩
  · unfold sq; rw [z]; exact div_self O.ne'
  · change nr uu (sq G - bb - (frame h0 h).L (sq G - bb) • vv) ≤ 0.0004
    have a1 := nr_sub_le uu_pos ((frame h0 h).good_u gd) (((frame h0 h).good_u (sq_good vN)).smul ((frame h0 h).L (sq G - bb)))
    rw [nr_smul] at a1
    change nr uu (sq G - bb - (frame h0 h).L (sq G - bb) • vv)
      ≤ nr uu (sq G - bb) + |(frame h0 h).L (sq G - bb)| * nr uu vv at a1
    have a2 : nr uu vv ≤ 26.266 := (frame h0 h).hVu
    have a3 : |(frame h0 h).L (sq G - bb)| * nr uu vv ≤ 0.000004 * 26.266 :=
      mul_le_mul xL a2 (nr_nonneg uu_pos) (by norm_num)
    norm_num at a3 sz ⊢; linarith

/-- the enclosure of one doubling -/
noncomputable def dd (s : St) : St := dbl 37 tD tKl tKh tW tV tC s

/-- what the kernel checks for a step: the doubled sequence is almost `G` -/
def Near (d : St) (G : List ℕ) : Prop := d.ok ≠ 0 ∧ far d G * 100000000000000 ≤ 6 * (100 * ONE ^ 2)

instance (d : St) (G : List ℕ) : Decidable (Near d G) := by unfold Near; infer_instance

/-- one explicit step; the flag stays only if everything is right -/
noncomputable def nx (s : St) : St := plain (dd s).hi (if Near (dd s) (dd s).hi ∧ Reg (dd s).hi then s.ok else 0)

noncomputable def walk : ℕ → St → St
  | 0, s => s
  | k + 1, s => walk k (nx s)

theorem walk_add (i j : ℕ) (s : St) : walk (i + j) s = walk j (walk i s) := by
  induction i generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.succ_add]; exact ih _

theorem walk_succ (i : ℕ) (s : St) : walk (i + 1) s = nx (walk i s) := walk_add i 1 s

theorem walk_flag (s : St) (i : ℕ) : ∀ j, (walk (i + j) s).ok ≠ 0 → (walk i s).ok ≠ 0
  | 0, h => h
  | j + 1, h => by
      refine walk_flag s i j fun h' => h ?_
      rw [← add_assoc, walk_succ]
      change (if _ then (walk (i + j) s).ok else 0) = 0
      rw [h', ite_self]

section
variable {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32)
include h0 h

theorem dd_ok {f : ℕ → ℝ} (f0 : f 0 = 1) (fp : ∀ i, 0 ≤ f i) (gf : Gd (pw σ) f) {s : St} (hs' : Ok σ 37 f s)
    (hok : (dd s).ok ≠ 0) : Ok σ 37 (step κ f) (dd s) :=
  dbl_ok h0 hσ (hs h0 h) (tab h0 h) f0 fp gf hs' hok

theorem near_res {G G' : List ℕ} {c : ℕ} (hG : Reg G) (hG' : G'.length ≤ 37) (hn : Near (dd (plain G c)) G') :
    nr (frame h0 h).u (step κ (sq G) - sq G') ≤ 0.00000000000006 := by
  have ig := reg_in h0 h hG
  have o := dd_ok h0 h ig.2.1 (sq_nonneg G) (sq_good G) (plain_ok hG.1 c) hn.1
  have t := far_ok o ig.step_good (G := G') fun i hi => cf_big (by omega)
  have n' : (far (dd (plain G c)) G' : ℝ) * 100000000000000 ≤ 6 * (100 * ONE ^ 2) := by exact_mod_cast hn.2
  refine le_of_mul_le_mul_right (t.trans ?_) P3
  linarith

/-- the explicit path: the common limit, a point next to it, and then its doublings -/
noncomputable def path (R1 : List ℕ) (i : ℕ) : ℕ → ℝ := if i = 0 then sq limN else sq (walk (i - 1) (plain R1 1)).hi

theorem path_ok {R1 : List ℕ} {K : ℕ} (hH : Reg limN) (h1 : Reg R1) (n0 : Near (dd (plain limN 1)) limN)
    (n1 : Near (dd (plain limN 1)) R1) (hw : (walk K (plain R1 1)).ok ≠ 0) :
    (∀ i ≤ K + 1, (frame h0 h).In (path R1 i)) ∧ Reg (walk K (plain R1 1)).hi
      ∧ nr (frame h0 h).u (step κ (path R1 0) - path R1 0) ≤ 0.00000000000006
      ∧ ∀ i < K + 1, nr (frame h0 h).u (step κ (path R1 i) - path R1 (i + 1)) ≤ 0.00000000000006 := by
  have key : ∀ i ≤ K, Reg (walk i (plain R1 1)).hi ∧ walk i (plain R1 1) = plain (walk i (plain R1 1)).hi 1 := by
    intro i hi
    induction i with
    | zero => exact ⟨h1, rfl⟩
    | succ i ih =>
      obtain ⟨-, e⟩ := ih (by omega)
      have fl : (walk (i + 1) (plain R1 1)).ok ≠ 0 := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi; exact walk_flag _ _ j hw
      rw [walk_succ] at fl ⊢
      set s := walk i (plain R1 1)
      have c : Near (dd s) (dd s).hi ∧ Reg (dd s).hi := by
        by_contra hc; apply fl
        change (if _ then s.ok else 0) = 0; rw [if_neg hc]
      refine ⟨c.2, ?_⟩
      change plain (dd s).hi (if _ then s.ok else 0) = plain (dd s).hi 1
      rw [if_pos c, e]; rfl
  have st : ∀ i < K, Near (dd (plain (walk i (plain R1 1)).hi 1)) (walk (i + 1) (plain R1 1)).hi := by
    intro i hi
    have e := (key i hi.le).2
    have fl : (walk (i + 1) (plain R1 1)).ok ≠ 0 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hi); exact walk_flag _ _ j hw
    rw [← e]
    rw [walk_succ] at fl ⊢
    set s := walk i (plain R1 1)
    by_contra hc; apply fl
    change (if _ then s.ok else 0) = 0; rw [if_neg fun hc' => hc hc'.1]
  have p0 : path R1 0 = sq limN := if_pos rfl
  have ps : ∀ i, path R1 (i + 1) = sq (walk i (plain R1 1)).hi := fun i => by
    unfold path; rw [if_neg (Nat.succ_ne_zero i)]; rfl
  refine ⟨fun i hi => ?_, (key K le_rfl).1, ?_, fun i hi => ?_⟩
  · cases i with
    | zero => rw [p0]; exact reg_in h0 h hH
    | succ i => rw [ps]; exact reg_in h0 h (key i (by omega)).1
  · rw [p0]; exact near_res h0 h hH hH.1.le n0
  · cases i with
    | zero => rw [p0, ps]; exact near_res h0 h hH h1.1.le n1
    | succ i => rw [ps, ps]; exact near_res h0 h (key i (by omega)).1 (key (i + 1) (by omega)).1.1.le (st i (by omega))

omit h0 h in
/-- all sequences close to `G` -/
def box (B : ℕ) (G : List ℕ) : St :=
  ⟨ONE :: (List.zipWith (fun c v => c - (B * v / ONE + 1)) G tV).drop 1,
   ONE :: (List.zipWith (fun c v => c + (B * v / ONE + 1)) G tV).drop 1, B, 1⟩

omit h0 h in
theorem box_ok {f : ℕ → ℝ} (f0 : f 0 = 1) (fp : ∀ i, 0 ≤ f i) (gf : Gd (pw σ) f) {G : List ℕ} (hG : G.length = 37)
    {B : ℕ} (hB : nr (pw σ) (f - sq G) * ONE ≤ B) : Ok σ 37 f (box B G) := by
  have O := O
  have gd : Gd (pw σ) (f - sq G) := gf.sub (pw_pos hσ) (sq_good G)
  have lV : tV.length = 37 := by rw [tV, length_pTab]
  have near : ∀ i < 37, |f i * ONE - cf G i| ≤ ((B * cf tV i / ONE + 1 : ℕ) : ℝ) := by
    intro i hi
    have c := coord (pw_pos hσ) gd i
    change pw σ i * |f i - sq G i| ≤ _ at c
    have s : 0 < pw σ i := pw_pos hσ i
    have v := tV_up i (by omega)
    have e1 : f i * ONE - cf G i = (f i - sq G i) * ONE := by unfold sq; field_simp
    rw [e1, abs_mul, abs_of_pos O]
    refine le_trans ?_ (div_up _ _ one_pos)
    push_cast; rw [le_div_iff₀ O]
    have e2 : pw σ i * σ⁻¹ ^ i = 1 := by unfold pw; rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
    have a0 := abs_nonneg (f i - sq G i)
    calc |f i - sq G i| * ONE * ONE = (pw σ i * |f i - sq G i|) * ONE * (ONE * σ⁻¹ ^ i) := by
          rw [show pw σ i * |f i - sq G i| * ONE * (ONE * σ⁻¹ ^ i) = (pw σ i * σ⁻¹ ^ i) * (|f i - sq G i| * ONE * ONE) by ring,
            e2, one_mul]
      _ ≤ nr (pw σ) (f - sq G) * ONE * (ONE * σ⁻¹ ^ i) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c O.le) (by positivity)
      _ ≤ B * cf tV i := mul_le_mul hB v (by positivity) (Nat.cast_nonneg _)
  have big : ∀ (ϕ : ℕ → ℕ → ℕ) (i : ℕ), 37 ≤ i → cf (List.zipWith ϕ G tV) i = 0 := fun ϕ i hi =>
    cf_big (by rw [List.length_zipWith]; omega)
  refine ⟨?_, fun i => ?_, fun i hi => ?_, ?_⟩
  · simp [box, hG, lV]
  · change ((cf (ONE :: _) i : ℕ) : ℝ) ≤ _
    cases i with
    | zero => rw [cf_zero, f0, one_mul]
    | succ i =>
      rw [cf_succ, cf_drop, add_comm 1 i]
      rcases lt_or_ge (i + 1) 37 with hi | hi
      · rw [cf_zipWith _ _ _ _ (by omega) (by omega)]
        have a := (abs_le.1 (near (i + 1) hi)).1
        rcases le_total (B * cf tV (i + 1) / ONE + 1) (cf G (i + 1)) with g | g
        · rw [Nat.cast_sub g]; linarith
        · rw [Nat.sub_eq_zero_of_le g, Nat.cast_zero]; exact mul_nonneg (fp _) O.le
      · rw [big _ _ hi, Nat.cast_zero]; exact mul_nonneg (fp _) O.le
  · change _ ≤ ((cf (ONE :: _) i : ℕ) : ℝ)
    cases i with
    | zero => rw [cf_zero, f0, one_mul]
    | succ i =>
      rw [cf_succ, cf_drop, add_comm 1 i, cf_zipWith _ _ _ _ (by omega) (by omega)]
      have a := (abs_le.1 (near (i + 1) hi)).2
      rw [Nat.cast_add]; linarith
  · change nr (pw σ) (tl 37 f) * ONE ≤ B
    refine le_trans (mul_le_mul_of_nonneg_right (nr_mono (pw_pos hσ) (fun l => ?_) gd) O.le) hB
    unfold tl; split_ifs with hl
    · simp
    · change |f l| ≤ |f l - sq G l|
      have : sq G l = 0 := by unfold sq; rw [cf_big (by omega)]; simp
      rw [this, sub_zero]

/-- The enclosure after leaving the region, for all magnets that come close to `G`. -/
theorem after {G : List ℕ} (hG : G.length = 37) {B : ℕ} (k : ℕ) {b : ℕ → ℕ → ℝ} (b0 : ∀ j, b j 0 = 1)
    (bp : ∀ j i, 0 ≤ b j i) (gb : ∀ j, Gd (pw σ) (b j)) (sb : ∀ j, b (j + 1) = step κ (b j))
    (hB : nr (pw σ) (b 0 - sq G) * ONE ≤ B) (hok : (it k (box B G)).ok ≠ 0) : Ok σ 37 (b k) (it k (box B G)) :=
  iter_ok h0 hσ (hs h0 h) (tab h0 h) k b _ b0 bp gb sb (box_ok (b0 0) (bp 0) (gb 0) hG hB) hok

end

end Dyson.Num

end

/-! ## 29. The calculation on the warm and on the cold side -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson.Num

/-! ### The calculation, on the warm and on the cold side -/

namespace Fast

def nx (s : St) : St :=
  let d := dbl s
  plain d.hi (if Near d d.hi ∧ Reg d.hi then s.ok else 0)

def walk : ℕ → St → St
  | 0, s => s
  | k + 1, s => walk k (nx s)

end Fast

/-- `2 · 10 ^ (-11)`, multiplied by `2 ^ 192` and rounded up -/
def BB : ℕ := 125542034707733615276715788464153328322047108890

theorem walk_eq {R1 : List ℕ} {s1 s2 s3 s4 s5 s6 : St} (h1 : walk 10 (plain R1 1) = s1) (h2 : walk 10 s1 = s2)
    (h3 : walk 10 s2 = s3) (h4 : walk 10 s3 = s4) (h5 : walk 10 s4 = s5) (h6 : walk 10 s5 = s6) :
    walk 60 (plain R1 1) = s6 := by
  rw [show (60 : ℕ) = 10 + (10 + (10 + (10 + (10 + 10)))) from rfl, walk_add, h1, walk_add, h2, walk_add, h3, walk_add,
    h4, walk_add, h5, h6]

theorem exit_eq {s0 s1 s2 s3 s4 : St} (h1 : it 10 s0 = s1) (h2 : it 10 s1 = s2) (h3 : it 10 s2 = s3)
    (h4 : it 3 s3 = s4) : it 33 s0 = s4 := by
  rw [show (33 : ℕ) = 10 + (10 + (10 + 3)) from rfl, it_add, h1, it_add, h2, it_add, h3, h4]

/-- `wayout n := G` follows the explicit path from `G`: 60 steps in the region, the points are called `n_1, …, n_6`,
and then 33 doublings of a small box, `n_7, …, n_10` -/
macro "wayout " n:ident " := " g:ident : command => do
  let nm (i : ℕ) := Lean.mkIdent (n.getId.appendAfter s!"_{i}")
  let eq (i : ℕ) := Lean.mkIdent (n.getId.appendAfter s!"_eq{i}")
  let w := Lean.mkIdent (n.getId.appendAfter "_walk")
  let e := Lean.mkIdent (n.getId.appendAfter "_exit")
  let cmds ← `(
    def $(nm 1) : St := lit% (Fast.walk 10 (plain $g 1))
    theorem $(eq 1) : walk 10 (plain $g 1) = $(nm 1) := by decide +kernel
    def $(nm 2) : St := lit% (Fast.walk 10 $(nm 1))
    theorem $(eq 2) : walk 10 $(nm 1) = $(nm 2) := by decide +kernel
    def $(nm 3) : St := lit% (Fast.walk 10 $(nm 2))
    theorem $(eq 3) : walk 10 $(nm 2) = $(nm 3) := by decide +kernel
    def $(nm 4) : St := lit% (Fast.walk 10 $(nm 3))
    theorem $(eq 4) : walk 10 $(nm 3) = $(nm 4) := by decide +kernel
    def $(nm 5) : St := lit% (Fast.walk 10 $(nm 4))
    theorem $(eq 5) : walk 10 $(nm 4) = $(nm 5) := by decide +kernel
    def $(nm 6) : St := lit% (Fast.walk 10 $(nm 5))
    theorem $(eq 6) : walk 10 $(nm 5) = $(nm 6) := by decide +kernel
    theorem $w : walk 60 (plain $g 1) = $(nm 6) := walk_eq $(eq 1) $(eq 2) $(eq 3) $(eq 4) $(eq 5) $(eq 6)
    def $(nm 7) : St := lit% (Fast.iter 10 (box BB $(nm 6).hi))
    theorem $(eq 7) : it 10 (box BB $(nm 6).hi) = $(nm 7) := by decide +kernel
    def $(nm 8) : St := lit% (Fast.iter 10 $(nm 7))
    theorem $(eq 8) : it 10 $(nm 7) = $(nm 8) := by decide +kernel
    def $(nm 9) : St := lit% (Fast.iter 10 $(nm 8))
    theorem $(eq 9) : it 10 $(nm 8) = $(nm 9) := by decide +kernel
    def $(nm 10) : St := lit% (Fast.iter 3 $(nm 9))
    theorem $(eq 10) : it 3 $(nm 9) = $(nm 10) := by decide +kernel
    theorem $e : it 33 (box BB $(nm 6).hi) = $(nm 10) := exit_eq $(eq 7) $(eq 8) $(eq 9) $(eq 10))
  return cmds

set_option Elab.async false

theorem lim_reg : Reg limN := by decide +kernel
theorem lim_near : Near (dd (plain limN 1)) limN := by decide +kernel
theorem warm_reg : Reg warmN := by decide +kernel
theorem warm_near : Near (dd (plain limN 1)) warmN := by decide +kernel
theorem cold_reg : Reg coldN := by decide +kernel
theorem cold_near : Near (dd (plain limN 1)) coldN := by decide +kernel

wayout warm := warmN
wayout cold := coldN

theorem warm_flag : warm_6.ok ≠ 0 ∧ warm_10.ok ≠ 0 := by decide +kernel
theorem cold_flag : cold_6.ok ≠ 0 ∧ cold_10.ok ≠ 0 := by decide +kernel
/-- the end of the path is far enough from the limit -/
theorem warm_ell : dot ellN warm_6.hi * 1000000 + 3 * ONE ^ 2 ≤ dot ellN bbN * 1000000 := by decide +kernel
theorem cold_ell : dot ellN bbN * 1000000 + 3 * ONE ^ 2 ≤ dot ellN cold_6.hi * 1000000 := by decide +kernel
/-- the moments are small on the warm side and large on the cold side -/
theorem warm_small : (sumN 36 (fun m => cf tW (m + 1) * cf warm_10.hi (m + 1)) + warm_10.T * ONE) * 100 ≤ 36 * ONE ^ 2 := by
  decide +kernel
theorem cold_large : 13 * ONE ≤ 10 * cf cold_10.lo 1 := by decide +kernel

end Dyson.Num

end

/-! ## 30. What this calculation means -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson.Num

section
variable {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32)
include h0 h

/-- a sequence that follows the doubling and consists of moments -/
def Orbit (κ : ℝ) (b : ℕ → ℕ → ℝ) : Prop :=
  (∀ j, b j 0 = 1) ∧ (∀ j i, 0 ≤ b j i) ∧ (∀ j, Gd (pw σ) (b j)) ∧ ∀ j, b (j + 1) = step κ (b j)

/-- an explicit path in the region that starts near the common limit -/
def Path (r : ℕ → ℕ → ℝ) : Prop :=
  (∀ i ≤ 61, (frame h0 h).In (r i)) ∧ nr (frame h0 h).u (step κ (r 0) - r 0) ≤ 0.00000000000006
    ∧ ∀ i < 61, nr (frame h0 h).u (step κ (r i) - r (i + 1)) ≤ 0.00000000000006

omit h0 h in
theorem bbox : (0.00000000002 : ℝ) * ONE ≤ (BB : ℕ) := by norm_num [BB, ONE]

omit h0 h in
theorem ell_sum (G : List ℕ) : (∑ m ∈ range 16, ee m * sq G m) * ONE ^ 2 = dot ellN G := by
  have O := O
  rw [dot_eq ellN G 16 lenEll, sum_mul]; push_cast
  refine sum_congr rfl fun m _ => ?_; unfold ee sq; field_simp

theorem L_sq (G : List ℕ) : (frame h0 h).L (sq G - bb) * ONE ^ 2 = (dot ellN G : ℝ) - dot ellN bbN := by
  have e : (frame h0 h).L (sq G - bb) = ∑ m ∈ range 16, ee m * sq G m - ∑ m ∈ range 16, ee m * sq bbN m := by
    change ∑ m ∈ range 16, ee m * (sq G m - bb m) = _
    rw [← sum_sub_distrib]; refine sum_congr rfl fun m _ => ?_
    change _ = ee m * sq G m - ee m * bb m; ring
  rw [e, sub_mul, ell_sum, ell_sum]

/-- **The way to the warm side.** -/
theorem warm_path : ∃ r, Path h0 h r ∧ (frame h0 h).L (r 61 - bb) ≤ -0.000003
    ∧ ∀ b, Orbit κ b → nr (pw σ) (b 0 - r 61) ≤ 0.00000000002 → excess σ (b 33) ≤ 0.36 := by
  have O := O
  have fl : (walk 60 (plain warmN 1)).ok ≠ 0 := by rw [warm_walk]; exact warm_flag.1
  obtain ⟨p1, p2, p3, p4⟩ := path_ok h0 h (K := 60) lim_reg warm_reg lim_near warm_near fl
  have e : path warmN 61 = sq warm_6.hi := by unfold path; rw [if_neg (by norm_num)]; rw [warm_walk]
  rw [warm_walk] at p2
  refine ⟨path warmN, ⟨p1, p3, p4⟩, ?_, fun b hb hn => ?_⟩
  · have k : (dot ellN warm_6.hi : ℝ) * 1000000 + 3 * ONE ^ 2 ≤ dot ellN bbN * 1000000 := by exact_mod_cast warm_ell
    have l := L_sq h0 h warm_6.hi
    rw [e]
    have P := P1
    refine le_of_mul_le_mul_right ?_ P
    rw [l]; linarith
  · rw [e] at hn
    have B : nr (pw σ) (b 0 - sq warm_6.hi) * ONE ≤ (BB : ℕ) := (mul_le_mul_of_nonneg_right hn O.le).trans bbox
    have a := after h0 h p2.1 33 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 B (by rw [warm_exit]; exact warm_flag.2)
    rw [warm_exit] at a
    obtain ⟨-, -, hi, T⟩ := a
    have k : ((sumN 36 (fun m => cf tW (m + 1) * cf warm_10.hi (m + 1)) : ℝ) + warm_10.T * ONE) * 100 ≤ 36 * ONE ^ 2 := by
      exact_mod_cast warm_small
    -- the size
    set f := b 33 with hf
    have gf : Gd (pw σ) f := hb.2.2.1 33
    have gt := Gd_mono (pw_pos hσ) (tl_abs 37 f) gf
    have gez := ez_good (pw σ)
    have gh := Gd_mono (pw_pos hσ) (hd_abs 37 (f - ez)) (gf.sub (pw_pos hσ) gez)
    have split : f - ez = hd 37 (f - ez) + tl 37 f := by
      funext l; change f l - ez l = hd 37 (f - ez) l + tl 37 f l
      unfold hd tl; split_ifs with hl
      · rw [add_zero]; rfl
      · rw [ez_pos (by omega)]; ring
    have s1 := nr_add_le (pw_pos hσ) gh gt
    rw [← split] at s1
    have s2 : nr (pw σ) (tl 37 f) ≤ (warm_10.T : ℝ) / ONE := by rw [le_div_iff₀ O]; exact T
    have s3 : nr (pw σ) (hd 37 (f - ez)) = ∑ l ∈ range 37, pw σ l * |hd 37 (f - ez) l| :=
      (finite_size (v := pw σ) (s := range 37) fun l hl => by
        unfold hd; rw [if_neg (by simpa using hl)]).2
    have s4 : nr (pw σ) (hd 37 (f - ez)) * ONE ^ 2 ≤ sumN 36 (fun m => cf tW (m + 1) * cf warm_10.hi (m + 1)) := by
      rw [s3, sum_range_succ', sumN_eq]
      have z : hd 37 (f - ez) 0 = 0 := by
        unfold hd; rw [if_pos (by norm_num)]; change f 0 - ez 0 = 0; rw [show f 0 = 1 from hb.1 33, ez_zero, sub_self]
      rw [z, abs_zero, mul_zero, add_zero, sum_mul]; push_cast
      refine sum_le_sum fun m hm => ?_
      have hm : m < 36 := mem_range.1 hm
      have e1 : hd 37 (f - ez) (m + 1) = f (m + 1) := by
        unfold hd; rw [if_pos (by omega)]; change f (m + 1) - ez (m + 1) = _; rw [ez_pos (Nat.succ_ne_zero m), sub_zero]
      rw [e1, abs_of_nonneg (hb.2.1 33 _)]
      calc pw σ (m + 1) * f (m + 1) * ONE ^ 2 = (pw σ (m + 1) * ONE) * (f (m + 1) * ONE) := by ring
        _ ≤ _ := mul_le_mul (w_up (by omega)) (hi (m + 1) (by omega)) (mul_nonneg (hb.2.1 33 _) O.le) (Nat.cast_nonneg _)
    have P := P1
    unfold excess
    refine le_of_mul_le_mul_right ?_ P
    have s5 : nr (pw σ) (tl 37 f) * ONE ^ 2 ≤ warm_10.T * ONE := by
      calc _ ≤ (warm_10.T : ℝ) / ONE * ONE ^ 2 := mul_le_mul_of_nonneg_right s2 P.le
        _ = _ := by field_simp
    have s6 := mul_le_mul_of_nonneg_right s1 P.le
    rw [add_mul] at s6; linarith

/-- **The way to the cold side.** -/
theorem cold_path : ∃ r, Path h0 h r ∧ 0.000003 ≤ (frame h0 h).L (r 61 - bb)
    ∧ ∀ b, Orbit κ b → nr (pw σ) (b 0 - r 61) ≤ 0.00000000002 → 2.6 ≤ 2 * b 33 1 := by
  have O := O
  have fl : (walk 60 (plain coldN 1)).ok ≠ 0 := by rw [cold_walk]; exact cold_flag.1
  obtain ⟨p1, p2, p3, p4⟩ := path_ok h0 h (K := 60) lim_reg cold_reg lim_near cold_near fl
  have e : path coldN 61 = sq cold_6.hi := by unfold path; rw [if_neg (by norm_num)]; rw [cold_walk]
  rw [cold_walk] at p2
  refine ⟨path coldN, ⟨p1, p3, p4⟩, ?_, fun b hb hn => ?_⟩
  · have k : (dot ellN bbN : ℝ) * 1000000 + 3 * ONE ^ 2 ≤ dot ellN cold_6.hi * 1000000 := by exact_mod_cast cold_ell
    have l := L_sq h0 h cold_6.hi
    rw [e]
    have P := P1
    refine le_of_mul_le_mul_right ?_ P
    rw [l]; linarith
  · rw [e] at hn
    have B : nr (pw σ) (b 0 - sq cold_6.hi) * ONE ≤ (BB : ℕ) := (mul_le_mul_of_nonneg_right hn O.le).trans bbox
    have a := after h0 h p2.1 33 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 B (by rw [cold_exit]; exact cold_flag.2)
    rw [cold_exit] at a
    have lo := a.2.1 1
    have k : (13 : ℝ) * ONE ≤ 10 * cf cold_10.lo 1 := by exact_mod_cast cold_large
    refine le_of_mul_le_mul_right ?_ O
    linarith

end
end Dyson.Num

end

/-! ## 31. The growth constants in numbers -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson.Num

section
variable {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32)
include h0 h

omit h0 h in
theorem lam_eq : lam = 1496499 / 1048576 := by norm_num [lam, lamN]

/-- the growth in the region, in numbers -/
noncomputable def rates : Rates (frame h0 h) where
  a := 0.01
  q := 0.985
  μ := 1.33
  ρ := 2
  r := 0.74
  ha := by norm_num
  hq := by change (0.97808 : ℝ) + 0.6605 * 0.01 ≤ 0.985; norm_num
  hq1 := by norm_num
  hμ := by norm_num
  hμ' := by change (1.33 : ℝ) + 0.000805 / 0.01 ≤ lam - 0.0111; rw [lam_eq]; norm_num
  hρ := by norm_num
  hρa := by norm_num
  hρ' := by change (0.97808 : ℝ) * 2 + 0.6605 ≤ 2 * (lam - 0.0111 - 0.000805 * 2); rw [lam_eq]; norm_num
  hr := by change (0.97808 : ℝ) + 0.000805 * 2 ≤ 0.74 * 1.33; norm_num
  hr1 := by norm_num
  hν := by change (1 : ℝ) < lam - 0.0111 - 0.01 * 0.6605; rw [lam_eq]; norm_num

theorem KS_small : Frame.KS (rates h0 h) * 0.00000000000006 ≤ 0.000000000018 := by
  change ((0.6605 : ℝ) * ((0.1197 + 0.01 * (1 + 0.1197 * 26.266)) / (lam - 0.0111 - 0.01 * 0.6605 - 1))
    + (1 + 0.1197 * 26.266)) / (1 - 0.985) * 0.00000000000006 ≤ 0.000000000018
  rw [lam_eq]; norm_num

/-- The common limit lies well inside the region. -/
theorem g_inside {g : ℕ → ℝ} (ig : (frame h0 h).In g) (hg : step κ g = g) :
    |(frame h0 h).L (g - bb)| ≤ 0.0000008 ∧ nr uu ((frame h0 h).P (g - bb)) ≤ 0.00004 := by
  obtain ⟨s, s'⟩ := Frame.step_from_sharp ig
  rw [hg] at s s'
  change |(frame h0 h).L (g - bb) - lam * (frame h0 h).L (g - bb)|
    ≤ 0.0111 * |(frame h0 h).L (g - bb)| + 0.000805 * 0.0004 + 0.000000000000754 at s
  change nr uu ((frame h0 h).P (g - bb)) ≤ 0.97808 * nr uu ((frame h0 h).P (g - bb))
    + 0.6605 * |(frame h0 h).L (g - bb)| + 0.000000226 at s'
  set x := (frame h0 h).L (g - bb) with hx
  have e : x - lam * x = -((lam - 1) * x) := by ring
  rw [e, abs_neg, abs_mul, abs_of_pos (by rw [lam_eq]; norm_num)] at s
  have x1 : |x| ≤ 0.0000008 := by
    rw [lam_eq] at s; have := abs_nonneg x; norm_num at s ⊢; linarith
  refine ⟨x1, ?_⟩
  norm_num at s' x1 ⊢; linarith

/-- everything close to the limit lies in the region -/
theorem near_in {g f : ℕ → ℝ} (ig : (frame h0 h).In g) (hg : step κ g = g) (gf : Gd (pw σ) f) (f0 : f 0 = 1)
    (hf : nr (pw σ) (f - g) ≤ 0.000001) : (frame h0 h).In f ∧ |(frame h0 h).L (f - bb)| ≤ 0.000001 := by
  obtain ⟨g1, g2⟩ := g_inside h0 h ig hg
  have gd : Gd (pw σ) (f - g) := gf.sub (pw_pos hσ) ig.1
  have e : f - bb = (g - bb) + (f - g) := by abel
  have l : |(frame h0 h).L (f - g)| ≤ 0.1197 * nr (pw σ) (f - g) := (frame h0 h).hLs _ gd
  have L1 : |(frame h0 h).L (f - bb)| ≤ 0.000001 := by
    rw [e, Frame.L_add]
    have := abs_add_le ((frame h0 h).L (g - bb)) ((frame h0 h).L (f - g))
    norm_num at g1 l hf ⊢; linarith
  refine ⟨⟨gf, f0, L1.trans ?_, ?_⟩, L1⟩
  · change (0.000001 : ℝ) ≤ 0.000004; norm_num
  · change nr uu ((frame h0 h).P (f - bb)) ≤ 0.0004
    rw [e, Frame.P_add]
    have kp : Frame.KP (frame h0 h) = 396 / 100 + 0.1197 * 26.266 := rfl
    have p := Frame.P_le (F := frame h0 h) gd
    rw [kp] at p
    change nr uu ((frame h0 h).P (f - g)) ≤ (396 / 100 + 0.1197 * 26.266) * nr (pw σ) (f - g) at p
    have t := nr_add_le uu_pos ((frame h0 h).good_u ((frame h0 h).good_P (ig.1.sub (pw_pos hσ) (sq_good bbN))))
      ((frame h0 h).good_u ((frame h0 h).good_P gd))
    change nr uu ((frame h0 h).P (g - bb) + (frame h0 h).P (f - g))
      ≤ nr uu ((frame h0 h).P (g - bb)) + nr uu ((frame h0 h).P (f - g)) at t
    have N0 := nr_nonneg (f := f - g) (pw_pos hσ)
    norm_num at g2 p hf ⊢; linarith

/-- in the region the first moment is about 0.36 -/
theorem first {f : ℕ → ℝ} (hf : (frame h0 h).In f) : 0.35 ≤ f 1 := by
  have c := coord (pw_pos hσ) hf.sub_good 1
  have n := hf.near
  change pw σ 1 * |f 1 - bb 1| ≤ nr (pw σ) (f - bb) at c
  change nr (pw σ) (f - bb) ≤ 0.00045663 at n
  have k : 358 * ONE ≤ cf bbN 1 * 1000 := by decide +kernel
  have k' : (358 : ℝ) * ONE ≤ cf bbN 1 * 1000 := by exact_mod_cast k
  have b1 : 0.358 ≤ bb 1 := by unfold bb; rw [le_div_iff₀ O]; linarith
  have p : pw σ 1 = 43 / 25 := by unfold pw; norm_num
  rw [p] at c
  have := abs_le.1 (show |f 1 - bb 1| ≤ 0.00027 by have := abs_nonneg (f 1 - bb 1); norm_num at n ⊢; linarith)
  norm_num at b1 this ⊢; linarith [this.1]

end
end Dyson.Num

end

/-! ## 32. Magnets after they have left the region -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson.Num

section
variable {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32)

/-- the facts about the region that the general theorems need -/
noncomputable def setting {g : ℕ → ℝ} (ig : (frame h0 h).In g) (hg : step κ g = g) : Setting (frame h0 h) g where
  η := 0.000001
  c := 1 / 8
  ig := ig
  hg := hg
  hη := by norm_num
  hrx := by change (0 : ℝ) < 0.000004; norm_num
  hc := by norm_num
  near := fun f gf f0 hf => by
    have t := near_in h0 h ig hg gf f0 hf
    refine ⟨t.1, t.2.trans ?_⟩
    change (0.000001 : ℝ) ≤ 0.000004 / 4; norm_num
  low := fun f hf => by
    have k : ONE = 8 * cf ellN 1 := by decide +kernel
    have k' : (ONE : ℝ) = 8 * cf ellN 1 := by exact_mod_cast k
    have O := O
    have e : ee 1 = 1 / 8 := by unfold ee; rw [div_eq_div_iff O.ne' (by norm_num)]; linarith
    have s : ee 1 * f 1 ≤ ∑ m ∈ range 16, ee m * f m :=
      single_le_sum (f := fun m => ee m * f m) (fun m _ => mul_nonneg (ee_nonneg m) (hf m)) (by simp)
    rw [e] at s; exact s
  first := fun f hf => by have := first h0 h hf; norm_num at this ⊢; linarith

variable {g : ℕ → ℝ} (ig : (frame h0 h).In g) (hg : step κ g = g)
  {k : ℕ} [Nonempty (Fin k)] (a : Fin k → ℝ) (τ : Fin k ≃ Fin k) (ht : ∀ i, a (τ i) = -a i)
  {βc : ℝ} (hβ : 0 < βc) {n₁ : ℕ} (hin : ∀ n, (frame h0 h).In (hh κ a βc (n₁ + n)))
  (hcl : ∀ n, |(frame h0 h).L (hh κ a βc (n₁ + n) - bb)| ≤ 0.000001)

include h ht hβ hin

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
    hh_succ h0 hσ (hs h0 h) a τ ht b0.le (n₁ + n)
  have Lm : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → ∀ n, (frame h0 h).L (hh κ a x n - bb) ≤ (frame h0 h).L (hh κ a y n - bb) := by
    intro x y hx hxy n
    refine sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (ee_nonneg m)
    change hh κ a x n m - bb m ≤ hh κ a y n m - bb m
    linarith [hh_mono h0 a τ ht hx hxy n m]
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
    fun j => hh_succ h0 hσ (hs h0 h) a τ ht b0 (n + j)⟩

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
    linarith [hh_mono h0 a τ ht b2.le p.1.le (n₁ + (N + 1)) m]
  have c := hcl (N + 1)
  have hϕ : ϕ hi = (frame h0 h).L (hh κ a βc (n₁ + (N + 1)) - bb) := by simp only [ϕ]; rw [hc]
  rw [← hϕ] at c
  have rx : |(frame h0 h).L (r 61 - bb)| ≤ 0.000004 := (hr.1 61 le_rfl).2.2.1
  have lowx : ϕ lo < -0.000004 := by
    by_contra! hge
    refine out ⟨?_, by rw [hc]; exact hin _⟩
    rw [show n₁ + (N + 1) = n₁ + N + 1 by ring, hh_succ h0 hσ (hs h0 h) a τ ht b2.le]
    refine Frame.step_in (inn N le_rfl).1 ?_
    rw [← hh_succ h0 hσ (hs h0 h) a τ ht b2.le]
    change |ϕ lo| ≤ 0.000004
    have := (abs_le.1 c).2
    exact abs_le.2 ⟨hge, by norm_num at this ⊢; linarith⟩
  have mem : (frame h0 h).L (r 61 - bb) ∈ Set.Icc (ϕ lo) (ϕ hi) := by
    have := (abs_le.1 rx).1; have := (abs_le.1 c).1
    constructor
    · linarith
    · norm_num at this hz ⊢; linarith
  obtain ⟨β, ⟨h1, h2⟩, e⟩ := intermediate_value_Icc p.1.le cϕ.continuousOn mem
  have f := follow h0 h a τ ht hβ hin p hst inn hN hq hr h1 h2 e
  have b0 : 0 < β := b2.trans_le h1
  have fin := hend _ (orbit h0 h a τ ht b0.le (n₁ + (N + 1))) (by simpa using f)
  refine le_trans ?_ fin
  have g1 := (hh_good h0 a b2.le (n₁ + (N + 1) + 33)).sub (pw_pos hσ) (ez_good _)
  have g2 := (hh_good h0 a b0.le (n₁ + (N + 1) + 33)).sub (pw_pos hσ) (ez_good _)
  refine nr_mono (pw_pos hσ) (fun l => ?_) g2
  change |hh κ a lo _ l - ez l| ≤ |hh κ a β _ l - ez l|
  by_cases hl : l = 0
  · subst hl; rw [hh_zero, hh_zero, ez_zero]
  · rw [ez_pos hl, sub_zero, sub_zero, abs_of_nonneg (hh_nonneg h0 a b2.le _ _), abs_of_nonneg (hh_nonneg h0 a b0.le _ _)]
    exact hh_mono h0 a τ ht b2.le h1 _ l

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
    linarith [hh_mono h0 a τ ht b2.le p.1.le (n₁ + (N + 1)) m]
  have rx : |(frame h0 h).L (r 61 - bb)| ≤ 0.000004 := (hr.1 61 le_rfl).2.2.1
  have highx : 0.000004 < ϕ hi := by
    by_contra! hge
    refine out ⟨by rw [hc]; exact hin _, ?_⟩
    rw [show n₁ + (N + 1) = n₁ + N + 1 by ring, hh_succ h0 hσ (hs h0 h) a τ ht hi0.le]
    refine Frame.step_in (inn N le_rfl).2 ?_
    rw [← hh_succ h0 hσ (hs h0 h) a τ ht hi0.le]
    change |ϕ hi| ≤ 0.000004
    have := (abs_le.1 c).1
    exact abs_le.2 ⟨by norm_num at this ⊢; linarith, hge⟩
  have mem : (frame h0 h).L (r 61 - bb) ∈ Set.Icc (ϕ lo) (ϕ hi) := by
    have := (abs_le.1 rx).2; have := (abs_le.1 c).2
    constructor
    · norm_num at this hz ⊢; linarith
    · linarith
  obtain ⟨β, ⟨h1, h2⟩, e⟩ := intermediate_value_Icc p.1.le cϕ.continuousOn mem
  have f := follow h0 h a τ ht hβ hin p hst inn hN hq hr h1 h2 e
  have b0 : 0 < β := b2.trans_le h1
  have fin := hend _ (orbit h0 h a τ ht b0.le (n₁ + (N + 1))) (by simpa using f)
  refine fin.trans ?_
  have := hh_mono h0 a τ ht b0.le h2 (n₁ + (N + 1) + 33) 1
  linarith

end
end Dyson.Num

end

/-! ## 33. Ten digits of the growth factor, nine of the exponent -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson.Num

/-! ### The growth factor in numbers -/

/-- the growing direction at the common limit, more precisely than `vN` (multiplied by `2 ^ 192`) -/
def dirN : List ℕ := [0, 6987181772752829421787340608929617574288484112300830397911, 5639208643287838466379726667034380396972926234932087865660, 3340905706462274449166434697080564969387107705204327860645, 1661833526528916046352167219952717444900596393973444012412, 727929695716481398429315025504490649962057223141623192770, 287945269113148226292811969003650062786070568893379466642, 104519321971069647868549948913003550182801777657963384366, 35207637189239070695180319162334490900729886909379438220, 11099314540059697428506821490748834828034510913005275202, 3296438614433456562113922543860068108967761438174019801, 927263172696081651265716188469984908085139364940872496, 248135882938270386897477493594795263161942297430943192, 63404873085583915275010320393738003040717629698261893, 15519822631205793262127839552524978815454522699659299, 3649064465192356331969988584655992088184087376880277, 826146957386984649873684505297265709197595487894941, 180485349020469936860790900227757774203653558043241, 38120762419213798748842711145355148390195662216803, 7797523417378821922679321671251672408499626434936, 1547016919590125888935214399165665741361226928292, 298113839564991684157449173843165836792801737813, 55868815344918097115244884736944467669348172191, 10194400447535396180470778265789203402026200348, 1813102608872817233647120860909001393208229852, 314614620660213695610903170715847571259714363, 53312190025131057478088526144891150926230249, 8829415788975162220066189491468691568843571, 1430330548579161102689563302724132685014248, 226807858366979043427481087761396016864185, 35228534505154737092470666950274959211085, 5363208722402104603761781775345363945269, 800774665273406223176972425942491247056, 117326968012562056031742849296051588284, 16877943771717554690196244409478388161, 2385034796308903353153218120526891511, 331230905924283985146286729443345479]

/-- the growth factor times the constant term, multiplied by `2 ^ 100` -/
def growN : ℕ := 2403045335386400480113393558327

theorem limit_check : (dd (plain limN 1)).ok ≠ 0 ∧ far (dd (plain limN 1)) limN * 100000000000000000 ≤ 51 * (100 * ONE ^ 2) := by
  decide +kernel

noncomputable def hiX : List ℕ := quad 1 tD tKh limN dirN
noncomputable def loX : List ℕ := quad 0 tD tKl limN dirN
noncomputable def hiQ : List ℕ := quad 1 tD tKh limN limN
noncomputable def loQ : List ℕ := quad 0 tD tKl limN limN

/-- bound for `2 x m - 2 x 0 s m - (growN / 2 ^ 100) w m`, multiplied by `2 ^ 100` and `ONE` -/
noncomputable def rowD (d : St) (m : ℕ) : ℕ :=
  max (2 ^ 101 * cf hiX m - (2 ^ 101 * (cf loX 0 * cf d.lo m / ONE) + growN * cf dirN m))
    (2 ^ 101 * (cf hiX 0 * cf d.hi m / ONE + 1) + growN * cf dirN m - 2 ^ 101 * cf loX m)

theorem dir_len : dirN.length = 37 := by decide +kernel
theorem lim_len : limN.length = 37 := by decide +kernel
theorem hiX_len : hiX.length = 73 := by decide +kernel

theorem dir_head : sumN 37 (fun m => wtN m * cf tW m * rowD (dd (plain limN 1)) m) * 1000000000000000
    ≤ 100 * ONE ^ 2 * 2 ^ 100 := by decide +kernel
theorem dir_tail1 : sumN 73 (fun m => if m < 37 then 0 else cf tW m * cf hiX m) * 1000000000000000 ≤ 5 * ONE ^ 2 := by
  decide +kernel
theorem dir_tail2 : cf hiX 0 * (dd (plain limN 1)).T * 1000000000000000 ≤ ONE ^ 2 := by decide +kernel
theorem dir_ell : dot ellN dirN * 1000000 ≤ 1000001 * ONE ^ 2 ∧ 999999 * ONE ^ 2 ≤ dot ellN dirN * 1000000 := by
  decide +kernel
theorem dir_size : sumN 37 (fun m => cf tW m * cf dirN m) * 100 ≤ 1416 * ONE ^ 2 := by decide +kernel
theorem grow_bounds : 1427172478177 * (2 ^ 100 * cf hiQ 0) ≤ growN * ONE * 1000000000000
    ∧ growN * ONE * 1000000000000 ≤ 1427172478178 * (2 ^ 100 * cf loQ 0) := by decide +kernel

section
variable {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32)
include h0 h

/-- bounds for the product of two finite sequences -/
theorem encl2 {G G' : List ℕ} (l0 : G.length = 37) (l1 : G'.length = 37) (m : ℕ) :
    (cf (quad 0 tD tKl G G') m : ℝ) ≤ Q κ (sq G) (sq G') m * ONE
      ∧ Q κ (sq G) (sq G') m * ONE ≤ (cf (quad 1 tD tKh G G') m : ℝ) := by
  have t := tab h0 h
  have e : ∀ (G : List ℕ) (i : ℕ), sq G i * ONE = cf G i := fun G i => by
    unfold sq; rw [div_mul_cancel₀ _ O.ne']
  constructor
  · exact quad_low h0 hσ (hs h0 h) t.hD t.hKl (sq_nonneg G) (sq_nonneg G') (sq_good G) (sq_good G')
      (fun i => (e _ i).ge) (fun i => (e _ i).ge) m
  · exact quad_up h0 hσ (hs h0 h) (a := 37) (b := 37) (by norm_num) (by norm_num) t.hD t.lD t.lK
      t.hKh (sq_nonneg G) (sq_nonneg G') l0 l1 (fun i hi => by unfold sq; rw [cf_big (by omega)]; simp)
      (fun i hi => by unfold sq; rw [cf_big (by omega)]; simp) (sq_good G) (sq_good G')
      (fun i _ => (e _ i).le) (fun i _ => (e _ i).le) m

/-- The explicit sequence `limN` is extremely close to the common limit. -/
theorem limit_near {g : ℕ → ℝ} (ig : (frame h0 h).In g) (hg : step κ g = g) :
    nr (pw σ) (sq limN - g) ≤ 0.00000000000012 := by
  have iH := reg_in h0 h lim_reg
  have o := dd_ok h0 h iH.2.1 (sq_nonneg limN) (sq_good limN) (plain_ok lim_len 1) limit_check.1
  have t := far_ok o iH.step_good (G := limN) fun i hi => cf_big (by rw [lim_len]; omega)
  have n' : (far (dd (plain limN 1)) limN : ℝ) * 100000000000000000 ≤ 51 * (100 * ONE ^ 2) := by exact_mod_cast limit_check.2
  have d : nr uu (step κ (sq limN) - sq limN) ≤ 0.00000000000000051 := by
    refine le_of_mul_le_mul_right (t.trans ?_) P3
    linarith
  set H := sq limN with hH
  have gd : Gd (pw σ) (step κ H - H) := iH.step_good.sub (pw_pos hσ) iH.1
  have gu := (frame h0 h).good_u gd
  have ld : |(frame h0 h).L (step κ H - H)| ≤ 0.1197 * 0.00000000000000051 := by
    have t1 : |(frame h0 h).L (step κ H - H)| ≤ 0.1197 * nr (pw σ) (step κ H - H) := (frame h0 h).hLs _ gd
    have t2 : nr (pw σ) (step κ H - H) ≤ nr uu (step κ H - H) := (frame h0 h).nr_le_u gd
    norm_num at t1 d ⊢; linarith
  have pd : nr uu ((frame h0 h).P (step κ H - H)) ≤ 0.00000000000000212 := by
    have a1 := nr_sub_le uu_pos gu (((frame h0 h).good_u (sq_good vN)).smul ((frame h0 h).L (step κ H - H)))
    rw [nr_smul] at a1
    have a2 : nr uu vv ≤ 26.266 := (frame h0 h).hVu
    have a3 := mul_le_mul ld a2 (nr_nonneg uu_pos) (by norm_num)
    change nr uu ((frame h0 h).P (step κ H - H)) ≤ nr uu (step κ H - H) + |(frame h0 h).L (step κ H - H)| * nr uu vv at a1
    norm_num at a3 d ⊢; linarith
  obtain ⟨c1, c2⟩ := Frame.contract iH ig
  rw [hg] at c1 c2
  have e : step κ H - g = (step κ H - H) + (H - g) := by abel
  have L1 : (frame h0 h).L (step κ H - g) = (frame h0 h).L (step κ H - H) + (frame h0 h).L (H - g) := by rw [e, Frame.L_add]
  have gHg : Gd (pw σ) (H - g) := iH.1.sub (pw_pos hσ) ig.1
  set x := (frame h0 h).L (H - g) with hx
  set y := (frame h0 h).L (step κ H - H) with hy
  change |(frame h0 h).L (step κ H - g) - lam * x| ≤ 0.0111 * |x| + 0.000805 * nr uu ((frame h0 h).P (H - g)) at c1
  change nr uu ((frame h0 h).P (step κ H - g)) ≤ 0.97808 * nr uu ((frame h0 h).P (H - g)) + 0.6605 * |x| at c2
  rw [L1] at c1
  have Pt : nr uu ((frame h0 h).P (H - g)) ≤ nr uu ((frame h0 h).P (step κ H - g)) + nr uu ((frame h0 h).P (step κ H - H)) := by
    have e2 : H - g = (step κ H - g) - (step κ H - H) := by abel
    have g1 := (frame h0 h).good_u ((frame h0 h).good_P (iH.step_good.sub (pw_pos hσ) ig.1))
    have g2 := (frame h0 h).good_u ((frame h0 h).good_P gd)
    have := nr_sub_le uu_pos g1 g2
    rw [← Frame.P_sub, ← e2] at this; exact this
  have x1 : (lam - 1) * |x| ≤ 0.0111 * |x| + 0.000805 * nr uu ((frame h0 h).P (H - g)) + |y| := by
    have : |(lam - 1) * x| ≤ |y + x - lam * x| + |y| := by
      have := abs_sub (y + x - lam * x) y
      rw [show y + x - lam * x - y = -((lam - 1) * x) by ring, abs_neg] at this; exact this
    rw [abs_mul, abs_of_pos (by rw [lam_eq]; norm_num)] at this; linarith
  have s : nr (pw σ) (H - g) ≤ |x| * 14.157 + nr uu ((frame h0 h).P (H - g)) := (frame h0 h).size_le gHg
  have Y0 : 0 ≤ nr uu ((frame h0 h).P (H - g)) := nr_nonneg uu_pos
  have X0 := abs_nonneg x
  rw [lam_eq] at x1
  norm_num at x1 c2 pd ld s ⊢
  linarith

/-- `dirN` is almost an eigen-direction of the derivative at `limN`; `l'` is the approximate growth factor. -/
theorem dir_near : ∃ l' : ℝ, 1.427172478177 ≤ l' ∧ l' ≤ 1.427172478178
    ∧ nr uu (Frame.D κ (sq limN) (sq limN) (sq dirN) - l' • sq dirN) ≤ 0.00000000000005 := by
  have O := O
  have iH := reg_in h0 h lim_reg
  have o := dd_ok h0 h iH.2.1 (sq_nonneg limN) (sq_good limN) (plain_ok lim_len 1) limit_check.1
  obtain ⟨-, slo, shi, sT⟩ := o
  set d := dd (plain limN 1) with hdd
  set H := sq limN with hH
  set w := sq dirN with hw
  set s := step κ H with hs'
  have gs : Gd (pw σ) s := iH.step_good
  set x := Q κ H w with hx
  have xb : ∀ m, (cf loX m : ℝ) ≤ x m * ONE ∧ x m * ONE ≤ cf hiX m := encl2 h0 h lim_len dir_len
  have qb' : (cf loQ 0 : ℝ) ≤ Q κ H H 0 * ONE ∧ Q κ H H 0 * ONE ≤ cf hiQ 0 := encl2 h0 h lim_len lim_len 0
  set q := Q κ H H 0 with hq
  have q1 : 1 ≤ q := by
    have k : ONE ≤ cf loQ 0 := by decide +kernel
    have k' : (ONE : ℝ) ≤ cf loQ 0 := by exact_mod_cast k
    exact le_of_mul_le_mul_right (by linarith [qb'.1]) O
  have q0 : 0 < q := by linarith
  have wn : ∀ m, w m * ONE = cf dirN m := fun m => by rw [hw]; unfold sq; rw [div_mul_cancel₀ _ O.ne']
  have sp : ∀ m, 0 ≤ s m := fun m => by
    have : (0 : ℝ) ≤ cf d.lo m := Nat.cast_nonneg _
    exact nonneg_of_mul_nonneg_left (this.trans (slo m)) O
  have xp : ∀ m, 0 ≤ x m := fun m => nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (xb m).1) O
  let c : ℕ → ℝ := fun m => 2 * x m - 2 * x 0 * s m - growN / 2 ^ 100 * w m
  have eD : Frame.D κ H H w - (growN / 2 ^ 100 / q) • w = (1 / q) • c := by
    have s2 : Q κ (H + H) w = Q κ H w + Q κ H w := Q_add_left h0 hσ (hs h0 h) (sq_good limN) (sq_good limN) (sq_good dirN)
    funext m
    have s2m := congrFun s2 m; have s20 := congrFun s2 0
    simp only [Pi.add_apply] at s2m s20
    simp only [Frame.D, Frame.T, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]
    rw [s2m, s20, ← hx, ← hs', ← hq]; field_simp; ring
  have gx : Gd (pw σ) x := (Q_main h0 hσ (hs h0 h) (sq_good limN) (sq_good dirN)).2.1
  have gc : Gd (pw σ) c := by
    have : c = (2 : ℝ) • x - (2 * x 0) • s - (growN / 2 ^ 100 : ℝ) • w := by
      funext m; simp only [c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [this]; exact ((gx.smul _).sub (pw_pos hσ) (gs.smul _)).sub (pw_pos hσ) ((sq_good dirN).smul _)
  have gt := Gd_mono (pw_pos hσ) (tl_abs 37 c) gc
  have gh := Gd_mono (pw_pos hσ) (hd_abs 37 c) gc
  -- the first 37 entries
  have sub : ∀ a b : ℕ, (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := fun a b => by
    have : a ≤ (a - b) + b := by omega
    have : (a : ℝ) ≤ ((a - b : ℕ) : ℝ) + b := by exact_mod_cast this
    linarith
  have row : ∀ m < 37, |c m| * (ONE * 2 ^ 100) ≤ rowD d m := by
    intro m hm
    have a1 : ((cf loX 0 * cf d.lo m / ONE : ℕ) : ℝ) ≤ x 0 * s m * ONE := by
      refine Nat.cast_div_le.trans ?_
      push_cast; rw [div_le_iff₀ O]
      calc _ ≤ (x 0 * ONE) * (s m * ONE) := mul_le_mul (xb 0).1 (slo m) (Nat.cast_nonneg _) (mul_nonneg (xp 0) O.le)
        _ = _ := by ring
    have a2 : x 0 * s m * ONE ≤ ((cf hiX 0 * cf d.hi m / ONE + 1 : ℕ) : ℝ) := by
      refine le_trans ?_ (div_up _ _ one_pos)
      push_cast; rw [le_div_iff₀ O]
      calc _ = (x 0 * ONE) * (s m * ONE) := by ring
        _ ≤ _ := mul_le_mul (xb 0).2 (shi m hm) (mul_nonneg (sp m) O.le) (Nat.cast_nonneg _)
    have p : (0 : ℝ) < ONE * 2 ^ 100 := by positivity
    rw [show |c m| * (ONE * 2 ^ 100) = |c m| * |(ONE * 2 ^ 100 : ℝ)| by rw [abs_of_pos p], ← abs_mul]
    have ec : c m * (ONE * 2 ^ 100) = 2 ^ 101 * (x m * ONE) - 2 ^ 101 * (x 0 * s m * ONE) - growN * (w m * ONE) := by
      simp only [c]; ring
    rw [ec, wn]
    have b1 := (xb m).1; have b2 := (xb m).2
    have k : (0 : ℝ) ≤ 2 ^ 101 := by positivity
    have m1 := mul_le_mul_of_nonneg_left b1 k
    have m2 := mul_le_mul_of_nonneg_left b2 k
    have m3 := mul_le_mul_of_nonneg_left a1 k
    have m4 := mul_le_mul_of_nonneg_left a2 k
    unfold rowD; rw [Nat.cast_max]
    refine abs_le'.2 ⟨le_max_of_le_left (le_trans ?_ (sub _ _)), le_max_of_le_right (le_trans ?_ (sub _ _))⟩
    · rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
      simp only [Nat.cast_pow, Nat.cast_ofNat]; linarith
    · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
      simp only [Nat.cast_pow, Nat.cast_ofNat]; linarith
  have P5 : (0 : ℝ) < 100 * ONE * (ONE * 2 ^ 100) := by positivity
  have head : nr uu (hd 37 c) ≤ 0.000000000000001 := by
    refine (size_fin (n := 37) (r := fun m => wtN m * cf tW m * rowD d m) (c := 100 * ONE * (ONE * 2 ^ 100)) uu_pos
      (fun m hm => by unfold hd; rw [if_neg (by omega)]) P5 (fun m hm => ?_) ?_).2
    · have e1 : hd 37 c m = c m := by unfold hd; rw [if_pos hm]
      rw [e1]
      calc _ = uu m * (100 * ONE) * (|c m| * (ONE * 2 ^ 100)) := by ring
        _ ≤ _ := by
          push_cast
          exact mul_le_mul (uu_up (by omega)) (row m hm) (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    · have k : (sumN 37 (fun m => wtN m * cf tW m * rowD d m) : ℝ) * 1000000000000000 ≤ 100 * ONE ^ 2 * 2 ^ 100 := by
        exact_mod_cast dir_head
      clear row xb qb' slo shi sT gt gh gc
      linarith
  -- the rest
  have tail : nr (pw σ) (tl 37 c) ≤ 0.000000000000012 := by
    let y : ℕ → ℝ := (2 : ℝ) • tl 37 x + (2 * x 0) • tl 37 s
    have g1 := Gd_mono (pw_pos hσ) (tl_abs 37 x) gx
    have g2 := Gd_mono (pw_pos hσ) (tl_abs 37 s) gs
    have gy : Gd (pw σ) y := (g1.smul _).add (pw_pos hσ) (g2.smul _)
    have le1 : nr (pw σ) (tl 37 c) ≤ nr (pw σ) y := by
      refine nr_mono (pw_pos hσ) (fun m => ?_) gy
      change |tl 37 c m| ≤ |2 * tl 37 x m + 2 * x 0 * tl 37 s m|
      unfold tl; split_ifs with hm
      · simp
      · have w0 : w m = 0 := by rw [hw]; unfold sq; rw [cf_big (by rw [dir_len]; omega)]; simp
        simp only [c]; rw [w0, mul_zero, sub_zero]
        have p1 : 0 ≤ 2 * x m := by have := xp m; positivity
        have p2 : 0 ≤ 2 * x 0 * s m := mul_nonneg (by have := xp 0; positivity) (sp m)
        rw [abs_of_nonneg (add_nonneg p1 p2)]
        exact abs_le.2 ⟨by linarith, by linarith⟩
    have le2 := nr_add_le (pw_pos hσ) (g1.smul 2) (g2.smul (2 * x 0))
    rw [nr_smul, nr_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (by have := xp 0; positivity : 0 ≤ 2 * x 0)] at le2
    have t1 : nr (pw σ) (tl 37 x) ≤ 0.000000000000005 := by
      refine (size_fin (n := 73) (r := fun m => if m < 37 then 0 else cf tW m * cf hiX m) (c := ONE * ONE) (pw_pos hσ)
        (fun m hm => ?_) (mul_pos O O) (fun m hm => ?_) ?_).2
      · unfold tl; rw [if_neg (by omega)]
        have := (xb m).2; rw [cf_big (by rw [hiX_len]; exact hm)] at this
        have hx0 := xp m
        by_contra hne
        have : 0 < x m * ONE := mul_pos (lt_of_le_of_ne hx0 (Ne.symm hne)) O
        simp at *; linarith
      · unfold tl; split_ifs with hl
        · simp
        · rw [abs_of_nonneg (xp m)]; push_cast
          calc pw σ m * x m * (ONE * ONE) = (pw σ m * ONE) * (x m * ONE) := by ring
            _ ≤ _ := mul_le_mul (w_up (by omega)) (xb m).2 (mul_nonneg (xp m) O.le) (Nat.cast_nonneg _)
      · have k : (sumN 73 (fun m => if m < 37 then 0 else cf tW m * cf hiX m) : ℝ) * 1000000000000000 ≤ 5 * ONE ^ 2 := by
          exact_mod_cast dir_tail1
        linarith
    have t2 : x 0 * nr (pw σ) (tl 37 s) ≤ 0.000000000000001 := by
      refine le_of_mul_le_mul_right ?_ (mul_pos O O)
      have k : (cf hiX 0 : ℝ) * d.T * 1000000000000000 ≤ ONE ^ 2 := by exact_mod_cast dir_tail2
      calc x 0 * nr (pw σ) (tl 37 s) * (ONE * ONE) = (x 0 * ONE) * (nr (pw σ) (tl 37 s) * ONE) := by ring
        _ ≤ cf hiX 0 * d.T := mul_le_mul (xb 0).2 sT (mul_nonneg (nr_nonneg (pw_pos hσ)) O.le) (Nat.cast_nonneg _)
        _ ≤ _ := by linarith
    linarith
  have nc : nr uu c ≤ 0.00000000000005 := by
    have a1 := nr_add_le uu_pos ((frame h0 h).good_u gh) ((frame h0 h).good_u gt)
    change nr uu (hd 37 c + tl 37 c) ≤ nr uu (hd 37 c) + nr uu (tl 37 c) at a1
    rw [hd_tl] at a1
    have a2 : nr uu (tl 37 c) ≤ 396 / 100 * nr (pw σ) (tl 37 c) := (frame h0 h).nr_u_le gt
    norm_num at a2 head tail ⊢; linarith
  refine ⟨growN / 2 ^ 100 / q, ?_, ?_, ?_⟩
  · have k : (1427172478177 : ℝ) * (2 ^ 100 * cf hiQ 0) ≤ growN * ONE * 1000000000000 := by exact_mod_cast grow_bounds.1
    rw [div_div, le_div_iff₀ (by positivity)]
    have := qb'.2
    refine le_of_mul_le_mul_right ?_ O
    linarith
  · have k : (growN : ℝ) * ONE * 1000000000000 ≤ 1427172478178 * (2 ^ 100 * cf loQ 0) := by exact_mod_cast grow_bounds.2
    rw [div_div, div_le_iff₀ (by positivity)]
    have := qb'.1
    refine le_of_mul_le_mul_right ?_ O
    linarith
  · rw [eD, nr_smul, abs_of_pos (by positivity)]
    have : 1 / q ≤ 1 := by rw [div_le_one q0]; exact q1
    calc _ ≤ 1 * nr uu c := mul_le_mul_of_nonneg_right this (nr_nonneg uu_pos)
      _ ≤ _ := by rw [one_mul]; exact nc

omit h0 h in
theorem qb_num : (qb : ℝ) = 2097152 / 1578861 := qb_eq

theorem KD_le : Frame.KD (frame h0 h) ≤ 132 := by
  change 1 / (qb - 0.0005094) * (1 + (3.0438 + 0.003262) + 2 * (3.0438 + 0.00045663)
      * (((|lam| + 0.0111) * 0.1197 + 0.000805 * (396 / 100 + 0.1197 * 26.266)) * 14.157
        + (0.97808 * (396 / 100 + 0.1197 * 26.266) + 0.6605 * 0.1197)))
    + 1 / (qb - 0.0005094) * (1 / (qb - 0.0005094)) * (2 * (3.0438 + 0.00045663))
      * (2 * (3.0438 + 0.00045663) * (1 + (3.0438 + 0.003262))) ≤ 132
  rw [qb_num, lam_eq, abs_of_pos (by norm_num)]; norm_num

/-- **The growth factor at the common limit**, to ten digits. -/
theorem growth_factor {g vs : ℕ → ℝ} {l : ℝ} (ig : (frame h0 h).In g) (hg : step κ g = g)
    (dvs : (frame h0 h).Dir 2 vs) (ev : Frame.D κ g g vs = l • vs) : 1.42717247811 < l ∧ l < 1.42717247824 := by
  have O := O
  have iH := reg_in h0 h lim_reg
  have near := limit_near h0 h ig hg
  obtain ⟨l', a1, a2, res⟩ := dir_near h0 h
  set H := sq limN with hH
  set w := sq dirN with hw
  have gw : Gd (pw σ) w := sq_good dirN
  have w0 : w 0 = 0 := by
    have k : cf dirN 0 = 0 := by decide +kernel
    rw [hw]; unfold sq; rw [k]; simp
  have wsize : nr (pw σ) w ≤ 14.16 := by
    refine (size_fin (n := 37) (r := fun m => cf tW m * cf dirN m) (c := ONE * ONE) (pw_pos hσ)
      (fun m hm => by rw [hw]; unfold sq; rw [cf_big (by rw [dir_len]; exact hm)]; simp) (mul_pos O O)
      (fun m hm => ?_) ?_).2
    · have e : |w m| * ONE = cf dirN m := by
        rw [abs_of_nonneg (sq_nonneg dirN m)]; unfold sq; rw [div_mul_cancel₀ _ O.ne']
      push_cast
      calc _ = (pw σ m * ONE) * (|w m| * ONE) := by ring
        _ ≤ _ := by rw [e]; exact mul_le_mul_of_nonneg_right (w_up (by omega)) (Nat.cast_nonneg _)
    · have k : (sumN 37 (fun m => cf tW m * cf dirN m) : ℝ) * 100 ≤ 1416 * ONE ^ 2 := by exact_mod_cast dir_size
      linarith
  set θ := (frame h0 h).L w with hθ
  have θb : 0.999999 ≤ θ ∧ θ ≤ 1.000001 := by
    have e : θ * ONE ^ 2 = dot ellN dirN := ell_sum dirN
    have k1 : (dot ellN dirN : ℝ) * 1000000 ≤ 1000001 * ONE ^ 2 := by exact_mod_cast dir_ell.1
    have k2 : (999999 : ℝ) * ONE ^ 2 ≤ dot ellN dirN * 1000000 := by exact_mod_cast dir_ell.2
    have P := P1
    constructor <;> refine le_of_mul_le_mul_right ?_ P <;> linarith
  -- the error of the eigen-equation at the common limit
  let ρ := Frame.D κ g g w - l' • w
  have gD := Frame.D_good ig ig gw
  have gDH := Frame.D_good iH iH gw
  have gρ : Gd (pw σ) ρ := gD.sub (pw_pos hσ) (gw.smul _)
  have ρ_le : nr (pw σ) ρ ≤ 0.00000000045 := by
    have t := Frame.D_near iH iH ig gw
    change nr (pw σ) (Frame.D κ H H w - Frame.D κ g g w)
      ≤ Frame.KD (frame h0 h) * (nr (pw σ) (H - g) + nr (pw σ) (H - g)) * nr (pw σ) w at t
    have k := KD_le h0 h
    have n0 : 0 ≤ nr (pw σ) (H - g) := nr_nonneg (pw_pos hσ)
    have n1 : 0 ≤ nr (pw σ) w := nr_nonneg (pw_pos hσ)
    have t2 : Frame.KD (frame h0 h) * (nr (pw σ) (H - g) + nr (pw σ) (H - g)) * nr (pw σ) w
        ≤ 132 * (0.00000000000012 + 0.00000000000012) * 14.16 := by
      refine mul_le_mul (mul_le_mul k (add_le_add near near) (by positivity) (by norm_num)) wsize n1 (by norm_num)
    have e : ρ = (Frame.D κ H H w - l' • w) - (Frame.D κ H H w - Frame.D κ g g w) := by simp only [ρ]; abel
    have g1 := gDH.sub (pw_pos hσ) (gw.smul l')
    have t3 := nr_sub_le (pw_pos hσ) g1 (gDH.sub (pw_pos hσ) gD)
    rw [← e] at t3
    have t4 : nr (pw σ) (Frame.D κ H H w - l' • w) ≤ nr uu (Frame.D κ H H w - l' • w) := (frame h0 h).nr_le_u g1
    norm_num at t t2 res ⊢; linarith
  have Lρ : |(frame h0 h).L ρ| ≤ 0.0000000000539 := by
    have t : |(frame h0 h).L ρ| ≤ 0.1197 * nr (pw σ) ρ := (frame h0 h).hLs _ gρ
    norm_num at t ρ_le ⊢; linarith
  have Pρ : nr uu ((frame h0 h).P ρ) ≤ 0.0000000032 := by
    have kp : Frame.KP (frame h0 h) = 396 / 100 + 0.1197 * 26.266 := rfl
    have p := Frame.P_le (F := frame h0 h) gρ
    rw [kp] at p
    change nr uu ((frame h0 h).P ρ) ≤ (396 / 100 + 0.1197 * 26.266) * nr (pw σ) ρ at p
    norm_num at p ρ_le ⊢; linarith
  -- the difference of the two directions
  obtain ⟨gvs, vs0, Lvs, Pvs⟩ := dvs
  let δ := w - θ • vs
  have gδ : Gd (pw σ) δ := gw.sub (pw_pos hσ) (gvs.smul _)
  have δ0 : δ 0 = 0 := by change w 0 - θ * vs 0 = 0; rw [w0, vs0]; ring
  have Lδ : (frame h0 h).L δ = 0 := by simp only [δ]; rw [Frame.L_sub, Frame.L_smul, Lvs, ← hθ]; ring
  have eD : Frame.D κ g g δ = l' • δ + (θ * (l' - l)) • vs + ρ := by
    simp only [δ]; rw [Frame.D_sub ig ig gw (gvs.smul _), Frame.D_smul, ev]
    funext m; simp only [ρ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨m1, m2⟩ := Frame.D_main ig ig gδ δ0
  rw [Lδ, abs_zero, mul_zero, mul_zero, sub_zero, zero_add] at m1
  rw [Lδ, abs_zero, mul_zero, add_zero] at m2
  set Y := nr uu ((frame h0 h).P δ) with hY
  change |(frame h0 h).L (Frame.D κ g g δ)| ≤ 0.000805 * Y at m1
  change nr uu ((frame h0 h).P (Frame.D κ g g δ)) ≤ 0.97808 * Y at m2
  have Y0 : 0 ≤ Y := nr_nonneg uu_pos
  set z := |θ * (l' - l)| with hz
  have z1 : z ≤ 0.000805 * Y + 0.0000000000539 := by
    have e : (frame h0 h).L (Frame.D κ g g δ) = θ * (l' - l) + (frame h0 h).L ρ := by
      rw [eD, Frame.L_add, Frame.L_add, Frame.L_smul, Frame.L_smul, Lδ, Lvs]; ring
    have t := abs_sub ((frame h0 h).L (Frame.D κ g g δ)) ((frame h0 h).L ρ)
    rw [e, add_sub_cancel_right, ← e] at t; linarith
  have z2 : l' * Y ≤ 0.97808 * Y + z * 2 + 0.0000000032 := by
    have e : l' • (frame h0 h).P δ = (frame h0 h).P (Frame.D κ g g δ) - ((θ * (l' - l)) • (frame h0 h).P vs + (frame h0 h).P ρ) := by
      rw [eD, Frame.P_add, Frame.P_add, Frame.P_smul, Frame.P_smul]; abel
    have g1 := (frame h0 h).good_u ((frame h0 h).good_P (Frame.D_good ig ig gδ))
    have g2 := (frame h0 h).good_u ((frame h0 h).good_P gvs)
    have g3 := (frame h0 h).good_u ((frame h0 h).good_P gρ)
    have t1 := nr_sub_le uu_pos g1 ((g2.smul (θ * (l' - l))).add uu_pos g3)
    have t2 := nr_add_le uu_pos (g2.smul (θ * (l' - l))) g3
    rw [nr_smul] at t2
    have t3 : nr uu (l' • (frame h0 h).P δ) = l' * Y := by rw [nr_smul, abs_of_pos (by linarith)]
    rw [← t3, e]
    have t4 : |θ * (l' - l)| * nr uu ((frame h0 h).P vs) ≤ z * 2 := mul_le_mul_of_nonneg_left Pvs (abs_nonneg _)
    exact t1.trans (by linarith)
  have z3 : 1.4271 * Y ≤ l' * Y := mul_le_mul_of_nonneg_right (by linarith) Y0
  have z4 : z ≤ 0.0000000000599 := by linarith
  have z5 : |l' - l| ≤ 0.00000000005991 := by
    have : z = θ * |l' - l| := by rw [hz, abs_mul, abs_of_pos (by linarith [θb.1])]
    have a0 := abs_nonneg (l' - l)
    nlinarith [θb.1]
  have := abs_le.1 z5
  constructor <;> linarith [this.1, this.2]

omit h0 h in
theorem big_low : 142717247824 ^ 102054 < 4 ^ 26185 * (100000000000 ^ 102054) := by decide +kernel
omit h0 h in
theorem big_high : 4 ^ 24323 * (100000000000 ^ 94797) < 142717247811 ^ 94797 := by decide +kernel

/-- **The exponent**, to nine digits. -/
theorem gamma_bounds {l : ℝ} (h1 : 1.42717247811 < l) (h2 : l < 1.42717247824) :
    1.299140729 < Real.log (1 / (2 * κ)) / Real.log l ∧ Real.log (1 / (2 * κ)) / Real.log l < 1.299140731 := by
  have l0 : 0 < l := by linarith
  have L : 0 < Real.log l := Real.log_pos (by linarith)
  have y0 : 0 < 1 / (2 * κ) := by positivity
  have y3 : 3 * Real.log (1 / (2 * κ)) = Real.log 4 := by
    have : (1 / (2 * κ)) ^ 3 = 4 := by
      rw [div_pow, mul_pow, h]; norm_num
    rw [← this, Real.log_pow]; norm_num
  constructor
  · rw [lt_div_iff₀ L]
    have b : (142717247824 / 100000000000 : ℝ) ^ 102054 < 4 ^ 26185 := by
      rw [div_pow, div_lt_iff₀ (by positivity)]; exact_mod_cast big_low
    have b2 := Real.log_lt_log (by positivity) b
    rw [Real.log_pow, Real.log_pow, ← y3] at b2
    have b3 : Real.log l < Real.log (142717247824 / 100000000000) := Real.log_lt_log l0 (by norm_num at h2 ⊢; linarith)
    push_cast at b2
    nlinarith
  · rw [div_lt_iff₀ L]
    have b : (4 : ℝ) ^ 24323 < (142717247811 / 100000000000 : ℝ) ^ 94797 := by
      rw [div_pow, lt_div_iff₀ (by positivity)]; exact_mod_cast big_high
    have b2 := Real.log_lt_log (by positivity) b
    rw [Real.log_pow, Real.log_pow, ← y3] at b2
    have b3 : Real.log (142717247811 / 100000000000) < Real.log l := Real.log_lt_log (by norm_num) (by norm_num at h1 ⊢; linarith)
    push_cast at b2
    nlinarith

end
end Dyson.Num

end

/-! ## 34. From doublings to powers -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson

/-! ### From the number of doublings to powers -/

theorem level_chi {l y : ℝ} (hl : 1 < l) (hy : 0 < y) (N : ℕ) :
    ((1 / l) ^ N : ℝ) ^ (-(Real.log y / Real.log l)) = y ^ N := by
  have l0 : 0 < l := by linarith
  have L : 0 < Real.log l := Real.log_pos hl
  rw [Real.rpow_def_of_pos (by positivity), Real.log_pow, one_div, Real.log_inv]
  rw [show (N : ℝ) * -Real.log l * -(Real.log y / Real.log l) = N * Real.log y by field_simp, Real.exp_nat_mul,
    Real.exp_log hy]

theorem level_m {l κ : ℝ} (hl : 1 < l) (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) (N : ℕ) :
    (((1 / l) ^ N : ℝ) ^ (Real.log (1 / (2 * κ)) / Real.log l / 4)) ^ 2 = (1 / (4 * κ)) ^ N := by
  have l0 : 0 < l := by linarith
  have L : 0 < Real.log l := Real.log_pos hl
  have e : 1 / (2 * κ) = (4 * κ) ^ 2 := by
    rw [div_eq_iff (by positivity)]; linear_combination (-32) * h
  rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_nat_mul, Real.log_pow, one_div, Real.log_inv, e, Real.log_pow]
  rw [show ((2 : ℕ) : ℝ) * ((N : ℝ) * -Real.log l * (((2 : ℕ) : ℝ) * Real.log (4 * κ) / Real.log l / 4))
    = N * -Real.log (4 * κ) by push_cast; field_simp; ring, ← Real.log_inv, Real.exp_nat_mul, Real.exp_log (by positivity),
    one_div]

namespace Num

section
variable {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32)


end
end Num
end Dyson

end

/-! ## 35. All claims about one magnet -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson

namespace Num

section
variable {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) (τ : Fin k ≃ Fin k)
  (ht : ∀ i, a (τ i) = -a i)

theorem per_atom (κ : ℝ) (β : ℝ) (n : ℕ) : mean κ a β n (fun x => (spin a n x / 2 ^ n) ^ 2)
    = mean κ a β n (fun x => spin a n x ^ 2) / 2 ^ n * (1 / 2) ^ n := by
  unfold mean
  have e : ∑ x : Conf (Fin k) n, Real.exp (β * bond κ a n x) * (spin a n x / 2 ^ n) ^ 2
      = (∑ x : Conf (Fin k) n, Real.exp (β * bond κ a n x) * spin a n x ^ 2) * ((1 / 2) ^ n * (1 / 2) ^ n) := by
    rw [sum_mul]; refine sum_congr rfl fun x _ => ?_
    rw [div_pow, one_div, inv_pow]; field_simp
  rw [e, one_div, inv_pow]; ring

theorem no_magnet {β χ : ℝ} (hχ : Susceptibility κ a β χ) : Magnetization κ a β 0 := by
  refine ⟨le_rfl, ?_⟩
  have t := hχ.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  rw [mul_zero] at t
  rw [zero_pow two_ne_zero]
  exact t.congr fun n => (per_atom a κ β n).symm

include h0 h hk ht in
/-- all claims about one magnet -/
theorem transition {W : ℕ → ℝ} (W1 : 0 < W 1) {γ βc : ℝ} (hβ : 0 < βc) (lim : HasLimit κ a βc W)
    (uniq : ∀ β > 0, HasLimit κ a β W → β = βc) (pl : PowerLaws κ a βc γ) : Transition κ a W γ βc := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have κu := κ_le h0 h
  have κl := κ_ge h0 h
  have mono : ∀ {β β' : ℝ}, 0 < β → β ≤ β' → ∀ n,
      mean κ a β n (fun x => spin a n x ^ 2) ≤ mean κ a β' n fun x => spin a n x ^ 2 := by
    intro β β' h1 h2 n
    simpa using mean_mono h0.le a τ ht h1.le h2 n 1
  have up : ∀ {β : ℝ}, 0 < β → Monotone fun n => mean κ a β n (fun x => spin a n x ^ 2) / 2 ^ n := by
    intro β hβ
    refine monotone_nat_of_le_succ fun n => ?_
    have := mean_sq_double a h0.le hβ.le n (κ := κ) (β := β)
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
    have bd : ∀ n, mean κ a β n (fun x => spin a n x ^ 2) / 2 ^ n ≤ χ := fun n =>
      (div_le_div_of_nonneg_right (mono b0 (by linarith) n) (by positivity)).trans
        ((up (by linarith : 0 < βc - t)).ge_of_tendsto hχ n)
    have s : Susceptibility κ a β (⨆ n, mean κ a β n (fun x => spin a n x ^ 2) / 2 ^ n) :=
      tendsto_atTop_ciSup (up b0) ⟨χ, by rintro _ ⟨n, rfl⟩; exact bd n⟩
    exact ⟨⟨_, s⟩, no_magnet a s⟩
  · -- critical
    have l1 := lim 1
    have e : ∀ n, mean κ a βc n (fun x => (βc * κ ^ n * spin a n x ^ 2) ^ 1)
        = βc * κ ^ n * mean κ a βc n fun x => spin a n x ^ 2 := by
      intro n; unfold mean; rw [← mul_div_assoc, mul_sum]; congr 1
      refine sum_congr rfl fun x _ => ?_; ring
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
    obtain ⟨M2, p, l2, -, -⟩ := cold_volume h0 h a τ ht b0 (m' := 0) le_rfl
    have le1 : M ^ 2 ≤ M2 := by
      refine le_of_tendsto_of_tendsto' hM l2 fun n => ?_
      rw [per_atom, per_atom]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mono (by linarith) (by linarith) n) (by positivity))
        (by positivity)
    have M2p : 0 < M2 := lt_of_lt_of_le (by positivity) le1
    exact ⟨Real.sqrt M2, Real.sqrt_pos.2 M2p, Real.sqrt_nonneg _, by rw [Real.sq_sqrt p]; exact l2⟩

/-- the first two mean values of the limit law -/
theorem limit_bounds {b : ℕ → ℕ → ℝ} (h3 : ∀ n, (frame h0 h).In (b n)) {w : ℕ → ℝ}
    (hw : ∀ l, Tendsto (fun n => b n l) atTop (𝓝 (w l))) :
    (0.35844 < w 1 ∧ w 1 < 0.35899) ∧ 0.160455 < w 2 ∧ w 2 < 0.160775 := by
  have near : ∀ l, |w l - bb l| ≤ 0.00045663 / σ ^ l := by
    intro l
    refine le_of_tendsto ((hw l).sub_const _).abs (Eventually.of_forall fun n => ?_)
    have g := (h3 n).sub_good
    have c1 := coord (pw_pos hσ) g l
    have c2 := (h3 n).near
    change nr (pw σ) (b n - bb) ≤ 0.00045663 at c2
    change pw σ l * |b n l - bb l| ≤ nr (pw σ) (b n - bb) at c1
    have s : 0 < σ ^ l := pow_pos (zero_lt_one.trans_le hσ) l
    rw [le_div_iff₀ s, mul_comm]
    exact c1.trans c2
  have B1 : 0.35871 < bb 1 ∧ bb 1 < 0.35872 := by
    have k1 : 35871 * ONE < cf bbN 1 * 100000 := by decide +kernel
    have k2 : cf bbN 1 * 100000 < 35872 * ONE := by decide +kernel
    have k1' : (35871 : ℝ) * ONE < cf bbN 1 * 100000 := by exact_mod_cast k1
    have k2' : (cf bbN 1 : ℝ) * 100000 < 35872 * ONE := by exact_mod_cast k2
    unfold bb; rw [lt_div_iff₀ O, div_lt_iff₀ O]; constructor <;> linarith
  have B2 : 0.16061 < bb 2 ∧ bb 2 < 0.16062 := by
    have k1 : 16061 * ONE < cf bbN 2 * 100000 := by decide +kernel
    have k2 : cf bbN 2 * 100000 < 16062 * ONE := by decide +kernel
    have k1' : (16061 : ℝ) * ONE < cf bbN 2 * 100000 := by exact_mod_cast k1
    have k2' : (cf bbN 2 : ℝ) * 100000 < 16062 * ONE := by exact_mod_cast k2
    unfold bb; rw [lt_div_iff₀ O, div_lt_iff₀ O]; constructor <;> linarith
  have n1 := abs_le.1 (near 1)
  have n2 := abs_le.1 (near 2)
  constructor
  · unfold σ at n1; norm_num at n1 B1 ⊢; constructor <;> linarith [n1.1, n1.2, B1.1, B1.2]
  · unfold σ at n2; norm_num at n2 B2 ⊢; constructor <;> linarith [n2.1, n2.2, B2.1, B2.2]

end
end Num

/-- The number `κ = 2 ^ (-5 / 3)` satisfies the assumptions of the theorems. -/
theorem kappa : (0 : ℝ) < 2 ^ (-(5 / 3) : ℝ) ∧ ((2 : ℝ) ^ (-(5 / 3) : ℝ)) ^ 3 = 1 / 32 := by
  refine ⟨by positivity, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    show (-(5 / 3) : ℝ) * ((3 : ℕ) : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

end Dyson

end

/-! ## 36. NEW. Any number of doublings before the region -/

section

/-! ### Number 8 for any number of doublings before the region

`magnet_from` and `power_laws_from` are the theorems `magnet` and `power_laws` of number 8 with `N₀` in place of 58. -/

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson.Num

variable {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32)

/-- a magnet that reaches the region and stays there has the common limit -/
theorem magnet_from {N₀ : ℕ} {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) (τ : Fin k ≃ Fin k) (ht : ∀ i, a (τ i) = -a i) {β : ℝ}
    (hβ : 0 < β) (hin : ∀ n, (frame h0 h).In (hh κ a β (N₀ + n))) {b : ℕ → ℕ → ℝ}
    (hb : ∀ n, (frame h0 h).In (b n)) (sb : ∀ n, b (n + 1) = step κ (b n)) {w : ℕ → ℝ}
    (hw : ∀ l, Tendsto (fun n => b n l) atTop (𝓝 (w l))) : HasLimit κ a β fun l => 2 ^ l * l ! * w l := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  intro l
  have t := limit_eq h0 h hb sb hin
    (fun n => hh_succ h0 hσ (hs h0 h) a τ ht hβ.le (N₀ + n)) (hw l)
  have t2 : Tendsto (fun n => hh κ a β (n + N₀) l) atTop (𝓝 (w l)) := by
    refine t.congr fun n => ?_; rw [add_comm]
  have t3 := ((tendsto_add_atTop_iff_nat (f := fun n => hh κ a β n l) N₀).1 t2).const_mul ((2 : ℝ) ^ l * l !)
  exact t3.congr fun n => (mean_eq κ a β n l).symm

section
include h0 h in
/-- **One magnet.** Every magnet whose critical point reaches the region after any number `N₀` of doublings has the power laws with the exponent `γ` that belongs to
the growth factor `l` at the common limit. -/
theorem power_laws_from {N₀ : ℕ} {g vs : ℕ → ℝ} {l : ℝ} (ig : (frame h0 h).In g) (hg : step κ g = g)
    (dvs : (frame h0 h).Dir (rates h0 h).ρ vs) (ev : Frame.D κ g g vs = l • vs) (hl : (rates h0 h).μ ≤ l)
    {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) (τ : Fin k ≃ Fin k) (ht : ∀ i, a (τ i) = -a i) {βc : ℝ} (hβ : 0 < βc)
    (hin : ∀ n, (frame h0 h).In (hh κ a βc (N₀ + n))) :
    PowerLaws κ a βc (Real.log (1 / (2 * κ)) / Real.log l) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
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
      (fun n => hh_succ h0 hσ (hs h0 h) a τ ht hβ.le (N₀ + n)) (j₁ + n)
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
    scaling (rates h0 h) S a τ ht hβ hin' hη' dvs ev hl (M₀ + 60)
  obtain ⟨t₂, t₂0, t₂1, st⟩ := stay_in S a τ ht hβ hη' 0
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
    have ex := leave_warm h0 h a τ ht hβ hin' hcl (p.mono (min_le_right _ _) t₂1) rfl
      (fun lo hi p' => st lo hi p' 0 le_rfl) inn out (by omega) (qN N hN)
    obtain ⟨χ, l1', l2, l3⟩ := warm_volume h0 h a τ ht b2 ex
    refine ⟨χ, l1', ?_, ?_⟩
    · -- lower bound
      have i := (inn N le_rfl).1
      have f := first h0 h i
      have m := hh_one κ a (βc - t) (n₁ + N)
      have e := l3 (n₁ + N)
      have mm : mean κ a (βc - t) (n₁ + N) (fun x => spin a (n₁ + N) x ^ 2)
          = 2 * hh κ a (βc - t) (n₁ + N) 1 / ((βc - t) * κ ^ (n₁ + N)) := by
        rw [m, mul_comm, mul_div_assoc, div_self (by positivity), mul_one]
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
    have ex := leave_cold h0 h a τ ht hβ hin' hcl (p.mono (min_le_right _ _) t₂1) rfl
      (fun lo hi p' => st lo hi p' 0 le_rfl) inn out (by omega) (qN N hN)
    have sz : nr (pw σ) (hh κ a (βc + t) (n₁ + N)) ≤ 3.05 := by
      refine (Frame.In.size (F := frame h0 h) (inn N le_rfl).2).trans ?_
      change (3.0438 : ℝ) + 0.00045663 ≤ 3.05; norm_num
    obtain ⟨M2, M20, l1', l2', l3⟩ := cold_volume h0 h a τ ht b0 sz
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

/-- **The common limit and the common exponents**: every magnet that stays in the region from some level on has them. The magnet
with the spins 1 and -1 is one of these. -/
theorem reference : ∃ (W : ℕ → ℝ) (γ : ℝ), (0.716 < W 1 ∧ W 1 < 0.719 ∧ 2.49 * W 1 ^ 2 < W 2 ∧ W 2 < 2.51 * W 1 ^ 2)
    ∧ (1.299140729 < γ ∧ γ < 1.299140731)
    ∧ (∃ β, 1.17903017044625 < β ∧ β < 1.17903017044629 ∧ ∀ n, (frame h0 h).In (hh κ ![1, -1] β (58 + n)))
    ∧ ∀ {k : ℕ} (_ : 0 < k) (a : Fin k → ℝ) (τ : Fin k ≃ Fin k) (_ : ∀ i, a (τ i) = -a i) {β : ℝ} (_ : 0 < β) (N₀ : ℕ),
      (∀ n, (frame h0 h).In (hh κ a β (N₀ + n))) → Transition κ a W γ β := by
  have s0 : ∀ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i ^ 2 = ((1 : ℕ) : ℝ) := by intro i; fin_cases i <;> norm_num
  have t0 : ∀ i, (![1, -1] : Fin 2 → ℝ) (rev 2 i) = -(![1, -1] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> simp [rev]
  obtain ⟨β, h1, h2, h3⟩ := exists_critical h0 h (by norm_num) ![1, -1] (fun _ => 1) s0 t0 (by norm_num) (by norm_num)
    (by intro i _; norm_num) good_ising
  have p : 0 < β := lt_of_lt_of_le (by norm_num) h1
  set b : ℕ → ℕ → ℝ := fun n => hh κ ![1, -1] β (58 + n) with hb
  have sb : ∀ n, b (n + 1) = step κ (b n) := fun n => hh_succ h0 hσ (hs h0 h) _ (rev 2) t0 p.le (58 + n)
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
  · intro k hk a τ ht β' hβ' N₀ hin
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have lim := magnet_from h0 h hk a τ ht hβ' hin h3 sb hw
    refine transition h0 h hk a τ ht W1 hβ' lim (fun β'' hβ'' lim' => ?_)
      (power_laws_from h0 h ig hg dvs ev hl hk a τ ht hβ' hin)
    exact unique_temperature h0.le a τ ht (w := 2 ^ 1 * 1 ! * w 1) (by simpa using w1p) hβ'' hβ' (lim' 1) (lim 1)

end Dyson.Num

end

/-! ## 37. NEW. Quotients that rise once and fall once: series -/

section

/-! ### Comparison of two magnets: quotients that rise once and fall once -/

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson.Ord

theorem cvx (p x y : ℝ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Real.exp (p * (θ * x + (1 - θ) * y)) ≤ θ * Real.exp (p * x) + (1 - θ) * Real.exp (p * y) := by
  have := convexOn_exp.2 (Set.mem_univ (p * x)) (Set.mem_univ (p * y)) h0 (by linarith : 0 ≤ 1 - θ) (by ring)
  simp only [smul_eq_mul] at this
  rwa [show p * (θ * x + (1 - θ) * y) = θ * (p * x) + (1 - θ) * (p * y) by ring]

/-- A sum of a falling and a rising exponential function that is at most one exactly between `a` and `b`. -/
theorem two_zeros {p q a b : ℝ} (hp : p < 0) (hq : 0 < q) (hab : a < b) : ∃ α γ : ℝ, 0 ≤ α ∧ 0 ≤ γ
    ∧ (∀ y, a ≤ y → y ≤ b → α * Real.exp (p * y) + γ * Real.exp (q * y) ≤ 1)
    ∧ (∀ y, y ≤ a ∨ b ≤ y → 1 ≤ α * Real.exp (p * y) + γ * Real.exp (q * y)) := by
  set E1 := Real.exp (p * a) with hE1
  set E2 := Real.exp (q * a) with hE2
  set F1 := Real.exp (p * b) with hF1
  set F2 := Real.exp (q * b) with hF2
  have e1 : 0 < E1 := Real.exp_pos _
  have e2 : 0 < E2 := Real.exp_pos _
  have f1 : 0 < F1 := Real.exp_pos _
  have f2 : 0 < F2 := Real.exp_pos _
  have h1 : F1 < E1 := Real.exp_lt_exp.2 (by nlinarith)
  have h2 : E2 < F2 := Real.exp_lt_exp.2 (by nlinarith)
  have D : 0 < E1 * F2 - F1 * E2 := by nlinarith
  refine ⟨(F2 - E2) / (E1 * F2 - F1 * E2), (E1 - F1) / (E1 * F2 - F1 * E2), div_nonneg (by linarith) D.le,
    div_nonneg (by linarith) D.le, ?_⟩
  set α := (F2 - E2) / (E1 * F2 - F1 * E2) with hα
  set γ := (E1 - F1) / (E1 * F2 - F1 * E2) with hγ
  have α0 : 0 ≤ α := div_nonneg (by linarith) D.le
  have γ0 : 0 ≤ γ := div_nonneg (by linarith) D.le
  have ha : α * E1 + γ * E2 = 1 := by
    have := D.ne'; rw [hα, hγ, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq this]; ring
  have hb : α * F1 + γ * F2 = 1 := by
    have := D.ne'; rw [hα, hγ, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq this]; ring
  have key : ∀ x y θ : ℝ, 0 ≤ θ → θ ≤ 1 → α * Real.exp (p * (θ * x + (1 - θ) * y)) + γ * Real.exp (q * (θ * x + (1 - θ) * y))
      ≤ θ * (α * Real.exp (p * x) + γ * Real.exp (q * x)) + (1 - θ) * (α * Real.exp (p * y) + γ * Real.exp (q * y)) := by
    intro x y θ h0 h1
    have t1 := mul_le_mul_of_nonneg_left (cvx p x y h0 h1) α0
    have t2 := mul_le_mul_of_nonneg_left (cvx q x y h0 h1) γ0
    linarith
  have ba : 0 < b - a := by linarith
  refine ⟨fun y y1 y2 => ?_, fun y hy => ?_⟩
  · have t := key a b ((b - y) / (b - a)) (div_nonneg (by linarith) ba.le) (by rw [div_le_one ba]; linarith)
    rw [show (b - y) / (b - a) * a + (1 - (b - y) / (b - a)) * b = y by field_simp; ring] at t
    rw [← hE1, ← hE2, ← hF1, ← hF2, ha, hb] at t
    linarith
  · rcases hy with hy | hy
    · have d : 0 < b - y := by linarith
      have t0 : 0 < (b - a) / (b - y) := div_pos ba d
      have t := key y b ((b - a) / (b - y)) t0.le (by rw [div_le_one d]; linarith)
      rw [show (b - a) / (b - y) * y + (1 - (b - a) / (b - y)) * b = a by field_simp; ring] at t
      rw [← hE1, ← hE2, ← hF1, ← hF2, ha, hb] at t
      by_contra! hc
      nlinarith
    · have d : 0 < y - a := by linarith
      have t0 : 0 < (b - a) / (y - a) := div_pos ba d
      have t := key y a ((b - a) / (y - a)) t0.le (by rw [div_le_one d]; linarith)
      rw [show (b - a) / (y - a) * y + (1 - (b - a) / (y - a)) * a = b by field_simp; ring] at t
      rw [← hE1, ← hE2, ← hF1, ← hF2, ha, hb] at t
      by_contra! hc
      nlinarith

/-- The same for any interval, bounded or not. -/
theorem signs {p q : ℝ} (hp : p < 0) (hq : 0 < q) (J : Set ℝ)
    (hJ : ∀ x ∈ J, ∀ z ∈ J, ∀ y, x < y → y < z → y ∈ J) (h2 : ∀ y ∈ J, ∃ y' ∈ J, y' ≠ y) :
    ∃ α γ : ℝ, 0 ≤ α ∧ 0 ≤ γ ∧ (∀ y ∈ J, α * Real.exp (p * y) + γ * Real.exp (q * y) ≤ 1)
      ∧ (∀ y ∉ J, 1 ≤ α * Real.exp (p * y) + γ * Real.exp (q * y)) := by
  rcases J.eq_empty_or_nonempty with rfl | hne
  · refine ⟨1, 1, zero_le_one, zero_le_one, fun y hy => absurd hy (Set.notMem_empty y), fun y _ => ?_⟩
    have e1 := Real.exp_pos (p * y); have e2 := Real.exp_pos (q * y)
    rcases le_total 0 y with h | h
    · have := Real.one_le_exp (mul_nonneg hq.le h); linarith
    · have := Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos hp.le h); linarith
  by_cases hb : BddBelow J <;> by_cases ha : BddAbove J
  · obtain ⟨y0, hy0⟩ := hne
    obtain ⟨y1, hy1, hne'⟩ := h2 y0 hy0
    have lt : sInf J < sSup J := by
      rcases lt_or_gt_of_ne hne' with h | h
      · exact (csInf_le hb hy1).trans_lt (h.trans_le (le_csSup ha hy0))
      · exact (csInf_le hb hy0).trans_lt (h.trans_le (le_csSup ha hy1))
    obtain ⟨α, γ, a0, g0, i1, i2⟩ := two_zeros hp hq lt
    refine ⟨α, γ, a0, g0, fun y hy => i1 y (csInf_le hb hy) (le_csSup ha hy), fun y hy => i2 y ?_⟩
    by_contra! hc
    obtain ⟨x, hx, hx'⟩ := exists_lt_of_csInf_lt ⟨y0, hy0⟩ hc.1
    obtain ⟨z, hz, hz'⟩ := exists_lt_of_lt_csSup ⟨y0, hy0⟩ hc.2
    exact hy (hJ x hx z hz y hx' hz')
  · refine ⟨Real.exp (-(p * sInf J)), 0, (Real.exp_pos _).le, le_rfl, fun y hy => ?_, fun y hy => ?_⟩
    · rw [zero_mul, add_zero, ← Real.exp_add, Real.exp_le_one_iff]
      have := csInf_le hb hy; nlinarith
    · rw [zero_mul, add_zero, ← Real.exp_add, Real.one_le_exp_iff]
      have : y ≤ sInf J := by
        by_contra! hc
        obtain ⟨x, hx, hx'⟩ := exists_lt_of_csInf_lt hne hc
        obtain ⟨z, hz, hz'⟩ := not_bddAbove_iff.1 ha y
        exact hy (hJ x hx z hz y hx' hz')
      nlinarith
  · refine ⟨0, Real.exp (-(q * sSup J)), le_rfl, (Real.exp_pos _).le, fun y hy => ?_, fun y hy => ?_⟩
    · rw [zero_mul, zero_add, ← Real.exp_add, Real.exp_le_one_iff]
      have := le_csSup ha hy; nlinarith
    · rw [zero_mul, zero_add, ← Real.exp_add, Real.one_le_exp_iff]
      have : sSup J ≤ y := by
        by_contra! hc
        obtain ⟨z, hz, hz'⟩ := exists_lt_of_lt_csSup hne hc
        obtain ⟨x, hx, hx'⟩ := not_bddBelow_iff.1 hb y
        exact hy (hJ x hx z hz y hx' hz')
      nlinarith
  · refine ⟨0, 0, le_rfl, le_rfl, fun y _ => by simp, fun y hy => ?_⟩
    obtain ⟨z, hz, hz'⟩ := not_bddAbove_iff.1 ha y
    obtain ⟨x, hx, hx'⟩ := not_bddBelow_iff.1 hb y
    exact absurd (hJ x hx z hz y hx' hz') hy

/-- The quotient `A / B` of two sequences rises first and falls then (each part may be missing). -/
def Hump (A B : ℕ → ℝ) : Prop :=
  ∀ ⦃i j k : ℕ⦄, i < j → j < k → ∀ C, C * B i ≤ A i → C * B k ≤ A k → C * B j ≤ A j

/-- The same for functions of a positive variable. -/
def HumpOn (A B : ℝ → ℝ) : Prop :=
  ∀ ⦃x y z : ℝ⦄, 0 < x → x < y → y < z → ∀ C, C * B x ≤ A x → C * B z ≤ A z → C * B y ≤ A y

/-- The quotient `A / B` never falls. -/
def Rise (A B : ℕ → ℝ) : Prop := ∀ ⦃i j : ℕ⦄, i ≤ j → A i * B j ≤ A j * B i

/-- The same for functions of a positive variable. -/
def RiseOn (A B : ℝ → ℝ) : Prop := ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → A x * B y ≤ A y * B x

theorem pow_eq_exp {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (l : ℕ) :
    Real.exp (2 * Real.log (x / y) * l) * y ^ (2 * l) = x ^ (2 * l) := by
  have e : Real.exp (2 * Real.log (x / y) * l) = (x / y) ^ (2 * l) := by
    rw [show 2 * Real.log (x / y) * l = ((2 * l : ℕ) : ℝ) * Real.log (x / y) by push_cast; ring, Real.exp_nat_mul,
      Real.exp_log (div_pos hx hy)]
  rw [e, div_pow, div_mul_cancel₀ _ (pow_pos hy _).ne']

/-- From the coefficients of two power series to the functions. -/
theorem Hump.series {A B : ℕ → ℝ} (h : Hump A B) {w : ℕ → ℝ} (hw : ∀ l, 0 ≤ w l) {FA FB : ℝ → ℝ}
    (hA : ∀ t, 0 < t → HasSum (fun l => w l * t ^ (2 * l) * A l) (FA t))
    (hB : ∀ t, 0 < t → HasSum (fun l => w l * t ^ (2 * l) * B l) (FB t)) : HumpOn FA FB := by
  intro x y z x0 xy yz C h1 h3
  have y0 := x0.trans xy; have z0 := y0.trans yz
  have hp : 2 * Real.log (x / y) < 0 := by
    have := Real.log_neg (div_pos x0 y0) ((div_lt_one y0).2 xy); linarith
  have hq : 0 < 2 * Real.log (z / y) := by
    have := Real.log_pos ((one_lt_div y0).2 yz); linarith
  obtain ⟨α, γ, a0, g0, i1, i2⟩ := signs hp hq {r : ℝ | 0 ≤ r ∧ C * B ⌊r⌋₊ ≤ A ⌊r⌋₊}
    (fun r1 h1 r3 h3 r2 h12 h23 => by
      have r20 : 0 ≤ r2 := h1.1.trans h12.le
      refine ⟨r20, ?_⟩
      have f1 : ⌊r1⌋₊ ≤ ⌊r2⌋₊ := Nat.floor_mono h12.le
      have f2 : ⌊r2⌋₊ ≤ ⌊r3⌋₊ := Nat.floor_mono h23.le
      rcases f1.eq_or_lt with e | f1
      · rw [← e]; exact h1.2
      rcases f2.eq_or_lt with e | f2
      · rw [e]; exact h3.2
      exact h f1 f2 C h1.2 h3.2)
    (fun r hr => by
      by_cases e : r = ⌊r⌋₊
      · refine ⟨⌊r⌋₊ + 1 / 2, ⟨by positivity, ?_⟩, by rw [e]; simp⟩
        have : ⌊(⌊r⌋₊ : ℝ) + 1 / 2⌋₊ = ⌊r⌋₊ := by
          rw [Nat.floor_eq_iff (by positivity)]; constructor <;> linarith
        rw [this]; exact hr.2
      · refine ⟨⌊r⌋₊, ⟨by positivity, ?_⟩, fun h => e h.symm⟩
        rw [Nat.floor_natCast]; exact hr.2)
  have H := (((hA x x0).sub ((hB x x0).mul_left C)).mul_left α).add (((hA z z0).sub ((hB z z0).mul_left C)).mul_left γ)
  have H2 := (hA y y0).sub ((hB y y0).mul_left C)
  have le := hasSum_le (fun l => ?_) H H2
  · have t1 : 0 ≤ α * (FA x - C * FB x) := mul_nonneg a0 (by linarith)
    have t2 : 0 ≤ γ * (FA z - C * FB z) := mul_nonneg g0 (by linarith)
    linarith
  · have e1 := pow_eq_exp x0 y0 l; have e3 := pow_eq_exp z0 y0 l
    have py : 0 ≤ w l * y ^ (2 * l) := mul_nonneg (hw l) (by positivity)
    have key : 0 ≤ (1 - (α * Real.exp (2 * Real.log (x / y) * l) + γ * Real.exp (2 * Real.log (z / y) * l)))
        * (A l - C * B l) := by
      by_cases hl : C * B l ≤ A l
      · have := i1 (l : ℝ) ⟨Nat.cast_nonneg _, by rw [Nat.floor_natCast]; exact hl⟩
        exact mul_nonneg (by linarith) (by linarith)
      · have := i2 (l : ℝ) (fun hh => hl (by have := hh.2; rwa [Nat.floor_natCast] at this))
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have := mul_nonneg py key
    rw [← e1, ← e3]; nlinarith

/-- The same for quotients that never fall. -/
theorem Rise.series {A B : ℕ → ℝ} (h : Rise A B) (hB0 : ∀ l, 0 < B l) {w : ℕ → ℝ} (hw : ∀ l, 0 ≤ w l) {FA FB : ℝ → ℝ}
    (FB0 : ∀ t, 0 < t → 0 < FB t)
    (hA : ∀ t, 0 < t → HasSum (fun l => w l * t ^ (2 * l) * A l) (FA t))
    (hB : ∀ t, 0 < t → HasSum (fun l => w l * t ^ (2 * l) * B l) (FB t)) : RiseOn FA FB := by
  intro x y x0 xy
  have y0 := x0.trans_le xy
  have bx := FB0 x x0; have by' := FB0 y y0
  by_contra! hc
  -- a level between the two quotients
  obtain ⟨C, c1, c2⟩ : ∃ C, FA y < C * FB y ∧ C * FB x < FA x := by
    have lt : FA y / FB y < FA x / FB x := by rw [div_lt_div_iff₀ by' bx]; linarith
    obtain ⟨C, c1, c2⟩ := exists_between lt
    exact ⟨C, (div_lt_iff₀ by').1 c1, (lt_div_iff₀ bx).1 c2⟩
  have Hx := (hA x x0).sub ((hB x x0).mul_left C)
  have Hy := (hA y y0).sub ((hB y y0).mul_left C)
  have ex : ∃ l, C * B l < A l := by
    by_contra! hall
    have := hasSum_le (g := fun _ => (0 : ℝ)) (fun l => ?_) Hx hasSum_zero
    · linarith
    · have p : 0 ≤ w l * x ^ (2 * l) := mul_nonneg (hw l) (by positivity)
      have := mul_nonneg p (sub_nonneg.2 (hall l))
      nlinarith
  classical
  set m := Nat.find ex with hm
  have hs : C * B m < A m := Nat.find_spec ex
  have up : ∀ l, m ≤ l → C * B l ≤ A l := by
    intro l hl
    have h1 := h hl
    have b0 := hB0 m; have b1 := hB0 l
    by_contra! hc2
    have t1 := mul_lt_mul_of_pos_right hs b1
    have t2 := mul_lt_mul_of_pos_right hc2 b0
    nlinarith
  have dn : ∀ l, l < m → A l ≤ C * B l := fun l hl => not_lt.1 (Nat.find_min ex hl)
  have r1 : 1 ≤ y / x := (one_le_div x0).2 xy
  have le := hasSum_le (fun l => ?_) (Hx.mul_left ((y / x) ^ (2 * m))) Hy
  · have t : 0 < (y / x) ^ (2 * m) * (FA x - C * FB x) := mul_pos (by positivity) (by linarith)
    linarith
  · have e : y ^ (2 * l) = (y / x) ^ (2 * l) * x ^ (2 * l) := by
      rw [div_pow, div_mul_cancel₀ _ (pow_pos x0 _).ne']
    have p : 0 ≤ w l * x ^ (2 * l) := mul_nonneg (hw l) (by positivity)
    have key : 0 ≤ ((y / x) ^ (2 * l) - (y / x) ^ (2 * m)) * (A l - C * B l) := by
      rcases lt_or_ge l m with hl | hl
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (pow_le_pow_right₀ r1 (by omega)))
          (sub_nonpos.2 (dn l hl))
      · exact mul_nonneg (sub_nonneg.2 (pow_le_pow_right₀ r1 (by omega))) (sub_nonneg.2 (up l hl))
    have := mul_nonneg p key
    rw [e]; nlinarith

end Dyson.Ord

end

/-! ## 38. NEW. Quotients that rise once and fall once: Gaussian integrals -/

section

/-! ### Quotients that rise once and fall once, and integrals -/

open Finset Filter Topology MeasureTheory
open scoped BigOperators Nat

namespace Dyson.Ord

/-- a positive even density with all exponential moments -/
structure Dens (A : ℝ → ℝ) : Prop where
  cont : Continuous A
  pos : ∀ v, 0 < A v
  even : ∀ v, A |v| = A v
  int : ∀ t, Integrable fun v => Real.cosh (t * v) * A v

/-- the even moments -/
noncomputable def mo (A : ℝ → ℝ) (l : ℕ) : ℝ := ∫ v, v ^ (2 * l) * A v

theorem Dens.int_mo {A : ℝ → ℝ} (h : Dens A) (l : ℕ) : Integrable fun v => v ^ (2 * l) * A v := by
  refine Integrable.mono' ((h.int 1).const_mul ((2 * l)! : ℝ))
    (((continuous_id.pow (2 * l)).mul h.cont).aestronglyMeasurable) (Eventually.of_forall fun v => ?_)
  have p : 0 ≤ v ^ (2 * l) := by rw [pow_mul]; positivity
  have t : v ^ (2 * l) / (2 * l)! ≤ Real.cosh v :=
    le_hasSum (Real.hasSum_cosh v) l fun j _ => by rw [pow_mul]; positivity
  have a0 := (h.pos v).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg p a0), one_mul]
  rw [div_le_iff₀ (by positivity)] at t
  calc _ ≤ Real.cosh v * (2 * l)! * A v := mul_le_mul_of_nonneg_right t a0
    _ = _ := by ring

theorem Dens.mo_pos {A : ℝ → ℝ} (h : Dens A) (l : ℕ) : 0 < mo A l := by
  unfold mo
  rw [integral_pos_iff_support_of_nonneg (fun v => mul_nonneg (by rw [pow_mul]; positivity) (h.pos v).le) (h.int_mo l)]
  refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ioi (0 : ℝ)) fun v hv => ?_)
  · rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top
  · have hv : 0 < v := hv
    exact (mul_pos (pow_pos hv _) (h.pos v)).ne'

/-- the exponential moments are power series with the even moments as coefficients -/
theorem Dens.series {A : ℝ → ℝ} (h : Dens A) (t : ℝ) :
    HasSum (fun l : ℕ => 1 / (2 * l)! * t ^ (2 * l) * mo A l) (∫ v, Real.cosh (t * v) * A v) := by
  have H := hasSum_integral_of_dominated_convergence (μ := volume)
    (F := fun (l : ℕ) (v : ℝ) => (t * v) ^ (2 * l) / (2 * l)! * A v) (f := fun v => Real.cosh (t * v) * A v)
    (fun l v => (t * v) ^ (2 * l) / (2 * l)! * A v)
    (fun l => ((((continuous_const.mul continuous_id).pow (2 * l)).div_const _).mul h.cont).aestronglyMeasurable)
    (fun l => Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg]
      exact mul_nonneg (by rw [pow_mul]; positivity) (h.pos v).le)
    (Eventually.of_forall fun v => ((Real.hasSum_cosh (t * v)).mul_right (A v)).summable)
    (by
      have e : (fun v => ∑' l : ℕ, (t * v) ^ (2 * l) / (2 * l)! * A v) = fun v => Real.cosh (t * v) * A v := by
        funext v; exact ((Real.hasSum_cosh (t * v)).mul_right (A v)).tsum_eq
      rw [e]; exact h.int t)
    (Eventually.of_forall fun v => (Real.hasSum_cosh (t * v)).mul_right (A v))
  refine H.congr_fun ?_ |> fun h => h
  intro l
  unfold mo
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  change 1 / ((2 * l)! : ℝ) * t ^ (2 * l) * (v ^ (2 * l) * A v) = (t * v) ^ (2 * l) / (2 * l)! * A v
  rw [mul_pow]; ring

theorem exp_log_pow {u : ℝ} (hu : 0 < u) (i j : ℕ) :
    Real.exp ((2 * i - 2 * j : ℝ) * Real.log u) * u ^ (2 * j) = u ^ (2 * i) := by
  have e : ∀ k : ℕ, u ^ (2 * k) = Real.exp (2 * k * Real.log u) := fun k => by
    rw [show (2 * k : ℝ) * Real.log u = ((2 * k : ℕ) : ℝ) * Real.log u by push_cast; ring, Real.exp_nat_mul, Real.exp_log hu]
  rw [e, e, ← Real.exp_add]; congr 1; ring

theorem ae_ne_zero : ∀ᵐ v : ℝ, v ≠ 0 := by
  rw [ae_iff]; simp

/-- From the densities to the moments. -/
theorem HumpOn.moments {A B : ℝ → ℝ} (a : Dens A) (b : Dens B) (h : HumpOn A B) : Hump (mo A) (mo B) := by
  intro i j k ij jk C h1 h3
  let J : Set ℝ := {y | C * B (Real.exp y) < A (Real.exp y)}
  have op : IsOpen J := isOpen_lt (continuous_const.mul (b.cont.comp Real.continuous_exp)) (a.cont.comp Real.continuous_exp)
  have hij : (i : ℝ) < j := by exact_mod_cast ij
  have hjk : (j : ℝ) < k := by exact_mod_cast jk
  obtain ⟨α, γ, a0, g0, i1, i2⟩ := signs (p := (2 * i - 2 * j : ℝ)) (q := (2 * k - 2 * j : ℝ)) (by linarith) (by linarith) J
    (fun x hx z hz y xy yz => by
      have hx : C * B (Real.exp x) < A (Real.exp x) := hx
      have hz : C * B (Real.exp z) < A (Real.exp z) := hz
      change C * B (Real.exp y) < A (Real.exp y)
      have bx := b.pos (Real.exp x); have bz := b.pos (Real.exp z); have by' := b.pos (Real.exp y)
      have c1 := (lt_div_iff₀ bx).2 hx; have c3 := (lt_div_iff₀ bz).2 hz
      have t := h (Real.exp_pos x) (Real.exp_lt_exp.2 xy) (Real.exp_lt_exp.2 yz)
        (min (A (Real.exp x) / B (Real.exp x)) (A (Real.exp z) / B (Real.exp z)))
        ((le_div_iff₀ bx).1 (min_le_left _ _)) ((le_div_iff₀ bz).1 (min_le_right _ _))
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (lt_min c1 c3) by') t)
    (fun y hy => by
      obtain ⟨ε, e0, he⟩ := Metric.isOpen_iff.1 op y hy
      refine ⟨y + ε / 2, he ?_, by linarith⟩
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
  have I : ∀ l, Integrable fun v => v ^ (2 * l) * A v - C * (v ^ (2 * l) * B v) := fun l =>
    (a.int_mo l).sub ((b.int_mo l).const_mul C)
  have E : ∀ l, ∫ v, (v ^ (2 * l) * A v - C * (v ^ (2 * l) * B v)) = mo A l - C * mo B l := fun l => by
    rw [integral_sub (a.int_mo l) ((b.int_mo l).const_mul C), integral_const_mul]; rfl
  have key : ∫ v, (α * (v ^ (2 * i) * A v - C * (v ^ (2 * i) * B v)) + γ * (v ^ (2 * k) * A v - C * (v ^ (2 * k) * B v)))
      ≤ ∫ v, (v ^ (2 * j) * A v - C * (v ^ (2 * j) * B v)) := by
    refine integral_mono_ae (((I i).const_mul α).add ((I k).const_mul γ)) (I j) ?_
    filter_upwards [ae_ne_zero] with v hv
    have hu : 0 < |v| := abs_pos.2 hv
    have pw : ∀ l : ℕ, v ^ (2 * l) = |v| ^ (2 * l) := fun l => by rw [pow_mul, pow_mul, sq_abs]
    have e1 := exp_log_pow hu i j; have e3 := exp_log_pow hu k j
    have p : 0 ≤ |v| ^ (2 * j) := by positivity
    rw [← a.even v, ← b.even v, pw i, pw j, pw k, ← e1, ← e3]
    set u := |v|
    have t : 0 ≤ (1 - (α * Real.exp ((2 * i - 2 * j : ℝ) * Real.log u) + γ * Real.exp ((2 * k - 2 * j : ℝ) * Real.log u)))
        * (A u - C * B u) := by
      have el := Real.exp_log hu
      by_cases hl : C * B u < A u
      · have := i1 (Real.log u) (by change C * B (Real.exp _) < A (Real.exp _); rw [el]; exact hl)
        exact mul_nonneg (by linarith) (by linarith)
      · have := i2 (Real.log u) (fun hh => hl (by change C * B (Real.exp _) < A (Real.exp _) at hh; rwa [el] at hh))
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have := mul_nonneg p t
    nlinarith
  rw [integral_add ((I i).const_mul α) ((I k).const_mul γ), integral_const_mul, integral_const_mul, E, E, E] at key
  have t1 : 0 ≤ α * (mo A i - C * mo B i) := mul_nonneg a0 (by linarith)
  have t3 : 0 ≤ γ * (mo A k - C * mo B k) := mul_nonneg g0 (by linarith)
  linarith

theorem RiseOn.moments {A B : ℝ → ℝ} (a : Dens A) (b : Dens B) (h : RiseOn A B) : Rise (mo A) (mo B) := by
  intro i j ij
  have bi := b.mo_pos i; have bj := b.mo_pos j
  by_contra! hc
  obtain ⟨C, c1, c2⟩ : ∃ C, mo A j < C * mo B j ∧ C * mo B i < mo A i := by
    have lt : mo A j / mo B j < mo A i / mo B i := by rw [div_lt_div_iff₀ bj bi]; linarith
    obtain ⟨C, c1, c2⟩ := exists_between lt
    exact ⟨C, (div_lt_iff₀ bj).1 c1, (lt_div_iff₀ bi).1 c2⟩
  have I : ∀ l, Integrable fun v => v ^ (2 * l) * A v - C * (v ^ (2 * l) * B v) := fun l =>
    (a.int_mo l).sub ((b.int_mo l).const_mul C)
  have E : ∀ l, ∫ v, (v ^ (2 * l) * A v - C * (v ^ (2 * l) * B v)) = mo A l - C * mo B l := fun l => by
    rw [integral_sub (a.int_mo l) ((b.int_mo l).const_mul C), integral_const_mul]; rfl
  let K : Set ℝ := {u | 0 < u ∧ C * B u < A u}
  have ne : K.Nonempty := by
    by_contra hK
    rw [Set.not_nonempty_iff_eq_empty] at hK
    have le : ∫ v, (v ^ (2 * i) * A v - C * (v ^ (2 * i) * B v)) ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      filter_upwards [ae_ne_zero] with v hv
      have hu : 0 < |v| := abs_pos.2 hv
      have : A |v| ≤ C * B |v| := by
        by_contra! hh
        have : |v| ∈ K := ⟨hu, hh⟩
        rw [hK] at this; exact this
      rw [a.even, b.even] at this
      have p : 0 ≤ v ^ (2 * i) := by rw [pow_mul]; positivity
      change _ ≤ (0 : ℝ)
      nlinarith
    rw [E] at le; linarith
  have bd : BddBelow K := ⟨0, fun u hu => hu.1.le⟩
  set r := sInf K with hr
  have r0 : 0 ≤ r := le_csInf ne fun u hu => hu.1.le
  have up : ∀ u, r < u → C * B u ≤ A u := by
    intro u hu
    obtain ⟨w, hw, wu⟩ := exists_lt_of_csInf_lt ne hu
    have t := h hw.1 wu.le
    have b0 := b.pos w; have b1 := b.pos u
    by_contra! hc2
    have t1 := mul_lt_mul_of_pos_right hw.2 b1
    have t2 := mul_lt_mul_of_pos_right hc2 b0
    nlinarith
  have dn : ∀ u, 0 < u → u < r → A u ≤ C * B u := by
    intro u u0 ur
    by_contra! hh
    exact absurd (csInf_le bd (show u ∈ K from ⟨u0, hh⟩)) (not_le.2 ur)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ij
  have key : ∫ v, r ^ (2 * d) * (v ^ (2 * i) * A v - C * (v ^ (2 * i) * B v))
      ≤ ∫ v, (v ^ (2 * (i + d)) * A v - C * (v ^ (2 * (i + d)) * B v)) := by
    refine integral_mono_ae ((I i).const_mul _) (I _) ?_
    filter_upwards [ae_ne_zero] with v hv
    have hu : 0 < |v| := abs_pos.2 hv
    have pw : ∀ l : ℕ, v ^ (2 * l) = |v| ^ (2 * l) := fun l => by rw [pow_mul, pow_mul, sq_abs]
    rw [← a.even v, ← b.even v, pw i, pw (i + d)]
    set u := |v|
    have p : 0 ≤ u ^ (2 * i) := by positivity
    have t : 0 ≤ (u ^ (2 * d) - r ^ (2 * d)) * (A u - C * B u) := by
      rcases lt_trichotomy u r with hl | hl | hl
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ hu.le hl.le _)) (sub_nonpos.2 (dn u hu hl))
      · rw [hl]; simp
      · exact mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ r0 hl.le _)) (sub_nonneg.2 (up u hl))
    have := mul_nonneg p t
    rw [show 2 * (i + d) = 2 * i + 2 * d by ring, pow_add]
    nlinarith
  rw [integral_const_mul, E, E] at key
  have : 0 ≤ r ^ (2 * d) * (mo A i - C * mo B i) := mul_nonneg (by positivity) (by linarith)
  linarith

/-- **Smoothing with a Gaussian weight keeps the shape of a quotient.** -/
theorem HumpOn.smooth {A B : ℝ → ℝ} (a : Dens A) (b : Dens B) (h : HumpOn A B) :
    HumpOn (fun t => ∫ v, Real.cosh (t * v) * A v) (fun t => ∫ v, Real.cosh (t * v) * B v) :=
  (h.moments a b).series (w := fun l => 1 / (2 * l)!) (fun l => by positivity) (fun t _ => a.series t) (fun t _ => b.series t)

theorem Dens.cosh_pos {A : ℝ → ℝ} (h : Dens A) (t : ℝ) : 0 < ∫ v, Real.cosh (t * v) * A v := by
  have s := h.series t
  refine lt_of_lt_of_le (h.mo_pos 0) (le_trans (le_of_eq ?_) (le_hasSum s 0 fun l _ => ?_))
  · simp
  · have := (h.mo_pos l).le
    have : 0 ≤ t ^ (2 * l) := by rw [pow_mul]; positivity
    positivity

theorem RiseOn.smooth {A B : ℝ → ℝ} (a : Dens A) (b : Dens B) (h : RiseOn A B) :
    RiseOn (fun t => ∫ v, Real.cosh (t * v) * A v) (fun t => ∫ v, Real.cosh (t * v) * B v) :=
  (h.moments a b).series b.mo_pos (w := fun l => 1 / (2 * l)!) (fun l => by positivity) (fun t _ => b.cosh_pos t)
    (fun t _ => a.series t) (fun t _ => b.series t)

end Dyson.Ord

end

/-! ## 39. NEW. The order principle for magnets -/

section

/-! ### The order principle for magnets -/

open Finset Filter Topology MeasureTheory
open scoped BigOperators Nat

namespace Dyson.Ord

/-! #### Gaussian integrals -/

theorem gauss_one (c : ℝ) : Integrable (fun v : ℝ => Real.exp (-v ^ 2 / 2) * Real.exp (c * v))
    ∧ ∫ v : ℝ, Real.exp (-v ^ 2 / 2) * Real.exp (c * v) = Real.sqrt (2 * Real.pi) * Real.exp (c ^ 2 / 2) := by
  have e : (fun v : ℝ => Real.exp (-v ^ 2 / 2) * Real.exp (c * v))
      = fun v => Real.exp (c ^ 2 / 2) * Real.exp (-(1 / 2) * (v - c) ^ 2) := by
    funext v; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [e]
  refine ⟨((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right c).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self (fun v : ℝ => Real.exp (-(1 / 2) * v ^ 2)) c, integral_gaussian,
    mul_comm]
  congr 2; field_simp

theorem gauss (t z : ℝ) : Integrable (fun v : ℝ => Real.cosh (t * v) * (Real.exp (-v ^ 2 / 2) * Real.cosh (z * v)))
    ∧ ∫ v : ℝ, Real.cosh (t * v) * (Real.exp (-v ^ 2 / 2) * Real.cosh (z * v))
      = Real.sqrt (2 * Real.pi) * Real.exp (t ^ 2 / 2) * (Real.exp (z ^ 2 / 2) * Real.cosh (t * z)) := by
  have e : (fun v : ℝ => Real.cosh (t * v) * (Real.exp (-v ^ 2 / 2) * Real.cosh (z * v)))
      = fun v => 1 / 4 * (Real.exp (-v ^ 2 / 2) * Real.exp ((t + z) * v) + Real.exp (-v ^ 2 / 2) * Real.exp ((-(t + z)) * v)
        + (Real.exp (-v ^ 2 / 2) * Real.exp ((t - z) * v) + Real.exp (-v ^ 2 / 2) * Real.exp ((-(t - z)) * v))) := by
    funext v
    have h1 : Real.cosh (t * v) * Real.cosh (z * v) = 1 / 4 * (Real.exp ((t + z) * v) + Real.exp ((-(t + z)) * v)
        + (Real.exp ((t - z) * v) + Real.exp ((-(t - z)) * v))) := by
      rw [Real.cosh_eq, Real.cosh_eq, show (t + z) * v = t * v + z * v by ring, show -(t + z) * v = -(t * v) + -(z * v) by ring,
        show (t - z) * v = t * v + -(z * v) by ring, show -(t - z) * v = -(t * v) + z * v by ring]
      simp only [Real.exp_add]; ring
    calc _ = Real.exp (-v ^ 2 / 2) * (Real.cosh (t * v) * Real.cosh (z * v)) := by ring
      _ = _ := by rw [h1]; ring
  have i := fun c => (gauss_one c).1
  have v := fun c => (gauss_one c).2
  have i2 : ∀ c d : ℝ, Integrable fun v : ℝ => Real.exp (-v ^ 2 / 2) * Real.exp (c * v) + Real.exp (-v ^ 2 / 2) * Real.exp (d * v) :=
    fun c d => (i c).add (i d)
  rw [e]
  refine ⟨((i2 _ _).add (i2 _ _)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add (i2 _ _) (i2 _ _), integral_add (i _) (i _), integral_add (i _) (i _), v, v, v, v, Real.cosh_eq, show (t + z) ^ 2 / 2 = t ^ 2 / 2 + z ^ 2 / 2 + t * z by ring,
    show (-(t + z)) ^ 2 / 2 = t ^ 2 / 2 + z ^ 2 / 2 + t * z by ring,
    show (t - z) ^ 2 / 2 = t ^ 2 / 2 + z ^ 2 / 2 + -(t * z) by ring,
    show (-(t - z)) ^ 2 / 2 = t ^ 2 / 2 + z ^ 2 / 2 + -(t * z) by ring]
  simp only [Real.exp_add]; ring

/-! #### The magnets -/

section
variable {ι : Type} [Fintype ι]

/-- the scale of the total spin on the level `n` -/
noncomputable def sc (κ β : ℝ) (n : ℕ) : ℝ := Real.sqrt (β * κ ^ n)

/-- `Σ exp (-β H) cosh (t φ)` with `φ = (β κ ^ n) ^ (1 / 2) S` -/
noncomputable def Ps (κ : ℝ) (a : ι → ℝ) (β : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ x : Conf ι n, Real.exp (β * bond κ a n x) * Real.cosh (t * (sc κ β n * spin a n x))

variable {κ β : ℝ} (a : ι → ℝ)

theorem Ps_pos [Nonempty ι] (n : ℕ) (t : ℝ) : 0 < Ps κ a β n t :=
  sum_pos (fun x _ => mul_pos (Real.exp_pos _) (Real.cosh_pos _)) (@univ_nonempty _ _ (conf_nonempty n))

theorem Ps_continuous (n : ℕ) : Continuous (Ps κ a β n) := by
  unfold Ps
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul (Real.continuous_cosh.comp (continuous_id.mul continuous_const))

theorem Ps_abs (n : ℕ) (t : ℝ) : Ps κ a β n |t| = Ps κ a β n t := by
  unfold Ps; refine sum_congr rfl fun x _ => ?_
  rcases abs_choice t with h | h <;> rw [h]
  rw [neg_mul, Real.cosh_neg]

theorem Ps_sq (τ : ι ≃ ι) (ht : ∀ i, a (τ i) = -a i) (hκ : 0 ≤ κ) (n : ℕ) (v : ℝ) :
    Ps κ a β n (Real.sqrt κ * v) ^ 2 = ∑ p : Conf ι n × Conf ι n, Real.exp (β * bond κ a n p.1) * Real.exp (β * bond κ a n p.2)
      * Real.cosh (sc κ β (n + 1) * (spin a n p.1 + spin a n p.2) * v) := by
  have s : sc κ β (n + 1) = Real.sqrt κ * sc κ β n := by
    unfold sc; rw [← Real.sqrt_mul hκ]; congr 1; rw [pow_succ]; ring
  set u := Real.sqrt κ * v * sc κ β n with hu
  have odd : ∑ x : Conf ι n, Real.exp (β * bond κ a n x) * Real.sinh (u * spin a n x) = 0 := by
    have e := Equiv.sum_comp (flip τ n) fun x => Real.exp (β * bond κ a n x) * Real.sinh (u * spin a n x)
    simp only [spin_flip a τ ht, bond_flip κ a τ ht, mul_neg, Real.sinh_neg, sum_neg_distrib] at e
    linarith
  have ev : Ps κ a β n (Real.sqrt κ * v) = ∑ x : Conf ι n, Real.exp (β * bond κ a n x) * Real.cosh (u * spin a n x) := by
    unfold Ps; refine sum_congr rfl fun x _ => ?_
    rw [hu, mul_assoc (Real.sqrt κ * v)]
  have e2 : ∀ p : Conf ι n × Conf ι n, Real.exp (β * bond κ a n p.1) * Real.exp (β * bond κ a n p.2)
      * Real.cosh (sc κ β (n + 1) * (spin a n p.1 + spin a n p.2) * v)
      = (Real.exp (β * bond κ a n p.1) * Real.cosh (u * spin a n p.1)) * (Real.exp (β * bond κ a n p.2) * Real.cosh (u * spin a n p.2))
        + (Real.exp (β * bond κ a n p.1) * Real.sinh (u * spin a n p.1))
          * (Real.exp (β * bond κ a n p.2) * Real.sinh (u * spin a n p.2)) := by
    intro p
    rw [s, show Real.sqrt κ * sc κ β n * (spin a n p.1 + spin a n p.2) * v = u * spin a n p.1 + u * spin a n p.2 by
      rw [hu]; ring, Real.cosh_add]
    ring
  rw [sum_congr rfl fun p _ => e2 p, sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only []
  rw [← sum_mul_sum, ← sum_mul_sum, odd, ev]; ring

/-- the density that belongs to a magnet -/
noncomputable def dn (κ : ℝ) (a : ι → ℝ) (β : ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  Real.exp (-v ^ 2 / 2) * Ps κ a β n (Real.sqrt κ * v) ^ 2

section
variable (τ : ι ≃ ι) (ht : ∀ i, a (τ i) = -a i) (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (n : ℕ)
include ht hκ hβ

theorem dn_eq (t v : ℝ) : Real.cosh (t * v) * dn κ a β n v
    = ∑ p : Conf ι n × Conf ι n, Real.exp (β * bond κ a n p.1) * Real.exp (β * bond κ a n p.2)
      * (Real.cosh (t * v) * (Real.exp (-v ^ 2 / 2) * Real.cosh (sc κ β (n + 1) * (spin a n p.1 + spin a n p.2) * v))) := by
  unfold dn; rw [Ps_sq a τ ht hκ, mul_sum, mul_sum]
  refine sum_congr rfl fun p _ => ?_; ring

theorem dn_dens [Nonempty ι] : Dens (dn κ a β n) where
  cont := by
    unfold dn
    exact (Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const 2)).mul
      (((Ps_continuous a n).comp (continuous_const.mul continuous_id)).pow 2)
  pos v := mul_pos (Real.exp_pos _) (pow_pos (Ps_pos a n _) 2)
  even v := by
    unfold dn
    rw [sq_abs, ← Ps_abs a n (Real.sqrt κ * |v|), ← Ps_abs a n (Real.sqrt κ * v), abs_mul, abs_mul, abs_abs]
  int t := by
    simp only [dn_eq a τ ht hκ hβ n t]
    exact integrable_finsetSum _ fun p _ => (gauss t _).1.const_mul _

/-- **One doubling** is a Gaussian integral of the square. -/
theorem Ps_succ (t : ℝ) : ∫ v, Real.cosh (t * v) * dn κ a β n v
    = Real.sqrt (2 * Real.pi) * Real.exp (t ^ 2 / 2) * Ps κ a β (n + 1) t := by
  simp only [dn_eq a τ ht hκ hβ n t]
  rw [integral_finsetSum _ fun p _ => (gauss t _).1.const_mul _]
  unfold Ps; rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [integral_const_mul, (gauss t _).2]
  change _ = Real.sqrt (2 * Real.pi) * Real.exp (t ^ 2 / 2) * (Real.exp (β * (bond κ a n p.1 + bond κ a n p.2
    + κ ^ (n + 1) / 2 * (spin a n p.1 + spin a n p.2) ^ 2)) * Real.cosh (t * (sc κ β (n + 1) * (spin a n p.1 + spin a n p.2))))
  have s2 : sc κ β (n + 1) ^ 2 = β * κ ^ (n + 1) := Real.sq_sqrt (by positivity)
  have e : (sc κ β (n + 1) * (spin a n p.1 + spin a n p.2)) ^ 2 / 2
      = β * (κ ^ (n + 1) / 2 * (spin a n p.1 + spin a n p.2) ^ 2) := by rw [mul_pow, s2]; ring
  rw [e, show β * (bond κ a n p.1 + bond κ a n p.2 + κ ^ (n + 1) / 2 * (spin a n p.1 + spin a n p.2) ^ 2)
    = β * bond κ a n p.1 + β * bond κ a n p.2 + β * (κ ^ (n + 1) / 2 * (spin a n p.1 + spin a n p.2) ^ 2) by ring,
    Real.exp_add, Real.exp_add]; ring

end
end

/-! #### The shape of the quotient is kept -/

section
variable {ι ι' : Type} [Fintype ι] [Fintype ι'] [Nonempty ι] [Nonempty ι'] {κ β β' : ℝ} (a : ι → ℝ) (a' : ι' → ℝ)
  (τ : ι ≃ ι) (ht : ∀ i, a (τ i) = -a i) (τ' : ι' ≃ ι') (ht' : ∀ i, a' (τ' i) = -a' i)
  (hκ : 0 < κ) (hβ : 0 ≤ β) (hβ' : 0 ≤ β')
include ht ht' hκ hβ hβ'

theorem hump_succ (n : ℕ) (h : HumpOn (Ps κ a β n) (Ps κ a' β' n)) : HumpOn (Ps κ a β (n + 1)) (Ps κ a' β' (n + 1)) := by
  have k0 : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  have h1 : HumpOn (dn κ a β n) (dn κ a' β' n) := by
    intro x y z x0 xy yz C c1 c3
    unfold dn at c1 c3 ⊢
    have ex := Real.exp_pos (-x ^ 2 / 2); have ez := Real.exp_pos (-z ^ 2 / 2); have ey := Real.exp_pos (-y ^ 2 / 2)
    have p := Ps_pos (κ := κ) (β := β) a n; have p' := Ps_pos (κ := κ) (β := β') a' n
    rcases le_or_gt C 0 with hC | hC
    · have t1 : 0 < Real.exp (-y ^ 2 / 2) * Ps κ a β n (Real.sqrt κ * y) ^ 2 := mul_pos ey (pow_pos (p _) 2)
      have t2 : 0 < Real.exp (-y ^ 2 / 2) * Ps κ a' β' n (Real.sqrt κ * y) ^ 2 := mul_pos ey (pow_pos (p' _) 2)
      nlinarith
    · have conv : ∀ w, C * (Real.exp (-w ^ 2 / 2) * Ps κ a' β' n (Real.sqrt κ * w) ^ 2)
          ≤ Real.exp (-w ^ 2 / 2) * Ps κ a β n (Real.sqrt κ * w) ^ 2
          ↔ Real.sqrt C * Ps κ a' β' n (Real.sqrt κ * w) ≤ Ps κ a β n (Real.sqrt κ * w) := by
        intro w
        have ew := Real.exp_pos (-w ^ 2 / 2)
        rw [show C * (Real.exp (-w ^ 2 / 2) * Ps κ a' β' n (Real.sqrt κ * w) ^ 2)
          = Real.exp (-w ^ 2 / 2) * (Real.sqrt C * Ps κ a' β' n (Real.sqrt κ * w)) ^ 2 by
            rw [mul_pow, Real.sq_sqrt hC.le]; ring, mul_le_mul_iff_right₀ ew,
          pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) (p' _).le) (p _).le two_ne_zero]
      rw [conv] at c1 c3 ⊢
      exact h (mul_pos k0 x0) (mul_lt_mul_of_pos_left xy k0) (mul_lt_mul_of_pos_left yz k0) _ c1 c3
  have h2 := h1.smooth (dn_dens a τ ht hκ.le hβ n) (dn_dens a' τ' ht' hκ.le hβ' n)
  intro x y z x0 xy yz C c1 c3
  have t := h2 x0 xy yz C
  simp only [Ps_succ a τ ht hκ.le hβ, Ps_succ a' τ' ht' hκ.le hβ'] at t
  have pp : ∀ w : ℝ, 0 < Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) := fun w =>
    mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.exp_pos _)
  have conv : ∀ w, C * (Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) * Ps κ a' β' (n + 1) w)
      ≤ Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) * Ps κ a β (n + 1) w
      ↔ C * Ps κ a' β' (n + 1) w ≤ Ps κ a β (n + 1) w := by
    intro w; rw [mul_left_comm, mul_le_mul_iff_right₀ (pp w)]
  rw [conv, conv, conv] at t
  exact t c1 c3

theorem rise_succ (n : ℕ) (h : RiseOn (Ps κ a β n) (Ps κ a' β' n)) : RiseOn (Ps κ a β (n + 1)) (Ps κ a' β' (n + 1)) := by
  have k0 : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  have p := Ps_pos (κ := κ) (β := β) a; have p' := Ps_pos (κ := κ) (β := β') a'
  have h1 : RiseOn (dn κ a β n) (dn κ a' β' n) := by
    intro x y x0 xy
    unfold dn
    have t := h (mul_pos k0 x0) (mul_le_mul_of_nonneg_left xy k0.le)
    have t2 := pow_le_pow_left₀ (mul_pos (p n _) (p' n _)).le t 2
    have e : 0 ≤ Real.exp (-x ^ 2 / 2) * Real.exp (-y ^ 2 / 2) := by positivity
    have := mul_le_mul_of_nonneg_left t2 e
    rw [mul_pow, mul_pow] at this
    calc _ = Real.exp (-x ^ 2 / 2) * Real.exp (-y ^ 2 / 2) * (Ps κ a β n (Real.sqrt κ * x) ^ 2 * Ps κ a' β' n (Real.sqrt κ * y) ^ 2) := by
          ring
      _ ≤ _ := this
      _ = _ := by ring
  have h2 := h1.smooth (dn_dens a τ ht hκ.le hβ n) (dn_dens a' τ' ht' hκ.le hβ' n)
  intro x y x0 xy
  have t := h2 x0 xy
  simp only [Ps_succ a τ ht hκ.le hβ, Ps_succ a' τ' ht' hκ.le hβ'] at t
  have pp : ∀ w : ℝ, 0 < Real.sqrt (2 * Real.pi) * Real.exp (w ^ 2 / 2) := fun w =>
    mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.exp_pos _)
  refine le_of_mul_le_mul_left ?_ (mul_pos (pp x) (pp y))
  calc _ = Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) * Ps κ a β (n + 1) x
        * (Real.sqrt (2 * Real.pi) * Real.exp (y ^ 2 / 2) * Ps κ a' β' (n + 1) y) := by ring
    _ ≤ _ := t
    _ = _ := by ring

theorem hump_all (h : HumpOn (Ps κ a β 0) (Ps κ a' β' 0)) : ∀ n, HumpOn (Ps κ a β n) (Ps κ a' β' n)
  | 0 => h
  | n + 1 => hump_succ a a' τ ht τ' ht' hκ hβ hβ' n (hump_all h n)

theorem rise_all {n : ℕ} (h : RiseOn (Ps κ a β n) (Ps κ a' β' n)) : ∀ m, RiseOn (Ps κ a β (n + m)) (Ps κ a' β' (n + m))
  | 0 => h
  | m + 1 => rise_succ a a' τ ht τ' ht' hκ hβ hβ' (n + m) (rise_all h m)

end
end Dyson.Ord

end

/-! ## 40. NEW. The calculation with 60 moments and 256 binary digits -/

section

/-! ### The same algorithm with larger numbers

This is a copy of the modules `Algo`, `AlgoProof` and `Traj` of number 8 with `ONE = 2 ^ 256` and `MM = 2 ^ 700`. -/


/-! The algorithm, for whole numbers only. A number `x` stands for `x / 2 ^ 256` here.
Everything is written with bare recursors, because Lean's kernel itself runs it. -/

namespace Dyson.Big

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

def ONE : ℕ := 115792089237316195423570985008687907853269984665640564039457584007913129639936
def MM : ℕ := 5260135901548373507240989882880128665550339802823173859498280903068732154297080822113666536277588451226982968856178217713019432250183803863127814770651880849955223671128444598191663757884322717271293251735781376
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

end Dyson.Big

open Finset
open scoped BigOperators Nat

namespace Dyson.Big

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

end Dyson.Big

open Finset
open scoped BigOperators Nat

namespace Dyson.Big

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

end Dyson.Big

end

/-! ## 41. NEW. Its tables -/

section

/-! ### The tables for 60 moments, in units of `2 ^ (-256)` -/

open Finset
open scoped BigOperators Nat

namespace Dyson.Big
open Num (sumN sumN_eq σ hσ hs)

/-- `κ = 2 ^ (-5/3)`, multiplied by `2 ^ 256` and rounded down -/
def κN : ℕ := 36472222660350066058389741131754699462214685558713066862892645771022506178382

/-- influence of the higher moments on the lower ones -/
def tC : List ℕ := [80003088537697036043192802347734057101934643918896356087936, 8293624496807797867126399962532955660596111442016453131190758, 291326820910947609153821802539583762495387294347913658847559024, 6239829499619812159741237208465605690304362660875201520197492039, 96990823903006112227470984266196396201443201067665105198203218248, 1191050275813704649108437366138892520521270917262855522998087468744, 12152369027323799995808140005986978168076239674709627948732102772213, 106517626944626793369791126182789418192862013694946796753580933317980, 821327258347524785926873676763123518474451642093868696902638678287725, 5670745109484974118659345245125258412024619800724599234457099406827476, 35542958202930744422210746305137596535744341816925677596395763021179611, 204458718023399718029605783074491498493778900372333634765032733388545337, 1089095790588476939407916780246436850544350971737857386536193878698142410, 5411857064241642350528057454590320143358321213640619443000832532351180442, 25243648999167836240771027745802608775800830085523972688324124686681646692, 111120106260692347663061827115241689379222780086656285708427459818139480982, 463724611579697105941888544664463682574583607052754238006759414363602926160, 1842001085071031622760109631895025906224060664253713767724423782034689872735, 6988850977225258557184576490602966954693026085509226538653931361999565575223, 25407150088426675675694068318326977551779395965993052649926737078711730101601, 88744350456748415965730052187670252554240792819660300922610093169105410734983, 298562307753294900254645209206367662069523814024042496516095035357908534909003, 969630733411998870352346184454563736012058807494235961672840207076832853704320, 3046001041570104477003967074205842464790134957197048200167987444854935294752683, 9272586755797725102250293075573143436140319694884400903576616805057090661861136, 27399571726580843464256281162203579161138790718942341979798848185114430781941958, 78708557568813232192806817606631558596649038028215406104355715394730327042135521, 220112360714705548682285178219801451558291606834740608524153500417045461322716877, 600028716344153041364667129434789012745868741840731165679226563712503696504850335, 1596330056331488197095948288728040369064505354457472424967128380266465692832758276, 4149310688345851908887562659757996337295244266592912400044982324771138691617017201, 10548165597647232127924594262355698498599662740640870454830839334600838330167948455, 26250629605238012622476577564635543446657443242662829969314158604770206425788552152, 64010370439636682235285723927227242172960995722782824882899201863691193490430607245, 153062706720470517459679861508142577951895982449050132009763682376992543365582232606, 359198361608628134056215738823012738380213338839210468879845311039824893732117701376, 827868980420830584645463299688055586459410911824903973319107932571812896026659252353, 1875203063122514534756148986495803587541893994496596439194579629189298892067418809809, 4177090612062481510965764385839300300245684400945607740546251187827288448459916752474, 9155912676237940123713956310373740035444064035957625540285262378996918912026806401591, 19759678391112321354442817415122513997650953316219559104107591813847693389265006001230, 42009078482834534169887365928153402060568798041527085421074242354716638014810458928507, 88026481908134403405511858584159844054413511572219471340128969840029765146183265462846, 181886524722144429770865565713882141905751602960182967744532326058680559324141502235578, 370769381514335548011918783552677170891870891905698241388583397114442395393266995330277, 745954583144961171392603620091113237277008114086031184453300820632740702353584544285591, 1481854946581316201941188670960008964295245547514989284524698154476573429460353715536863, 2907733458032286405386874378782961388104856624827254967028654819114157704447590029015847, 5637956139859805686564374622323352891385044864696155680464191399586254127131973106964559, 10805924707898215141466989691358519702700385162206330347403145778939868903317632589214082, 20479676966311895248577294965592754144493937905737614884245178094610047886997699961125065, 38392487063053965076381873034609694211753984533018944571420980733342426698963145752138389, 71214122875473882972692255280353209103329919071217176970708324289116693565396751379928338, 130740937024939993371688826502406389680033899907536328278157234579608708988616824340702893, 237632543980376884524018647961021834886641000681940735015541825033107232937787121609235226, 427727473453517885959699690217449703221981645001789397613235851467687971569148332807178756, 762620353875493000890174859049652044922125831245468876089874498068504683791577203496980182, 1347218736984598130290188095826179922702790596907537760074968063572304612459552654945084103, 2358633056172809842442534298647419407538772860281585235379222906533244065776793475087669123, 4093314461010619809828446137374240750734658701287931462732045071055926830090119670900725550]

def tD : List ℕ := dTab 120 0 1
def tKl : List ℕ := pTab ONE κN 0 120 ONE
def tKh : List ℕ := pTab ONE (κN + 1) 1 120 ONE
def tW : List ℕ := pTab 25 43 1 120 ONE
def tV : List ℕ := pTab 43 25 1 60 ONE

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
  have : (cf tD i : ℝ) = Dn (0 + i) := cf_dTab 120 0 1 i (by unfold Dn; simp) (by rwa [tD, length_dTab] at hi)
  rwa [zero_add] at this

theorem tKl_low {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) (i : ℕ) : (cf tKl i : ℝ) ≤ ONE * κ ^ i :=
  pTab_low one_pos (κ_bounds h0 h).1 120 ONE i ONE le_rfl

theorem tKh_up {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) : ∀ i < tKh.length, ONE * κ ^ i ≤ (cf tKh i : ℝ) := by
  intro i hi
  exact pTab_up one_pos h0.le (κ_bounds h0 h).2 120 ONE i ONE (by rwa [tKh, length_pTab] at hi) O.le le_rfl

theorem tW_up : ∀ i < tW.length, ONE * σ ^ i ≤ (cf tW i : ℝ) := by
  intro i hi
  exact pTab_up (M := 25) (k := 43) (by norm_num) (by norm_num) (by norm_num) 120 ONE i ONE
    (by rwa [tW, length_pTab] at hi) O.le le_rfl

theorem tV_up : ∀ i < tV.length, ONE * σ⁻¹ ^ i ≤ (cf tV i : ℝ) := by
  intro i hi
  exact pTab_up (M := 43) (k := 25) (by norm_num) (by norm_num) (by norm_num) 60 ONE i ONE
    (by rwa [tV, length_pTab] at hi) O.le le_rfl

theorem tC_check : ∀ k < 60, (3149802625 / 10000000000 * (68 / 25) : ℚ) ^ (k + 60) * Num.AQ k 60 * ONE
    ≤ cf tC k * (43 / 25) ^ 60 := by decide +kernel

theorem tab {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) : Tab κ σ 60 tD tKl tKh tW tV tC where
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
    have h1 := A_dec (σ := σ) (y := κ * (σ + 1)) y0 (by norm_num) (K := 59) (P := 60)
      (by norm_num; linarith) (by norm_num; linarith) (k := k) (by omega) d
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have c := tC_check k hk
    have c' : ((3149802625 / 10000000000 * (68 / 25) : ℝ)) ^ (k + 60) * A k 60 * ONE ≤ cf tC k * (43 / 25) ^ 60 := by
      rw [← Num.AQ_eq]; have c2 := (Rat.cast_le (K := ℝ)).2 c; push_cast at c2; exact c2
    rw [div_le_div_iff₀ (by positivity) O]
    refine le_trans ?_ c'
    have h2 : κ * (σ + 1) ≤ 3149802625 / 10000000000 * (68 / 25) := by norm_num; linarith
    gcongr
    exact A_nonneg _ _

end Dyson.Big

end

/-! ## 42. NEW. Its start -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson.Big
open Num (sumN sumN_eq σ hσ hs)

theorem cf_range (f : ℕ → ℕ) (n i : ℕ) : cf ((List.range n).map f) i = if i < n then f i else 0 := by
  unfold cf; rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  split_ifs with h
  · rw [List.getElem?_range h]; rfl
  · rw [List.getElem?_eq_none (by simpa using h)]; rfl

/-! ### The start: one atom -/

/-- `Σ (b sᵢ) ^ l / (k (2 · 10 ^ 20) ^ l l!)`, multiplied by `2 ^ 256`; `sᵢ` are the squares of the spins and
`β = b / 10 ^ 20` -/
def ent (k : ℕ) (s : ℕ → ℕ) (b l : ℕ) : ℕ :=
  sumN k (fun i => (b * s i) ^ l) * ONE / (k * (200000000000000000000 ^ l * l !))

def start (k : ℕ) (s : ℕ → ℕ) (b : ℕ) : St :=
  ⟨(List.range 60).map fun l => ent k s b l, (List.range 60).map fun l => ent k s b l + 1, 2 ^ 100, 1⟩

section
variable {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) (s : ℕ → ℕ)
  (hs' : ∀ i : Fin k, a i ^ 2 = s i)

include hk hs' in
theorem start_ok (b : ℕ) (hb : ∀ i < k, b * s i * 43 ≤ 16000000000000000000000) :
    Ok σ 60 (hh κ a ((b : ℝ) / 100000000000000000000) 0) (start k s b) := by
  have O := O
  have kp : (0 : ℝ) < k := by exact_mod_cast hk
  set f := hh κ a ((b : ℝ) / 100000000000000000000) 0 with hf
  have fr : ∀ l, f l = (∑ i ∈ range k, ((b * s i : ℕ) : ℝ) ^ l) / (k * (200000000000000000000 ^ l * l !)) :=
    Num.start_real hk a s hs' b
  have fpos : ∀ l, 0 ≤ f l := fun l => by rw [fr]; positivity
  have dpos : ∀ l, 0 < k * (200000000000000000000 ^ l * l !) := fun l => by positivity
  have fe : ∀ l, f l * ONE = ((sumN k (fun i => (b * s i) ^ l) * ONE : ℕ) : ℝ)
      / ((k * (200000000000000000000 ^ l * l !) : ℕ) : ℝ) := fun l => by
    rw [fr, sumN_eq]; push_cast; ring
  refine ⟨by simp [start], fun i => ?_, fun i hi => ?_, ?_⟩
  · change ((cf ((List.range 60).map _) i : ℕ) : ℝ) ≤ _
    rw [cf_range]; split_ifs
    · rw [fe]; exact Nat.cast_div_le
    · have := fpos i; simp only [Nat.cast_zero]; positivity
  · change _ ≤ ((cf ((List.range 60).map fun l => ent k s b l + 1) i : ℕ) : ℝ)
    rw [cf_range, if_pos hi, fe]; exact div_up _ _ (dpos i)
  · -- the rest of the series
    have X0 : (0 : ℝ) ≤ 16 / 5 := by norm_num
    have term : ∀ l, σ ^ l * f l ≤ (16 / 5) ^ l / l ! := by
      intro l
      have lf : (0 : ℝ) < l ! := by positivity
      rw [fr]
      have e : ∑ i ∈ range k, ((b * s i : ℕ) : ℝ) ^ l ≤ k * (16 / 5 / σ * 200000000000000000000) ^ l := by
        calc _ ≤ ∑ i ∈ range k, (16 / 5 / σ * 200000000000000000000 : ℝ) ^ l := by
              refine sum_le_sum fun i hi => pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
              have c : ((b * s i : ℕ) : ℝ) * 43 ≤ 16000000000000000000000 := by exact_mod_cast hb i (mem_range.1 hi)
              norm_num at c ⊢; linarith
          _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
      calc σ ^ l * ((∑ i ∈ range k, ((b * s i : ℕ) : ℝ) ^ l) / (k * (200000000000000000000 ^ l * l !)))
          ≤ σ ^ l * ((k * (16 / 5 / σ * 200000000000000000000) ^ l) / (k * (200000000000000000000 ^ l * l !))) := by
            gcongr
        _ = _ := Num.cancel_pow (by norm_num) kp (by norm_num) lf _ _
    have H := mul_exp (16 / 5) 60
    have le1 : ∀ l, pw σ l * |tl 60 f l| ≤ (l.choose 60 : ℝ) * ((16 / 5) ^ l / l !) := by
      intro l
      unfold tl; split_ifs with hl
      · simp only [abs_zero, mul_zero]; positivity
      · rw [abs_of_nonneg (fpos l)]
        have c : (1 : ℝ) ≤ l.choose 60 := by exact_mod_cast Nat.choose_pos (by omega)
        have t0 : (0 : ℝ) ≤ (16 / 5) ^ l / l ! := by positivity
        calc _ ≤ _ := term l
          _ ≤ _ := by nlinarith
    have S1 : Summable fun l => pw σ l * |tl 60 f l| :=
      Summable.of_nonneg_of_le (fun l => mul_nonneg (pw_pos hσ l).le (abs_nonneg _)) le1 H.summable
    have b1 : nr (pw σ) (tl 60 f) ≤ Real.exp (16 / 5) * ((16 / 5) ^ 60 / 60 !) := by
      rw [← H.tsum_eq]; exact Summable.tsum_le_tsum le1 S1 H.summable
    have b2 : Real.exp (16 / 5) ≤ 36 := by
      have e1 := Real.add_one_le_exp (-(1 / 5 : ℝ))
      have e2 : Real.exp (1 / 5) ≤ 5 / 4 := by
        have p := Real.exp_pos (1 / 5 : ℝ)
        have : Real.exp (-(1 / 5 : ℝ)) * Real.exp (1 / 5) = 1 := by rw [← Real.exp_add]; simp
        nlinarith
      calc Real.exp (16 / 5) = Real.exp (1 / 5) ^ 16 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (5 / 4) ^ 16 := pow_le_pow_left₀ (Real.exp_pos _).le e2 _
        _ ≤ 36 := by norm_num
    change nr (pw σ) (tl 60 f) * ONE ≤ ((2 ^ 100 : ℕ) : ℝ)
    calc nr (pw σ) (tl 60 f) * ONE ≤ 36 * ((16 / 5) ^ 60 / 60 !) * (ONE : ℝ) := by
          refine mul_le_mul_of_nonneg_right (b1.trans ?_) O.le
          exact mul_le_mul_of_nonneg_right b2 (by positivity)
      _ ≤ _ := by
          have : (60 ! : ℕ) = 8320987112741390144276341183223364380754172606361245952449277696409600000000000000 := by decide +kernel
          rw [this]; norm_num [ONE]

end

/-- 73 doublings -/
noncomputable def run (k : ℕ) (s : ℕ → ℕ) (b : ℕ) : St := iter 60 tD tKl tKh tW tV tC 73 (start k s b)

/-! ### Doing the calculation in small portions

`lit2% e` runs the calculation `e` in compiled code and puts the resulting numbers into the file. Nothing has to be
believed here: Lean's kernel does the same calculation once more and compares. -/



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
  ⟨ONE :: ((cl.take 60).drop 1).map fun c => c * ONE / h0,
   ONE :: List.zipWith (fun c v => (c + (E * v / ONE + 1)) * ONE / l0 + 1) ((ch.take 60).drop 1) (tV.drop 1),
   ((List.zipWith (· * ·) (ch.drop 60) (tW.drop 60)).sum / ONE + 1 + E) * ONE / l0 + 1,
   s.ok * min 1 l0⟩

def iter : ℕ → St → St
  | 0, s => s
  | k + 1, s => iter k (dbl s)

end Fast

unsafe def evalStUnsafe (e : Expr) : MetaM St := evalExpr St (mkConst ``St) e
@[implemented_by evalStUnsafe] opaque evalSt (e : Expr) : MetaM St

elab "lit2% " t:term : term => do
  let e ← elabTermEnsuringType t (mkConst ``St)
  synthesizeSyntheticMVarsNoPostponing
  return toExpr (← evalSt (← instantiateMVars e))

/-- the calculation of the kernel, `n` doublings -/
noncomputable def it (n : ℕ) (s : St) : St := iter 60 tD tKl tKh tW tV tC n s

theorem it_add (i j : ℕ) (s : St) : it (i + j) s = it j (it i s) := by
  induction i generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.succ_add]; exact ih _

theorem run_eq (k : ℕ) (s : ℕ → ℕ) (b : ℕ) {s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 s25 : St} (h1 : it 3 (start k s b) = s1) (h2 : it 3 s1 = s2) (h3 : it 3 s2 = s3) (h4 : it 3 s3 = s4) (h5 : it 3 s4 = s5) (h6 : it 3 s5 = s6) (h7 : it 3 s6 = s7) (h8 : it 3 s7 = s8) (h9 : it 3 s8 = s9) (h10 : it 3 s9 = s10) (h11 : it 3 s10 = s11) (h12 : it 3 s11 = s12) (h13 : it 3 s12 = s13) (h14 : it 3 s13 = s14) (h15 : it 3 s14 = s15) (h16 : it 3 s15 = s16) (h17 : it 3 s16 = s17) (h18 : it 3 s17 = s18) (h19 : it 3 s18 = s19) (h20 : it 3 s19 = s20) (h21 : it 3 s20 = s21) (h22 : it 3 s21 = s22) (h23 : it 3 s22 = s23) (h24 : it 3 s23 = s24) (h25 : it 1 s24 = s25) :
    run k s b = s25 := by
  change it 73 _ = _
  rw [show (73 : ℕ) = 3 + (3 + (3 + (3 + (3 + (3 + (3 + (3 + (3 + (3 + (3 + (3 + (3 + (3 + (3 + (3 + (3 + (3 + (3 + (3 + (3 + (3 + (3 + (3 + (1)))))))))))))))))))))))) from rfl, it_add, h1, it_add, h2, it_add, h3, it_add, h4, it_add, h5, it_add, h6, it_add, h7, it_add, h8, it_add, h9, it_add, h10, it_add, h11, it_add, h12, it_add, h13, it_add, h14, it_add, h15, it_add, h16, it_add, h17, it_add, h18, it_add, h19, it_add, h20, it_add, h21, it_add, h22, it_add, h23, it_add, h24, h25]

/-- `calculate2 n := k s b` : as `calculate`, with 60 moments, 256 bits and 73 doublings -/
macro "calculate2 " n:ident " := " k:num ppSpace s:term:max ppSpace b:num : command => do
  let nm (i : ℕ) := mkIdent (n.getId.appendAfter s!"_{i}")
  let eq (i : ℕ) := mkIdent (n.getId.appendAfter s!"_eq{i}")
  let cmds ← `(
    def $(nm 1) : St := lit2% (Fast.iter 3 (start $k $s $b))
    theorem $(eq 1) : it 3 (start $k $s $b) = $(nm 1) := by decide +kernel
    def $(nm 2) : St := lit2% (Fast.iter 3 $(nm 1))
    theorem $(eq 2) : it 3 $(nm 1) = $(nm 2) := by decide +kernel
    def $(nm 3) : St := lit2% (Fast.iter 3 $(nm 2))
    theorem $(eq 3) : it 3 $(nm 2) = $(nm 3) := by decide +kernel
    def $(nm 4) : St := lit2% (Fast.iter 3 $(nm 3))
    theorem $(eq 4) : it 3 $(nm 3) = $(nm 4) := by decide +kernel
    def $(nm 5) : St := lit2% (Fast.iter 3 $(nm 4))
    theorem $(eq 5) : it 3 $(nm 4) = $(nm 5) := by decide +kernel
    def $(nm 6) : St := lit2% (Fast.iter 3 $(nm 5))
    theorem $(eq 6) : it 3 $(nm 5) = $(nm 6) := by decide +kernel
    def $(nm 7) : St := lit2% (Fast.iter 3 $(nm 6))
    theorem $(eq 7) : it 3 $(nm 6) = $(nm 7) := by decide +kernel
    def $(nm 8) : St := lit2% (Fast.iter 3 $(nm 7))
    theorem $(eq 8) : it 3 $(nm 7) = $(nm 8) := by decide +kernel
    def $(nm 9) : St := lit2% (Fast.iter 3 $(nm 8))
    theorem $(eq 9) : it 3 $(nm 8) = $(nm 9) := by decide +kernel
    def $(nm 10) : St := lit2% (Fast.iter 3 $(nm 9))
    theorem $(eq 10) : it 3 $(nm 9) = $(nm 10) := by decide +kernel
    def $(nm 11) : St := lit2% (Fast.iter 3 $(nm 10))
    theorem $(eq 11) : it 3 $(nm 10) = $(nm 11) := by decide +kernel
    def $(nm 12) : St := lit2% (Fast.iter 3 $(nm 11))
    theorem $(eq 12) : it 3 $(nm 11) = $(nm 12) := by decide +kernel
    def $(nm 13) : St := lit2% (Fast.iter 3 $(nm 12))
    theorem $(eq 13) : it 3 $(nm 12) = $(nm 13) := by decide +kernel
    def $(nm 14) : St := lit2% (Fast.iter 3 $(nm 13))
    theorem $(eq 14) : it 3 $(nm 13) = $(nm 14) := by decide +kernel
    def $(nm 15) : St := lit2% (Fast.iter 3 $(nm 14))
    theorem $(eq 15) : it 3 $(nm 14) = $(nm 15) := by decide +kernel
    def $(nm 16) : St := lit2% (Fast.iter 3 $(nm 15))
    theorem $(eq 16) : it 3 $(nm 15) = $(nm 16) := by decide +kernel
    def $(nm 17) : St := lit2% (Fast.iter 3 $(nm 16))
    theorem $(eq 17) : it 3 $(nm 16) = $(nm 17) := by decide +kernel
    def $(nm 18) : St := lit2% (Fast.iter 3 $(nm 17))
    theorem $(eq 18) : it 3 $(nm 17) = $(nm 18) := by decide +kernel
    def $(nm 19) : St := lit2% (Fast.iter 3 $(nm 18))
    theorem $(eq 19) : it 3 $(nm 18) = $(nm 19) := by decide +kernel
    def $(nm 20) : St := lit2% (Fast.iter 3 $(nm 19))
    theorem $(eq 20) : it 3 $(nm 19) = $(nm 20) := by decide +kernel
    def $(nm 21) : St := lit2% (Fast.iter 3 $(nm 20))
    theorem $(eq 21) : it 3 $(nm 20) = $(nm 21) := by decide +kernel
    def $(nm 22) : St := lit2% (Fast.iter 3 $(nm 21))
    theorem $(eq 22) : it 3 $(nm 21) = $(nm 22) := by decide +kernel
    def $(nm 23) : St := lit2% (Fast.iter 3 $(nm 22))
    theorem $(eq 23) : it 3 $(nm 22) = $(nm 23) := by decide +kernel
    def $(nm 24) : St := lit2% (Fast.iter 3 $(nm 23))
    theorem $(eq 24) : it 3 $(nm 23) = $(nm 24) := by decide +kernel
    def $(nm 25) : St := lit2% (Fast.iter 1 $(nm 24))
    theorem $(eq 25) : it 1 $(nm 24) = $(nm 25) := by decide +kernel
    theorem $n : run $k $s $b = $(nm 25) :=
      run_eq $k $s $b $(eq 1) $(eq 2) $(eq 3) $(eq 4) $(eq 5) $(eq 6) $(eq 7) $(eq 8) $(eq 9) $(eq 10) $(eq 11) $(eq 12) $(eq 13) $(eq 14) $(eq 15) $(eq 16) $(eq 17) $(eq 18) $(eq 19) $(eq 20) $(eq 21) $(eq 22) $(eq 23) $(eq 24) $(eq 25))
  return cmds

end calculation



end Dyson.Big

end

/-! ## 43. NEW. The wide magnet: the calculation -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson.Big
open Num (sumN sumN_eq σ hσ hs)

/-! ### The magnet with the spins 1, 0 (twenty times), -1 -/

calculate2 wide_warm := 22 (fun i => if i = 0 ∨ i = 21 then 1 else 0) 364082730096334648278
calculate2 wide_cold := 22 (fun i => if i = 0 ∨ i = 21 then 1 else 0) 364082730096334650819

/-- the first 37 moments of a state with 60 moments, in the units of number 8 -/
noncomputable def small (s : St) : Num.St :=
  ⟨(List.range 37).map fun i => cf s.lo i / 2 ^ 64, (List.range 37).map fun i => cf s.hi i / 2 ^ 64 + 1,
    (sumN 60 (fun i => if i < 37 then 0 else cf s.hi i * cf tW i) / ONE + 1 + s.T) / 2 ^ 64 + 1, s.ok⟩

end Dyson.Big

end

/-! ## 44. NEW. The wide magnet reaches the region -/

section

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson.Num

/-- The certificate of number 8 for any number `N` of doublings: only the bounds at the level `N` are used. -/
theorem certificate_of {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ)
    (τ : Fin k ≃ Fin k) (ht : ∀ i, a (τ i) = -a i) {β₁ β₂ : ℝ} (p1 : 0 < β₁) (p12 : β₁ ≤ β₂) (N : ℕ) {s1 s2 : St}
    (O1 : Ok σ 37 (hh κ a β₁ N) s1) (O2 : Ok σ 37 (hh κ a β₂ N) s2) (good : Good s1 s2) :
    ∃ β : ℝ, β₁ ≤ β ∧ β ≤ β₂ ∧ ∀ n, (frame h0 h).In (hh κ a β (N + n)) := by
  have O := O
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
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
  have inside : ∀ β ∈ Set.Icc β₁ β₂, (frame h0 h).In (hh κ a β N) := by
    intro β hβ
    have pβ : 0 < β := p1.trans_le hβ.1
    set f := hh κ a β N with hf
    have f1 : ∀ l, hh κ a β₁ N l ≤ f l := hh_mono h0 a τ ht p1.le hβ.1 N
    have f2 : ∀ l, f l ≤ hh κ a β₂ N l := hh_mono h0 a τ ht pβ.le hβ.2 N
    have fpos : ∀ l, 0 ≤ f l := hh_nonneg h0 a pβ.le N
    have gf : Gd (pw σ) f := hh_good h0 a pβ.le N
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
        (Gd_mono (pw_pos hσ) (tl_abs 37 _) (hh_good h0 a p2.le N))) O.le) T2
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
    refine ⟨gf, hh_zero a β N, xL.trans ?_, ?_⟩
    · change (0.0000018 : ℝ) ≤ 0.000004; norm_num
    · change nr uu (f - bb - (frame h0 h).L (f - bb) • vv) ≤ 0.0004
      have a1 := nr_sub_le uu_pos ((frame h0 h).good_u gd) (((frame h0 h).good_u (sq_good vN)).smul ((frame h0 h).L (f - bb)))
      rw [nr_smul] at a1
      change nr uu (f - bb - (frame h0 h).L (f - bb) • vv) ≤ nr uu (f - bb) + |(frame h0 h).L (f - bb)| * nr uu vv at a1
      have a2 : nr uu vv ≤ 26.266 := (frame h0 h).hVu
      have a3 : |(frame h0 h).L (f - bb)| * nr uu vv ≤ 0.0000018 * 26.266 :=
        mul_le_mul xL a2 (nr_nonneg uu_pos) (by norm_num)
      norm_num at a3 sz ⊢; linarith
  have hlo : (frame h0 h).L (hh κ a β₁ N - bb) ≤ -0.0000008 := by
    rw [L_eq]
    have x1 := ell_bounds (f := hh κ a β₁ N) (F := s1.hi) fun i hi => hi1 i (by omega)
    refine le_of_mul_le_mul_right ?_ P
    have : (∑ m ∈ range 16, ee m * hh κ a β₁ N m - ∑ m ∈ range 16, ee m * bb m) * (ONE ^ 2 * 10000000)
        = (∑ m ∈ range 16, ee m * hh κ a β₁ N m) * ONE ^ 2 * 10000000
          - (∑ m ∈ range 16, ee m * bb m) * ONE ^ 2 * 10000000 := by ring
    rw [this, eB]; linarith
  have hhi : 0.0000008 ≤ (frame h0 h).L (hh κ a β₂ N - bb) := by
    rw [L_eq]
    have x1 := ell_bounds' (f := hh κ a β₂ N) (F := s2.lo) lo2
    refine le_of_mul_le_mul_right ?_ P
    have : (∑ m ∈ range 16, ee m * hh κ a β₂ N m - ∑ m ∈ range 16, ee m * bb m) * (ONE ^ 2 * 10000000)
        = (∑ m ∈ range 16, ee m * hh κ a β₂ N m) * ONE ^ 2 * 10000000
          - (∑ m ∈ range 16, ee m * bb m) * ONE ^ 2 * 10000000 := by ring
    rw [this, eB]; linarith
  obtain ⟨β, hβ, hin⟩ := critical (frame h0 h) a τ ht p1 p12 N inside (ζ := 0.0000008) (μ := 1.005)
    (by norm_num) (by change (0.0000008 : ℝ) ≤ 0.000004; norm_num) (by norm_num)
    (by
      change (0.000805 : ℝ) * 0.0004 + 0.000000000000754 ≤ (lam - 0.0111 - 1.005) * 0.0000008
      unfold lam; norm_num [lamN]) hlo hhi
  exact ⟨β, hβ.1, hβ.2, hin⟩

end Dyson.Num

namespace Dyson.Big
open Num (sumN sumN_eq σ hσ hs)

theorem small_lo (s : St) : (small s).lo = (List.range 37).map fun i => cf s.lo i / 2 ^ 64 := rfl
theorem small_hi (s : St) : (small s).hi = (List.range 37).map fun i => cf s.hi i / 2 ^ 64 + 1 := rfl
theorem small_T (s : St) : (small s).T
    = (sumN 60 (fun i => if i < 37 then 0 else cf s.hi i * cf tW i) / ONE + 1 + s.T) / 2 ^ 64 + 1 := rfl

theorem small_ok {f : ℕ → ℝ} (fpos : ∀ i, 0 ≤ f i) (gf : Gd (pw σ) f) {s : St} (h : Ok σ 60 f s) : Num.Ok σ 37 f (small s) := by
  obtain ⟨len, lo, hi, hT⟩ := h
  have O := O; have O6 := Num.O
  change nr (pw σ) (Num.tl 60 f) * ONE ≤ s.T at hT
  have OO : (0 : ℝ) < (ONE : ℝ) * ONE := mul_pos O O
  have e64 : (ONE : ℝ) = Num.ONE * 2 ^ 64 := by
    have : ONE = Num.ONE * 2 ^ 64 := by decide +kernel
    rw [this, Nat.cast_mul, Nat.cast_pow]; norm_num only
  have p64 : (0 : ℝ) < 2 ^ 64 := by positivity
  have p0 := fun l => pw_pos hσ l
  have dn : ∀ x : ℕ, ((x / 2 ^ 64 : ℕ) : ℝ) * 2 ^ 64 ≤ x := fun x => by exact_mod_cast Nat.div_mul_le_self x (2 ^ 64)
  have up : ∀ x : ℕ, (x : ℝ) ≤ ((x / 2 ^ 64 + 1 : ℕ) : ℝ) * 2 ^ 64 := fun x => by
    have := Nat.lt_div_mul_add (a := x) (b := 2 ^ 64) (by norm_num)
    have : x ≤ (x / 2 ^ 64 + 1) * 2 ^ 64 := by rw [add_mul]; omega
    exact_mod_cast this
  refine ⟨by rw [small_hi, List.length_map, List.length_range], fun i => ?_, fun i hi' => ?_, ?_⟩
  · rw [small_lo, Num.cf_range]; split_ifs
    · refine le_of_mul_le_mul_right ((dn _).trans ((lo i).trans_eq ?_)) p64
      rw [e64]; ring
    · have := fpos i; simp only [Nat.cast_zero]; positivity
  · rw [small_hi, Num.cf_range, if_pos hi']
    refine le_of_mul_le_mul_right (le_trans ?_ ((hi i (by omega)).trans (up _))) p64
    rw [e64]; exact le_of_eq (by ring)
  · -- the rest
    have g60 := Num.Gd_mono p0 (Num.tl_abs 60 f) gf
    have split : Num.tl 37 f = Num.hd 60 (Num.tl 37 f) + Num.tl 60 f := by
      funext l; change Num.tl 37 f l = Num.hd 60 (Num.tl 37 f) l + Num.tl 60 f l
      unfold Num.hd Num.tl
      by_cases h1 : l < 60
      · rw [if_pos h1, if_pos h1, add_zero]
      · rw [if_neg h1, if_neg h1, if_neg (by omega), zero_add]
    set S := sumN 60 (fun i => if i < 37 then 0 else cf s.hi i * cf tW i) with hS
    have a1 := Num.size_fin (w := pw σ) (f := Num.hd 60 (Num.tl 37 f)) (n := 60)
      (r := fun i => if i < 37 then 0 else cf s.hi i * cf tW i) (c := (ONE : ℝ) * ONE) (b := (S : ℝ) / (ONE * ONE)) p0
      (fun m hm => by unfold Num.hd; rw [if_neg (by omega)]) OO (fun m hm => by
        unfold Num.hd Num.tl; rw [if_pos hm]
        split_ifs with h1
        · simp
        · rw [abs_of_nonneg (fpos m)]; push_cast
          have h3 := tW_up m (by rw [tW, length_pTab]; omega)
          calc pw σ m * f m * (ONE * ONE) = (f m * ONE) * (ONE * σ ^ m) := by unfold pw; ring
            _ ≤ _ := mul_le_mul (hi m hm) h3 (mul_nonneg O.le (by positivity)) (Nat.cast_nonneg _))
      (by rw [div_mul_cancel₀ _ OO.ne'])
    have a2 : nr (pw σ) (Num.tl 37 f) ≤ (S : ℝ) / (ONE * ONE) + nr (pw σ) (Num.tl 60 f) := by
      conv_lhs => rw [split]
      exact (nr_add_le p0 a1.1 g60).trans (by linarith [a1.2])
    have a3 : nr (pw σ) (Num.tl 37 f) * ONE ≤ ((S / ONE + 1 + s.T : ℕ) : ℝ) := by
      have t := mul_le_mul_of_nonneg_right a2 O.le
      have u : (S : ℝ) / ONE ≤ ((S / ONE + 1 : ℕ) : ℝ) := div_up _ _ one_pos
      rw [add_mul] at t
      have e : (S : ℝ) / (ONE * ONE) * ONE = S / ONE := by rw [← div_div, div_mul_cancel₀ _ O.ne']
      rw [e] at t; push_cast at u ⊢; linarith
    rw [small_T, ← hS]
    refine le_of_mul_le_mul_right (le_trans ?_ (a3.trans (up _))) p64
    rw [e64]; exact le_of_eq (by ring)

/-- the spins 1, 0 (twenty times), -1 -/
def wide : Fin 22 → ℝ := fun i => if i.val = 0 then 1 else if i.val = 21 then -1 else 0

theorem wide_sq (i : Fin 22) : wide i ^ 2 = ((if i.val = 0 ∨ i.val = 21 then 1 else 0 : ℕ) : ℝ) := by
  unfold wide
  by_cases h1 : i.val = 0
  · rw [if_pos h1, if_pos (Or.inl h1)]; norm_num
  · by_cases h2 : i.val = 21
    · rw [if_neg h1, if_pos h2, if_pos (Or.inr h2)]; norm_num
    · rw [if_neg h1, if_neg h2, if_neg (by tauto)]; norm_num

theorem wide_flip (i : Fin 22) : wide (Num.rev 22 i) = -wide i := by
  have hv : (Num.rev 22 i).val = 21 - i.val := by unfold Num.rev; rw [Fin.revPerm_apply, Fin.val_rev]; omega
  have := i.isLt
  unfold wide; rw [hv]
  by_cases h1 : i.val = 0
  · rw [if_neg (by omega), if_pos (by omega), if_pos h1]
  · by_cases h2 : i.val = 21
    · rw [if_pos (by omega), if_neg h1, if_pos h2]; norm_num
    · rw [if_neg (by omega), if_neg (by omega), if_neg h1, if_neg h2]; norm_num

theorem good_wide : wide_warm_25.ok ≠ 0 ∧ wide_cold_25.ok ≠ 0 ∧ Num.Good (small wide_warm_25) (small wide_cold_25) := by
  decide +kernel

/-- **The wide magnet has a critical temperature, and its orbit reaches the region after 73 doublings.** -/
theorem wide_critical {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) : ∃ β : ℝ, 3.64082730096334648278 ≤ β
    ∧ β ≤ 3.64082730096334650819 ∧ ∀ n, (Num.frame h0 h).In (hh κ wide β (73 + n)) := by
  obtain ⟨ok1, ok2, good⟩ := good_wide
  have ok : ∀ b : ℕ, 0 < b → b ≤ 364082730096334650819 → (run 22 (fun i => if i = 0 ∨ i = 21 then 1 else 0) b).ok ≠ 0 →
      Num.Ok σ 37 (hh κ wide ((b : ℝ) / 100000000000000000000) 73)
        (small (run 22 (fun i => if i = 0 ∨ i = 21 then 1 else 0) b)) := by
    intro b hb hb2 hok
    set β : ℝ := (b : ℝ) / 100000000000000000000 with hβ
    have p : 0 < β := by have : (0 : ℝ) < b := by exact_mod_cast hb
                         positivity
    refine small_ok (Num.hh_nonneg h0 wide p.le 73) (Num.hh_good h0 wide p.le 73) ?_
    exact iter_ok h0 hσ (hs h0 h) (tab h0 h) 73 (fun n => hh κ wide β n) _ (Num.hh_zero wide β)
      (Num.hh_nonneg h0 wide p.le) (Num.hh_good h0 wide p.le)
      (fun n => hh_succ h0 hσ (hs h0 h) wide (Num.rev 22) wide_flip p.le n)
      (start_ok (by norm_num) wide _ wide_sq b (fun i _ => by split_ifs <;> omega)) hok
  obtain ⟨β, h1, h2, h3⟩ := Num.certificate_of h0 h (by norm_num) wide (Num.rev 22) wide_flip
    (β₁ := ((364082730096334648278 : ℕ) : ℝ) / 100000000000000000000)
    (β₂ := ((364082730096334650819 : ℕ) : ℝ) / 100000000000000000000) (by positivity) (by norm_num) 73
    (ok _ (by norm_num) (by norm_num) (by rw [wide_warm]; exact ok1))
    (ok _ (by norm_num) (by norm_num) (by rw [wide_cold]; exact ok2))
    (by rw [wide_warm, wide_cold]; exact good)
  exact ⟨β, le_trans (by norm_num) h1, h2.trans (by norm_num), h3⟩

end Dyson.Big

end

/-! ## 45. NEW. Comparison near zero -/

section

/-! ### Comparison near zero and at the level 0 -/

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson.Ord

section
variable {ι : Type} [Fintype ι] [Nonempty ι] {κ β : ℝ} (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (a : ι → ℝ) (n : ℕ)

omit [Nonempty ι] in
theorem Ps_zero : Ps κ a β n 0 = mom κ a β n 0 := by unfold Ps mom; simp

include hκ hβ

omit [Nonempty ι] [Fintype ι] in
theorem sq_arg (t : ℝ) (x : Conf ι n) : (t * (sc κ β n * spin a n x)) ^ 2 / 2 = t ^ 2 * (β * κ ^ n * spin a n x ^ 2 / 2) := by
  have s : sc κ β n ^ 2 = β * κ ^ n := Real.sq_sqrt (by positivity)
  rw [mul_pow, mul_pow, s]; ring

omit [Nonempty ι] in
theorem Ps_low (t : ℝ) : mom κ a β n 0 + t ^ 2 * mom κ a β n 1 ≤ Ps κ a β n t := by
  unfold Ps mom; rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have h := sum_le_hasSum (range 2) (fun l _ => by rw [pow_mul]; positivity) (Real.hasSum_cosh (t * (sc κ β n * spin a n x)))
  norm_num [sum_range_succ, Nat.factorial] at h
  rw [sq_arg hκ hβ a n t x] at h
  have := mul_le_mul_of_nonneg_left h (Real.exp_pos (β * bond κ a n x)).le
  norm_num; nlinarith

omit [Nonempty ι] in
/-- an upper bound for the rest -/
theorem Ps_up {t : ℝ} (ht : t ^ 2 ≤ 1) : Ps κ a β n t ≤ mom κ a β n 0 + t ^ 2 * mom κ a β n 1
    + t ^ 4 * ∑ x : Conf ι n, Real.exp (β * bond κ a n x) * Real.exp (β * κ ^ n * spin a n x ^ 2 / 2) := by
  unfold Ps mom; rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have h := Real.cosh_le_exp_half_sq (t * (sc κ β n * spin a n x))
  rw [sq_arg hκ hβ a n t x] at h
  set X := β * κ ^ n * spin a n x ^ 2 / 2 with hX
  have X0 : 0 ≤ X := by positivity
  have t0 : 0 ≤ t ^ 2 := sq_nonneg t
  have key : Real.exp (t ^ 2 * X) ≤ 1 + t ^ 2 * X + t ^ 4 * Real.exp X := by
    have H1 := (hasSum_nat_add_iff' 2).2 (hasSum_exp (t ^ 2 * X))
    have H2 := (hasSum_nat_add_iff' 2).2 (hasSum_exp X)
    have le := hasSum_le (fun l => ?_) H1 (H2.mul_left (t ^ 4))
    · norm_num [sum_range_succ] at le
      have : 0 ≤ t ^ 4 := by positivity
      nlinarith
    · rw [mul_pow, mul_div_assoc, show t ^ 4 = (t ^ 2) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one t0 ht (by omega)) (by positivity)
  have := mul_le_mul_of_nonneg_left (h.trans key) (Real.exp_pos (β * bond κ a n x)).le
  norm_num; nlinarith

end

section
variable {ι ι' : Type} [Fintype ι] [Fintype ι'] [Nonempty ι] [Nonempty ι'] {κ β β' : ℝ} (hκ : 0 ≤ κ) (hβ : 0 ≤ β)
  (hβ' : 0 ≤ β') (a : ι → ℝ) (a' : ι' → ℝ) (n n' : ℕ)
include hκ hβ hβ'

/-- The first moments decide the order near zero. -/
theorem near_zero (h : hh κ a β n 1 < hh κ a' β' n' 1) :
    ∃ t₀ > 0, ∀ t, 0 < t → t < t₀ → Ps κ a β n t * Ps κ a' β' n' 0 < Ps κ a' β' n' t * Ps κ a β n 0 := by
  have m0 := mom_zero_pos κ a β n; have m0' := mom_zero_pos κ a' β' n'
  set E := ∑ x : Conf ι n, Real.exp (β * bond κ a n x) * Real.exp (β * κ ^ n * spin a n x ^ 2 / 2)
  have E0 : 0 ≤ E := sum_nonneg fun x _ => by positivity
  have d : 0 < mom κ a' β' n' 1 * mom κ a β n 0 - mom κ a β n 1 * mom κ a' β' n' 0 := by
    change 1 / mom κ a β n 0 * mom κ a β n 1 < 1 / mom κ a' β' n' 0 * mom κ a' β' n' 1 at h
    rw [one_div_mul_eq_div, one_div_mul_eq_div, div_lt_div_iff₀ m0 m0'] at h; linarith
  set δ := mom κ a' β' n' 1 * mom κ a β n 0 - mom κ a β n 1 * mom κ a' β' n' 0
  have D : 0 < E * mom κ a' β' n' 0 + 1 := by positivity
  refine ⟨min 1 (δ / (E * mom κ a' β' n' 0 + 1)), lt_min one_pos (div_pos d D), fun t t0 tt => ?_⟩
  have t1 : t < 1 := tt.trans_le (min_le_left _ _)
  have t2 : t * (E * mom κ a' β' n' 0 + 1) < δ := (lt_div_iff₀ D).1 (tt.trans_le (min_le_right _ _))
  have u := Ps_up hκ hβ a n (t := t) (by nlinarith)
  have l := Ps_low hκ hβ' a' n' t
  rw [Ps_zero, Ps_zero]
  have p2 : 0 < t ^ 2 := by positivity
  have sm : t ^ 2 * (E * mom κ a' β' n' 0) < δ := by
    have : t ^ 2 * (E * mom κ a' β' n' 0) ≤ t * (E * mom κ a' β' n' 0) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    nlinarith
  have a1 := mul_le_mul_of_nonneg_right u m0'.le
  have a2 := mul_le_mul_of_nonneg_right l m0.le
  have a3 := mul_lt_mul_of_pos_left sm p2
  have e : t ^ 2 * δ = (mom κ a' β' n' 0 + t ^ 2 * mom κ a' β' n' 1) * mom κ a β n 0
      - (mom κ a β n 0 + t ^ 2 * mom κ a β n 1) * mom κ a' β' n' 0 := by simp only [δ]; ring
  have e4 : t ^ 2 * (t ^ 2 * (E * mom κ a' β' n' 0)) = t ^ 4 * E * mom κ a' β' n' 0 := by ring
  rw [e, e4] at a3
  nlinarith

/-- If a quotient that rises first and falls then falls at the beginning, it falls everywhere. -/
theorem rise_of_hump (h : HumpOn (Ps κ a β n) (Ps κ a' β' n')) (h1 : hh κ a β n 1 < hh κ a' β' n' 1) :
    RiseOn (Ps κ a' β' n') (Ps κ a β n) := by
  obtain ⟨t₀, t0, near⟩ := near_zero hκ hβ hβ' a a' n n' h1
  have p := Ps_pos (κ := κ) (β := β) a n; have p' := Ps_pos (κ := κ) (β := β') a' n'
  let ρ : ℝ → ℝ := fun t => Ps κ a β n t / Ps κ a' β' n' t
  have cρ : Continuous ρ := (Ps_continuous a n).div (Ps_continuous a' n') fun t => (p' t).ne'
  have small : ∀ t, 0 < t → t < t₀ → ρ t < ρ 0 := fun t t1 t2 => by
    simp only [ρ]; rw [div_lt_div_iff₀ (p' _) (p' _)]; linarith [near t t1 t2]
  have hump : ∀ x y z, 0 < x → x < y → y < z → ∀ C, C ≤ ρ x → C ≤ ρ z → C ≤ ρ y := fun x y z x0 xy yz C c1 c3 =>
    (le_div_iff₀ (p' _)).2 (h x0 xy yz C ((le_div_iff₀ (p' _)).1 c1) ((le_div_iff₀ (p' _)).1 c3))
  have lim : ∀ C, C < ρ 0 → ∀ r > 0, ∃ s, 0 < s ∧ s < r ∧ C < ρ s := by
    intro C hC r hr
    have ev := (cρ.tendsto 0).eventually (lt_mem_nhds hC)
    obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff.1 ev
    have m0 : 0 < min ε r := lt_min e0 hr
    refine ⟨min ε r / 2, by linarith, by linarith [min_le_right ε r], he ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith [min_le_left ε r]
  -- below its value at zero
  have low : ∀ y, 0 < y → ρ y < ρ 0 := by
    intro y y0
    by_contra! hc
    have m0 : 0 < min t₀ y := lt_min t0 y0
    set s := min t₀ y / 2 with hs
    have s0 : 0 < s := by linarith
    have s1 := small s s0 (by linarith [min_le_left t₀ y])
    obtain ⟨r, r0, rs, hr⟩ := lim _ s1 s s0
    have := hump r s y r0 rs (by linarith [min_le_right t₀ y]) (min (ρ r) (ρ 0)) (min_le_left _ _) ((min_le_right _ _).trans hc)
    exact absurd this (not_le.2 (lt_min hr s1))
  intro x y x0 xy
  rcases xy.eq_or_lt with rfl | xy
  · exact le_of_eq rfl
  have key : ρ y ≤ ρ x := by
    by_contra! hc
    obtain ⟨r, r0, rx, hr⟩ := lim (max (ρ x) (ρ y)) (max_lt (low x x0) (low y (x0.trans xy))) x x0
    have := hump r x y r0 rx xy (ρ y) ((le_max_right _ _).trans hr.le) le_rfl
    linarith
  have := (div_le_div_iff₀ (p' _) (p' _)).1 key
  linarith

/-- An ordered pair has ordered first moments. -/
theorem first_of_rise (h : RiseOn (Ps κ a' β' n') (Ps κ a β n)) : hh κ a β n 1 ≤ hh κ a' β' n' 1 := by
  by_contra! hc
  obtain ⟨t₀, t0, near⟩ := near_zero hκ hβ' hβ a' a n' n hc
  have n1 := near (t₀ / 2) (by linarith) (by linarith)
  have t : Ps κ a' β' n' 0 * Ps κ a β n (t₀ / 2) ≤ Ps κ a' β' n' (t₀ / 2) * Ps κ a β n 0 := by
    refine le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ))
      (f := fun s => Ps κ a' β' n' s * Ps κ a β n (t₀ / 2)) (g := fun s => Ps κ a' β' n' (t₀ / 2) * Ps κ a β n s) ?_ ?_ ?_
    · exact (((Ps_continuous a' n').mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
    · exact ((continuous_const.mul (Ps_continuous a n)).tendsto 0).mono_left nhdsWithin_le_nhds
    · have : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioo 0 (t₀ / 2) := Ioo_mem_nhdsGT (by linarith)
      filter_upwards [this] with s hs using h hs.1 hs.2.le
  linarith

omit hκ hβ hβ' in
/-- the values lie in order, after division by the value at zero -/
theorem value_of_rise (h : RiseOn (Ps κ a' β' n') (Ps κ a β n)) (t : ℝ) :
    Ps κ a β n t / Ps κ a β n 0 ≤ Ps κ a' β' n' t / Ps κ a' β' n' 0 := by
  have p := Ps_pos (κ := κ) (β := β) a n; have p' := Ps_pos (κ := κ) (β := β') a' n'
  rw [div_le_div_iff₀ (p _) (p' _)]
  have key : ∀ t > 0, Ps κ a β n t * Ps κ a' β' n' 0 ≤ Ps κ a' β' n' t * Ps κ a β n 0 := by
    intro t t0
    refine le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ))
      (f := fun s => Ps κ a β n t * Ps κ a' β' n' s) (g := fun s => Ps κ a' β' n' t * Ps κ a β n s) ?_ ?_ ?_
    · exact ((continuous_const.mul (Ps_continuous a' n')).tendsto 0).mono_left nhdsWithin_le_nhds
    · exact ((continuous_const.mul (Ps_continuous a n)).tendsto 0).mono_left nhdsWithin_le_nhds
    · have : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioo 0 t := Ioo_mem_nhdsGT t0
      filter_upwards [this] with s hs
      have := h hs.1 hs.2.le; linarith
  rcases eq_or_ne t 0 with rfl | hne
  · exact le_of_eq (mul_comm _ _)
  · have := key |t| (abs_pos.2 hne); rwa [Ps_abs, Ps_abs] at this

end
end Dyson.Ord

end

/-! ## 46. NEW. Comparison of single atoms -/

section

/-! ### The start: one atom -/

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson.Ord

section
variable {ι : Type} [Fintype ι]

/-- the even moments of one atom -/
noncomputable def at0 (a : ι → ℝ) (β : ℝ) (l : ℕ) : ℝ := ∑ i, (β * a i ^ 2) ^ l

theorem at0_zero (a : ι → ℝ) (β : ℝ) : at0 a β 0 = Fintype.card ι := by unfold at0; simp

theorem at0_nonneg (a : ι → ℝ) {β : ℝ} (hβ : 0 ≤ β) (l : ℕ) : 0 ≤ at0 a β l := by unfold at0; positivity

theorem lev0 (κ : ℝ) (a : ι → ℝ) {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) :
    HasSum (fun l : ℕ => 1 / (2 * l)! * t ^ (2 * l) * at0 a β l) (Ps κ a β 0 t) := by
  have H := hasSum_sum (s := (univ : Finset ι)) fun i _ => Real.hasSum_cosh (t * (sc κ β 0 * a i))
  have e : Ps κ a β 0 t = ∑ i, Real.cosh (t * (sc κ β 0 * a i)) := by
    unfold Ps; change ∑ x : ι, Real.exp (β * 0) * Real.cosh (t * (sc κ β 0 * a x)) = _
    simp
  rw [e]
  refine H.congr_fun ?_ |> fun h => h
  intro l
  unfold at0; rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have s : sc κ β 0 ^ 2 = β := by unfold sc; rw [Real.sq_sqrt (by simpa using hβ)]; simp
  have e2 : (t * (sc κ β 0 * a i)) ^ (2 * l) = t ^ (2 * l) * ((sc κ β 0 ^ 2) ^ l * (a i ^ 2) ^ l) := by ring
  rw [e2, s, mul_pow]; ring

theorem two_atom {b : ℝ} (l : ℕ) : at0 (![1, -1] : Fin 2 → ℝ) b l = 2 * b ^ l := by
  unfold at0; rw [Fin.sum_univ_two]; simp; ring

theorem wide_atom (b : ℝ) : ∀ l : ℕ, l ≠ 0 → at0 Big.wide b l = 2 * b ^ l := by
  intro l hl
  unfold at0
  have e : ∀ i : Fin 22, (b * Big.wide i ^ 2) ^ l = if i = 0 ∨ i = 21 then b ^ l else 0 := by
    intro i
    rw [Big.wide_sq]
    have : (i.val = 0 ∨ i.val = 21) ↔ (i = 0 ∨ i = 21) := by simp only [Fin.ext_iff]; rfl
    by_cases h : i = 0 ∨ i = 21
    · rw [if_pos (this.2 h), if_pos h]; simp
    · rw [if_neg (fun hh => h (this.1 hh)), if_neg h]; simp [hl]
  rw [sum_congr rfl fun i _ => e i]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [Fin.ext_iff, Fin.val_succ, Fin.val_zero]
  norm_num [Fin.val_ofNat]
  ring

/-- weighted means of powers -/
theorem pow_between {x : ℝ} (hx : 0 ≤ x) {i j k : ℕ} (ij : i < j) (jk : j < k) :
    x ^ j ≤ ((k : ℝ) - j) / (k - i) * x ^ i + (1 - ((k : ℝ) - j) / (k - i)) * x ^ k := by
  have h1 : (i : ℝ) < j := by exact_mod_cast ij
  have h2 : (j : ℝ) < k := by exact_mod_cast jk
  have d : (0 : ℝ) < k - i := by linarith
  have θ0 : 0 ≤ ((k : ℝ) - j) / (k - i) := div_nonneg (by linarith) d.le
  have θ1 : ((k : ℝ) - j) / (k - i) ≤ 1 := by rw [div_le_one d]; linarith
  rcases hx.eq_or_lt with rfl | hx
  · rw [zero_pow (by omega : j ≠ 0), zero_pow (by omega : k ≠ 0), mul_zero, add_zero]
    exact mul_nonneg θ0 (by positivity)
  · have c := cvx (Real.log x) (i : ℝ) k θ0 θ1
    rw [show ((k : ℝ) - j) / (k - i) * i + (1 - ((k : ℝ) - j) / (k - i)) * k = j by field_simp; ring] at c
    have e : ∀ l : ℕ, Real.exp (Real.log x * l) = x ^ l := fun l => by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log hx]
    rwa [e, e, e] at c

variable (κ : ℝ) (a : ι → ℝ) {β : ℝ} (hβ : 0 ≤ β)
include hβ

/-- **The magnet with the spins 1, -1 lies below every other one.** -/
theorem hump_ising {b : ℝ} (hb : 0 < b) : HumpOn (Ps κ (![1, -1] : Fin 2 → ℝ) b 0) (Ps κ a β 0) := by
  refine Hump.series (A := at0 (![1, -1] : Fin 2 → ℝ) b) (B := at0 a β) ?_ (w := fun l => 1 / (2 * l)!) (fun l => by positivity)
    (fun t _ => lev0 κ _ hb.le t) (fun t _ => lev0 κ a hβ t)
  intro i j k ij jk C h1 h3
  rw [two_atom] at h1 h3 ⊢
  rcases le_or_gt C 0 with hC | hC
  · have := at0_nonneg a hβ j; have : 0 < 2 * b ^ j := by positivity
    nlinarith
  have q : ∀ l, C * at0 a β l ≤ 2 * b ^ l ↔ C * ∑ i, (β * a i ^ 2 / b) ^ l ≤ 2 := by
    intro l
    have p : 0 < b ^ l := by positivity
    have e : at0 a β l = (∑ i, (β * a i ^ 2 / b) ^ l) * b ^ l := by
      unfold at0; rw [sum_mul]; refine sum_congr rfl fun i _ => ?_
      rw [div_pow, div_mul_cancel₀ _ p.ne']
    rw [e, ← mul_assoc, mul_le_mul_iff_left₀ p]
  rw [q] at h1 h3 ⊢
  have h1' : (i : ℝ) < j := by exact_mod_cast ij
  have h2' : (j : ℝ) < k := by exact_mod_cast jk
  have d : (0 : ℝ) < k - i := by linarith
  have θ0 : 0 ≤ ((k : ℝ) - j) / (k - i) := div_nonneg (by linarith) d.le
  have θ1 : ((k : ℝ) - j) / (k - i) ≤ 1 := by rw [div_le_one d]; linarith
  set θ := ((k : ℝ) - j) / (k - i) with hθ
  have t : ∑ i, (β * a i ^ 2 / b) ^ j ≤ θ * ∑ x, (β * a x ^ 2 / b) ^ i + (1 - θ) * ∑ x, (β * a x ^ 2 / b) ^ k := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun x _ => pow_between (by positivity) ij jk
  have t2 := mul_le_mul_of_nonneg_left t hC.le
  have t3 := mul_le_mul_of_nonneg_left h1 θ0
  have t4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1 - θ)
  nlinarith

/-- **The wide magnet lies above every magnet with not too large spins.** -/
theorem hump_wide {b : ℝ} (hb : 0 < b) (hm : ∀ i, β * a i ^ 2 ≤ b) : HumpOn (Ps κ a β 0) (Ps κ Big.wide b 0) := by
  refine Hump.series (A := at0 a β) (B := at0 Big.wide b) ?_ (w := fun l => 1 / (2 * l)!) (fun l => by positivity)
    (fun t _ => lev0 κ a hβ t) (fun t _ => lev0 κ _ hb.le t)
  have wd := wide_atom b
  intro i j k ij jk C _ h3
  rw [wd k (by omega)] at h3
  rw [wd j (by omega)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt jk
  have pd : 0 < b ^ (d + 1) := by positivity
  have t : at0 a β (j + d + 1) ≤ at0 a β j * b ^ (d + 1) := by
    unfold at0; rw [sum_mul]
    refine sum_le_sum fun x _ => ?_
    rw [add_assoc, pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hm x) _) (by positivity)
  have t2 := h3.trans t
  rw [add_assoc, pow_add] at t2
  refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) t2) pd
  ring

/-- Enough mean square: colder than the magnet with the spins 1, -1 at `b`. -/
theorem rise_ising {b : ℝ} (hb : 0 < b) (hm : b * Fintype.card ι ≤ β * ∑ i, a i ^ 2) :
    RiseOn (Ps κ a β 0) (Ps κ (![1, -1] : Fin 2 → ℝ) b 0) := by
  have two_pos : ∀ l, 0 < at0 (![1, -1] : Fin 2 → ℝ) b l := fun l => by rw [two_atom]; positivity
  refine Rise.series (A := at0 a β) (B := at0 (![1, -1] : Fin 2 → ℝ) b) ?_ two_pos (w := fun l => 1 / (2 * l)!)
    (fun l => by positivity) (fun t _ => Ps_pos _ 0 t) (fun t _ => lev0 κ a hβ t) (fun t _ => lev0 κ _ hb.le t)
  let c : ℕ → ℝ := fun l => ∑ i, (β * a i ^ 2 / b) ^ l
  have e : ∀ l, at0 a β l = c l * b ^ l := by
    intro l
    simp only [c]; unfold at0; rw [sum_mul]; refine sum_congr rfl fun i _ => ?_
    rw [div_pow, div_mul_cancel₀ _ (by positivity)]
  have first : 0 ≤ ∑ i, (β * a i ^ 2 / b - 1) := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, sub_nonneg, ← sum_div, ← mul_sum, le_div_iff₀ hb]
    linarith
  have mono : Monotone c := monotone_nat_of_le_succ fun l => by
    simp only [c]; rw [← sub_nonneg, ← sum_sub_distrib]
    refine first.trans (sum_le_sum fun i _ => ?_)
    set x := β * a i ^ 2 / b
    have x0 : 0 ≤ x := by positivity
    have : 0 ≤ (x ^ l - 1) * (x - 1) := by
      rcases le_total 1 x with h | h
      · exact mul_nonneg (sub_nonneg.2 (one_le_pow₀ h)) (by linarith)
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (pow_le_one₀ x0 h)) (by linarith)
    rw [pow_succ]; linarith
  intro i j ij
  rw [e, e, two_atom, two_atom]
  have := mul_le_mul_of_nonneg_right (mono ij) (by positivity : 0 ≤ b ^ i * (2 * b ^ j))
  linarith

/-- Small spins: warmer than the magnet with the spins 1, -1 at `b`. -/
theorem ising_rise [Nonempty ι] {b : ℝ} (hb : 0 < b) (hm : ∀ i, β * a i ^ 2 ≤ b) (h0 : 0 < β * ∑ i, a i ^ 2) :
    RiseOn (Ps κ (![1, -1] : Fin 2 → ℝ) b 0) (Ps κ a β 0) := by
  have ap : ∀ l, 0 < at0 a β l := fun l => by
    unfold at0
    rw [mul_sum] at h0
    obtain ⟨i, -, hi⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ : ι => (0 : ℝ)) (g := fun i => β * a i ^ 2) (by simpa using h0)
    exact sum_pos' (fun x _ => by positivity) ⟨i, mem_univ i, pow_pos hi l⟩
  refine Rise.series (A := at0 (![1, -1] : Fin 2 → ℝ) b) (B := at0 a β) ?_ ap (w := fun l => 1 / (2 * l)!)
    (fun l => by positivity) (fun t _ => Ps_pos _ 0 t) (fun t _ => lev0 κ _ hb.le t) (fun t _ => lev0 κ a hβ t)
  intro i j ij
  rw [two_atom, two_atom]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ij
  have t : at0 a β (i + d) ≤ at0 a β i * b ^ d := by
    unfold at0; rw [sum_mul]
    refine sum_le_sum fun x _ => ?_
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hm x) _) (by positivity)
  have := mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 2 * b ^ i)
  calc _ ≤ _ := this
    _ = _ := by rw [pow_add]; ring

end
end Dyson.Ord

end

/-! ## 47. NEW. From ordered quotients to a small distance -/

section

/-! ### From ordered quotients to a small distance -/

open Finset Filter Topology MeasureTheory
open scoped BigOperators Nat

namespace Dyson.Ord

section
variable {ι : Type} [Fintype ι] [Nonempty ι] {κ β : ℝ} (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (a : ι → ℝ) (n : ℕ)
include hκ hβ

/-- The generating function of the moments is a Gaussian integral over the quotient `Ps / Ps 0`. -/
theorem phi_eq {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun v => Real.exp (-v ^ 2 / 2) * (Ps κ a β n (Real.sqrt s * v) / Ps κ a β n 0))
      ∧ HasSum (fun l => s ^ l * hh κ a β n l)
        ((Real.sqrt (2 * Real.pi))⁻¹ * ∫ v, Real.exp (-v ^ 2 / 2) * (Ps κ a β n (Real.sqrt s * v) / Ps κ a β n 0)) := by
  have m0 := mom_zero_pos κ a β n
  have q : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have G := fun z : ℝ => gauss 0 z
  simp only [zero_mul, Real.cosh_zero, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Real.exp_zero] at G
  have e : (fun v => Real.exp (-v ^ 2 / 2) * (Ps κ a β n (Real.sqrt s * v) / Ps κ a β n 0))
      = fun v => ∑ x : Conf ι n, Real.exp (β * bond κ a n x) / mom κ a β n 0
        * (Real.exp (-v ^ 2 / 2) * Real.cosh (Real.sqrt s * (sc κ β n * spin a n x) * v)) := by
    funext v
    rw [Ps_zero]; unfold Ps; rw [sum_div, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [show Real.sqrt s * v * (sc κ β n * spin a n x) = Real.sqrt s * (sc κ β n * spin a n x) * v by ring]; ring
  rw [e]
  have I : ∀ x ∈ (univ : Finset (Conf ι n)), Integrable fun v => Real.exp (β * bond κ a n x) / mom κ a β n 0
      * (Real.exp (-v ^ 2 / 2) * Real.cosh (Real.sqrt s * (sc κ β n * spin a n x) * v)) := fun x _ => (G _).1.const_mul _
  refine ⟨integrable_finsetSum _ I, ?_⟩
  rw [integral_finsetSum _ I]
  have H := (hasSum_sum (s := (univ : Finset (Conf ι n))) fun x _ =>
    (hasSum_exp (s * (β * κ ^ n * spin a n x ^ 2 / 2))).mul_left (Real.exp (β * bond κ a n x))).div_const (mom κ a β n 0)
  have e2 : (Real.sqrt (2 * Real.pi))⁻¹ * ∑ x : Conf ι n, ∫ v, Real.exp (β * bond κ a n x) / mom κ a β n 0
      * (Real.exp (-v ^ 2 / 2) * Real.cosh (Real.sqrt s * (sc κ β n * spin a n x) * v))
      = (∑ x : Conf ι n, Real.exp (β * bond κ a n x) * Real.exp (s * (β * κ ^ n * spin a n x ^ 2 / 2))) / mom κ a β n 0 := by
    rw [mul_sum, sum_div]; refine sum_congr rfl fun x _ => ?_
    rw [integral_const_mul, (G _).2, sq_arg hκ hβ a n (Real.sqrt s) x, Real.sq_sqrt hs]
    field_simp
  rw [e2]
  refine H.congr_fun ?_ |> fun h => h
  intro l
  change s ^ l * (1 / mom κ a β n 0 * mom κ a β n l) = _
  unfold mom; rw [sum_div, mul_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_pow]; ring

end

/-- Ordered quotients give ordered generating functions. -/
theorem phi_le {ι ι' : Type} [Fintype ι] [Fintype ι'] [Nonempty ι] [Nonempty ι'] {κ β β' : ℝ} (hκ : 0 ≤ κ) (hβ : 0 ≤ β)
    (hβ' : 0 ≤ β') (a : ι → ℝ) (a' : ι' → ℝ) (n : ℕ) (h : RiseOn (Ps κ a' β' n) (Ps κ a β n)) {s : ℝ} (hs : 0 ≤ s) :
    ∑' l, s ^ l * hh κ a β n l ≤ ∑' l, s ^ l * hh κ a' β' n l := by
  obtain ⟨i1, s1⟩ := phi_eq hκ hβ a n hs
  obtain ⟨i2, s2⟩ := phi_eq hκ hβ' a' n hs
  rw [s1.tsum_eq, s2.tsum_eq]
  refine mul_le_mul_of_nonneg_left (integral_mono i1 i2 fun v => ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (value_of_rise a a' n n h _) (Real.exp_pos _).le

/-- Sequences of numbers `≥ 0` whose generating functions converge on an interval converge in the norm. -/
theorem scheffe {σ : ℝ} (hσ : 1 ≤ σ) {G : ℕ → ℕ → ℝ} {g : ℕ → ℝ} (G0 : ∀ n l, 0 ≤ G n l) (g0 : ∀ l, 0 ≤ g l)
    (hG : ∀ n, Gd (pw σ) (G n)) (hg : Gd (pw σ) g)
    (lim : ∀ s, 0 ≤ s → s ≤ σ → Tendsto (fun n => ∑' l, s ^ l * G n l) atTop (𝓝 (∑' l, s ^ l * g l))) :
    Tendsto (fun n => nr (pw σ) (G n - g)) atTop (𝓝 0) := by
  have p0 := fun l => pw_pos hσ l
  have σ0 : 0 < σ := by linarith
  have sm : ∀ {f : ℕ → ℝ}, (∀ l, 0 ≤ f l) → Gd (pw σ) f → ∀ s, 0 ≤ s → s ≤ σ → Summable fun l => s ^ l * f l := by
    intro f f0 hf s s0 s1
    refine Summable.of_nonneg_of_le (fun l => mul_nonneg (by positivity) (f0 l)) (fun l => ?_) hf
    rw [abs_of_nonneg (f0 l)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0 s1 l) (f0 l)
  have size : ∀ {f : ℕ → ℝ}, (∀ l, 0 ≤ f l) → nr (pw σ) f = ∑' l, σ ^ l * f l := fun f0 => by
    unfold nr; congr 1; funext l; rw [abs_of_nonneg (f0 l)]; rfl
  have dG : ∀ n, Gd (pw σ) (G n - g) := fun n => (hG n).sub p0 hg
  -- a common bound
  set B := 2 * (∑' l, σ ^ l * g l) + 1 with hB
  have bd : ∀ᶠ n in atTop, nr (pw σ) (G n - g) ≤ B := by
    filter_upwards [(lim σ σ0.le le_rfl).eventually_le_const (show _ < (∑' l, σ ^ l * g l) + 1 by linarith)] with n hn
    have := nr_sub_le p0 (hG n) hg
    rw [size (G0 n), size g0] at this; linarith
  -- the coefficients converge
  have coef : ∀ l, Tendsto (fun n => G n l - g l) atTop (𝓝 0) := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
    rw [Metric.tendsto_atTop']
    intro ε e0
    have B0 : 0 < B := by
      have : 0 ≤ ∑' l, σ ^ l * g l := tsum_nonneg fun l => mul_nonneg (by positivity) (g0 l)
      linarith
    set s := min 1 (ε / (2 * B)) with hs
    have s0 : 0 < s := lt_min one_pos (by positivity)
    have s1 : s ≤ 1 := min_le_left _ _
    have s2 : s * B ≤ ε / 2 := by
      have : s ≤ ε / (2 * B) := min_le_right _ _
      calc s * B ≤ ε / (2 * B) * B := mul_le_mul_of_nonneg_right this B0.le
        _ = ε / 2 := by field_simp
    have T : Tendsto (fun n => ((∑' j, s ^ j * G n j) - (∑' j, s ^ j * g j) - ∑ j ∈ range l, s ^ j * (G n j - g j)) / s ^ l)
        atTop (𝓝 0) := by
      have t1 := (lim s s0.le (s1.trans hσ)).sub_const (∑' j, s ^ j * g j)
      rw [sub_self] at t1
      have t2 : Tendsto (fun n => ∑ j ∈ range l, s ^ j * (G n j - g j)) atTop (𝓝 0) := by
        have := tendsto_finsetSum (range l) fun j hj => (ih j (mem_range.1 hj)).const_mul (s ^ j)
        simpa using this
      have t3 := (t1.sub t2).div_const (s ^ l)
      simpa using t3
    have T' := T.eventually (Metric.ball_mem_nhds (0 : ℝ) (by linarith : 0 < ε / 2))
    obtain ⟨N, hN⟩ := (T'.and bd).exists_forall_of_atTop
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2⟩ := hN n hn.le
    rw [Real.dist_eq, sub_zero] at h1
    rw [Real.dist_eq, sub_zero]
    set d : ℕ → ℝ := fun j => G n j - g j with hd
    have sG := sm (G0 n) (hG n) s s0.le (s1.trans hσ)
    have sg := sm g0 hg s s0.le (s1.trans hσ)
    have sd : Summable fun j => s ^ j * d j := by
      have := sG.sub sg; refine this.congr fun j => ?_; simp only [d]; ring
    have e1 : (∑' j, s ^ j * G n j) - (∑' j, s ^ j * g j) = ∑' j, s ^ j * d j := by
      rw [← sG.tsum_sub sg]; congr 1; funext j; simp only [d]; ring
    have e2 := sd.sum_add_tsum_nat_add l
    have sd' : Summable fun j => s ^ (j + l) * d (j + l) := (summable_nat_add_iff (f := fun j => s ^ j * d j) l).2 sd
    have e3 := sd'.tsum_eq_zero_add
    have rest : |∑' j, s ^ (j + 1 + l) * d (j + 1 + l)| ≤ s ^ l * (s * B) := by
      have sa : Summable fun j => pw σ (j + 1 + l) * |d (j + 1 + l)| := by
        have := (summable_nat_add_iff (f := fun j => pw σ j * |d j|) (1 + l)).2 (dG n)
        refine this.congr fun j => ?_; rw [add_assoc]
      have le1 : ∀ j, |s ^ (j + 1 + l) * d (j + 1 + l)| ≤ s ^ l * s * (pw σ (j + 1 + l) * |d (j + 1 + l)|) := by
        intro j
        rw [abs_mul, abs_of_pos (by positivity)]
        have u1 : s ^ (j + 1 + l) ≤ s ^ l * s := by
          rw [show j + 1 + l = j + (l + 1) by omega, pow_add, pow_succ]
          exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ s0.le s1)
        have u2 : 1 ≤ pw σ (j + 1 + l) := by unfold pw; exact one_le_pow₀ hσ
        have a0 := abs_nonneg (d (j + 1 + l))
        calc _ ≤ s ^ l * s * |d (j + 1 + l)| := mul_le_mul_of_nonneg_right u1 a0
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left a0 u2) (by positivity)
      have sb : Summable fun j => |s ^ (j + 1 + l) * d (j + 1 + l)| :=
        Summable.of_nonneg_of_le (fun _ => abs_nonneg _) le1 (sa.mul_left _)
      calc _ ≤ ∑' j, |s ^ (j + 1 + l) * d (j + 1 + l)| := by
            have := norm_tsum_le_tsum_norm (f := fun j => s ^ (j + 1 + l) * d (j + 1 + l)) (by simpa [Real.norm_eq_abs] using sb)
            simpa [Real.norm_eq_abs] using this
        _ ≤ ∑' j, s ^ l * s * (pw σ (j + 1 + l) * |d (j + 1 + l)|) := Summable.tsum_le_tsum le1 sb (sa.mul_left _)
        _ = s ^ l * s * ∑' j, pw σ (j + 1 + l) * |d (j + 1 + l)| := tsum_mul_left
        _ ≤ s ^ l * s * B := by
            refine mul_le_mul_of_nonneg_left (le_trans ?_ h2) (by positivity)
            have := (dG n).sum_add_tsum_nat_add (1 + l)
            have p : 0 ≤ ∑ j ∈ range (1 + l), pw σ j * |(G n - g) j| :=
              sum_nonneg fun j _ => mul_nonneg (p0 j).le (abs_nonneg _)
            have e : (fun j => pw σ (j + 1 + l) * |d (j + 1 + l)|) = fun j => pw σ (j + (1 + l)) * |(G n - g) (j + (1 + l))| := by
              funext j; rw [add_assoc]; rfl
            unfold nr; rw [e]; linarith
        _ = _ := by ring
    have key : d l = ((∑' j, s ^ j * G n j) - (∑' j, s ^ j * g j) - ∑ j ∈ range l, s ^ j * d j) / s ^ l
        - (∑' j, s ^ (j + 1 + l) * d (j + 1 + l)) / s ^ l := by
      rw [e1, ← e2, e3, zero_add]; field_simp; ring
    have r2 : |(∑' j, s ^ (j + 1 + l) * d (j + 1 + l)) / s ^ l| ≤ s * B := by
      rw [abs_div, abs_of_pos (pow_pos s0 l), div_le_iff₀ (pow_pos s0 l)]; linarith
    change |d l| < ε
    rw [key]
    have t := abs_sub (((∑' j, s ^ j * G n j) - (∑' j, s ^ j * g j) - ∑ j ∈ range l, s ^ j * d j) / s ^ l)
      ((∑' j, s ^ (j + 1 + l) * d (j + 1 + l)) / s ^ l)
    linarith
  -- the sizes converge, so the distance does
  have pr : Tendsto (fun n => ∑' l, σ ^ l * max (g l - G n l) 0) atTop (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun l => σ ^ l * g l) (sm g0 hg σ σ0.le le_rfl) (fun l => ?_)
      (Eventually.of_forall fun n l => ?_)
    · have := ((coef l).neg.max (tendsto_const_nhds (x := (0 : ℝ)))).const_mul (σ ^ l)
      rw [neg_zero, max_self, mul_zero] at this
      exact this.congr fun n => by rw [neg_sub]
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (max_le (by linarith [G0 n l]) (g0 l)) (by positivity)
  rw [tsum_zero] at pr
  have tot := (lim σ σ0.le le_rfl).sub_const (∑' l, σ ^ l * g l)
  rw [sub_self] at tot
  have all := tot.add (pr.const_mul 2)
  rw [mul_zero, add_zero] at all
  refine all.congr fun n => ?_
  have sG := sm (G0 n) (hG n) σ σ0.le le_rfl
  have sg := sm g0 hg σ σ0.le le_rfl
  have sp : Summable fun l => σ ^ l * max (g l - G n l) 0 :=
    Summable.of_nonneg_of_le (fun l => by positivity)
      (fun l => mul_le_mul_of_nonneg_left (max_le (by linarith [G0 n l]) (g0 l)) (by positivity)) sg
  unfold nr
  rw [← sG.tsum_sub sg, ← tsum_mul_left, ← (sG.sub sg).tsum_add (sp.mul_left 2)]
  congr 1; funext l
  change σ ^ l * G n l - σ ^ l * g l + 2 * (σ ^ l * max (g l - G n l) 0) = σ ^ l * |G n l - g l|
  rcases le_total (g l) (G n l) with h | h
  · rw [max_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring
  · rw [max_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring

end Dyson.Ord

end

/-! ## 48. NEW. Magnets that are almost critical -/

section

/-! ### Magnets that are almost critical, at every late level -/

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson.Num

section
variable {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) {g : ℕ → ℝ} (ig : (frame h0 h).In g) (hg : step κ g = g)
  {k : ℕ} [Nonempty (Fin k)] (a : Fin k → ℝ) (τ : Fin k ≃ Fin k) (ht : ∀ i, a (τ i) = -a i) {βc : ℝ} (hβ : 0 < βc) {n₁ : ℕ}
  (hcl : ∀ n, nr (pw σ) (hh κ a βc (n₁ + n) - g) ≤ 0.0000005)

theorem vv_one : 1.113 ≤ vv 1 := by
  have k1 : 1113 * ONE ≤ cf vN 1 * 1000 := by decide +kernel
  have k2 : (1113 : ℝ) * ONE ≤ cf vN 1 * 1000 := by exact_mod_cast k1
  unfold vv; rw [le_div_iff₀ O]; linarith

theorem uu_one : uu 1 = 6.8112 := by
  have : wtN 1 = 396 := by decide +kernel
  unfold uu; rw [this]; norm_num

set_option maxHeartbeats 1600000 in
include h0 h ig hg ht hβ hcl in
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
  obtain ⟨n₀, t₂, c₁, c₂, t20, t21, c10, -, ent⟩ := entry R S a τ ht hβ hcl'
  obtain ⟨t₃, t30, t31, lst⟩ := last R S a τ ht hβ hcl' 0
  obtain ⟨t₄, t40, t41, sty⟩ := stay_in S a τ ht hβ hcl' n₀
  obtain ⟨C, C0, hC⟩ := diff_up_all (F := F) a τ ht (2 * βc) n₁ n₀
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
      have e := hh_step a τ ht F b0.le (n₁ + j)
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
    have m := hh_mono h0 a τ ht b0.le p1.le (n₁ + j)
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
      (fun j _ => hh_step a τ ht F hi0.le _) (fun j _ => hh_step a τ ht F b2.le _) hc m le_rfl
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
      rw [← hh_step a τ ht F hi0.le, ← hh_step a τ ht F b2.le] at c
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
end Dyson.Num

end

/-! ## 49. NEW. A magnet between two known magnets -/

section

/-! ### A magnet between two known magnets -/

open Finset Filter Topology MeasureTheory
open scoped BigOperators Nat

namespace Dyson.Ord
open Num (frame rates σ hσ hs bb hh_good hh_zero hh_nonneg)

section
variable {κ : ℝ} (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) {W : ℕ → ℝ} {γ : ℝ}
include h0 h

theorem cold_first {k : ℕ} (a : Fin k → ℝ) {βc : ℝ} (T : Transition κ a W γ βc) (h1 : 0 < βc) {β : ℝ} (hb : βc < β) :
    Tendsto (fun n => hh κ a β n 1) atTop atTop := by
  obtain ⟨M, M0, -, hM⟩ := T.2.2.2.1 β hb
  have κl := Num.κ_ge h0 h
  have g : Tendsto (fun n : ℕ => (4 * κ) ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by linarith)
  have b0 : 0 < β := h1.trans hb
  refine ((g.atTop_mul_pos (pow_pos M0 2) hM).const_mul_atTop (by positivity : 0 < β / 2)).congr fun n => ?_
  have e := hh_one κ a β n
  rw [Num.per_atom, show (4 * κ) ^ n = 2 ^ n * 2 ^ n * κ ^ n by rw [← mul_pow, ← mul_pow]; norm_num, one_div, inv_pow]
  have p : (0 : ℝ) < 2 ^ n := by positivity
  rw [show hh κ a β n 1 = (2 * hh κ a β n 1) / 2 by ring, e]
  field_simp

theorem warm_first {k : ℕ} (a : Fin k → ℝ) {βc : ℝ} (T : Transition κ a W γ βc) {β : ℝ} (b0 : 0 < β) (hb : β < βc) :
    Tendsto (fun n => hh κ a β n 1) atTop (𝓝 0) := by
  obtain ⟨⟨χ, hχ⟩, -⟩ := T.2.1 β b0 hb
  have κu := Num.κ_le h0 h
  have g : Tendsto (fun n : ℕ => (2 * κ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by linarith)
  have t := (g.mul hχ).const_mul (β / 2)
  rw [zero_mul, mul_zero] at t
  refine t.congr fun n => ?_
  have e := hh_one κ a β n
  have p : (0 : ℝ) < 2 ^ n := by positivity
  rw [show hh κ a β n 1 = (2 * hh κ a β n 1) / 2 by ring, e, mul_pow]
  field_simp

variable {bI bk : ℝ} (hI : 0 < bI) (TI : Transition κ ![1, -1] W γ bI) (inI : ∀ n, (frame h0 h).In (hh κ ![1, -1] bI (58 + n)))
  (hk : 0 < bk) (Tk : Transition κ Big.wide W γ bk) (ink : ∀ n, (frame h0 h).In (hh κ Big.wide bk (73 + n)))
  {k : ℕ} [Nonempty (Fin k)] (a : Fin k → ℝ) (τ : Fin k ≃ Fin k) (ht : ∀ i, a (τ i) = -a i)

omit h0 h in
theorem ising_flip : ∀ i, (![1, -1] : Fin 2 → ℝ) (Num.rev 2 i) = -(![1, -1] : Fin 2 → ℝ) i := by
  intro i; fin_cases i <;> simp [Num.rev]

omit h
include hI ht in
/-- larger first moment than the critical magnet with the spins 1, -1: colder than one of its cold phases -/
theorem above {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : hh κ ![1, -1] bI n 1 < hh κ a β n 1) :
    ∃ b > bI, ∀ m, hh κ ![1, -1] b (n + m) 1 ≤ hh κ a β (n + m) 1 := by
  have ev := ((hh_continuous κ (![1, -1] : Fin 2 → ℝ) n 1).tendsto bI).eventually (gt_mem_nhds hn)
  obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff.1 ev
  have b0 : 0 < bI + ε / 2 := by linarith
  have h1 : hh κ ![1, -1] (bI + ε / 2) n 1 < hh κ a β n 1 := he (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
  have hump := hump_all ![1, -1] a (Num.rev 2) ising_flip τ ht h0 b0.le hβ.le (hump_ising κ a hβ.le b0) n
  have r := rise_of_hump h0.le b0.le hβ.le ![1, -1] a n n hump h1
  exact ⟨bI + ε / 2, by linarith, fun m => first_of_rise h0.le b0.le hβ.le ![1, -1] a (n + m) (n + m)
    (rise_all a ![1, -1] τ ht (Num.rev 2) ising_flip h0 hβ.le b0.le r m)⟩

include hk ht in
/-- smaller first moment than the critical wide magnet: warmer than one of its warm phases -/
theorem below {β b₀ : ℝ} (hβ : 0 < β) (hb₀ : b₀ < bk) (hm : ∀ i, β * a i ^ 2 ≤ b₀) {n : ℕ}
    (hn : hh κ a β n 1 < hh κ Big.wide bk n 1) :
    ∃ b, 0 < b ∧ b < bk ∧ ∀ m, hh κ a β (n + m) 1 ≤ hh κ Big.wide b (n + m) 1 := by
  have ev := ((hh_continuous κ Big.wide n 1).tendsto bk).eventually (lt_mem_nhds hn)
  obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff.1 ev
  set d := min (ε / 2) (min (bk - b₀) (bk / 2)) with hd
  have d0 : 0 < d := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have d1 : d ≤ ε / 2 := min_le_left _ _
  have d2 : d ≤ bk - b₀ := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : d ≤ bk / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have b0 : 0 < bk - d := by linarith
  have h1 : hh κ a β n 1 < hh κ Big.wide (bk - d) n 1 := he (by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos d0]; linarith)
  have hump := hump_all a Big.wide τ ht (Num.rev 22) Big.wide_flip h0 hβ.le b0.le
    (hump_wide κ a hβ.le b0 fun i => (hm i).trans (by linarith)) n
  have r := rise_of_hump h0.le hβ.le b0.le a Big.wide n n hump h1
  exact ⟨bk - d, b0, by linarith, fun m => first_of_rise h0.le hβ.le b0.le a Big.wide (n + m) (n + m)
    (rise_all Big.wide a (Num.rev 22) Big.wide_flip τ ht h0 b0.le hβ.le r m)⟩

include h hI TI hk Tk ht in
/-- **There is a temperature at which the first moments lie between those of the two critical magnets on every level.** -/
theorem exists_between_first {βl βh : ℝ} (l0 : 0 < βl) (lh : βl ≤ βh) (hm : ∀ i, βh * a i ^ 2 ≤ bk)
    (hl : ∃ n, hh κ a βl n 1 < hh κ Big.wide bk n 1) (hu : ∀ n, hh κ Big.wide bk n 1 ≤ hh κ a βh n 1) :
    ∃ βc, βl ≤ βc ∧ βc ≤ βh ∧ ∀ n, hh κ Big.wide bk n 1 ≤ hh κ a βc n 1 ∧ hh κ a βc n 1 ≤ hh κ ![1, -1] bI n 1 := by
  by_contra! hno
  let Wa : Set ℝ := ⋃ n : ℕ, {β | hh κ a β n 1 < hh κ Big.wide bk n 1}
  let Co : Set ℝ := ⋃ n : ℕ, {β | hh κ ![1, -1] bI n 1 < hh κ a β n 1}
  have oW : IsOpen Wa := isOpen_iUnion fun n => isOpen_lt (hh_continuous κ a n 1) continuous_const
  have oC : IsOpen Co := isOpen_iUnion fun n => isOpen_lt continuous_const (hh_continuous κ a n 1)
  have cov : Set.Icc βl βh ⊆ Wa ∪ Co := by
    intro β hβ
    obtain ⟨n, hn⟩ := hno β hβ.1 hβ.2
    rcases lt_or_ge (hh κ a β n 1) (hh κ Big.wide bk n 1) with c | c
    · exact Or.inl (Set.mem_iUnion.2 ⟨n, c⟩)
    · exact Or.inr (Set.mem_iUnion.2 ⟨n, hn c⟩)
  have hW : βh ∉ Wa := fun hh' => by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hh'
    exact absurd hn (not_lt.2 (hu n))
  have hC : βh ∈ Co := (cov ⟨lh, le_rfl⟩).resolve_left hW
  obtain ⟨n₀, hn₀⟩ := hl
  obtain ⟨β, hβ, hβW, hβC⟩ := isPreconnected_Icc Wa Co oW oC cov ⟨βl, ⟨le_rfl, lh⟩, Set.mem_iUnion.2 ⟨n₀, hn₀⟩⟩ ⟨βh, ⟨lh, le_rfl⟩, hC⟩
  have b0 : 0 < β := l0.trans_le hβ.1
  have bh : 0 < βh := l0.trans_le lh
  have lt : β < βh := lt_of_le_of_ne hβ.2 fun e => hW (e ▸ hβW)
  obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.1 hβW
  obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.1 hβC
  obtain ⟨b, bp, bb', wm⟩ := below h0 hk a τ ht b0 (b₀ := β / βh * bk)
    (by rw [div_mul_eq_mul_div, div_lt_iff₀ bh]; nlinarith) (fun i => by
      have := mul_le_mul_of_nonneg_left (hm i) (div_nonneg b0.le bh.le)
      calc β * a i ^ 2 = β / βh * (βh * a i ^ 2) := by field_simp
        _ ≤ _ := this) hn₁
  obtain ⟨b', bb'', cd⟩ := above h0 hI a τ ht b0 hn₂
  have e1 := (warm_first h0 h Big.wide Tk bp bb').eventually_lt_const one_pos
  have e2 := (cold_first h0 h ![1, -1] TI hI bb'').eventually_gt_atTop 1
  obtain ⟨N, hN⟩ := (e1.and e2).exists_forall_of_atTop
  obtain ⟨s1, s2⟩ := hN (N + n₁ + n₂) (by omega)
  have w := wm (N + n₂); have c := cd (N + n₁)
  rw [show n₁ + (N + n₂) = N + n₁ + n₂ by omega] at w
  rw [show n₂ + (N + n₁) = N + n₁ + n₂ by omega] at c
  linarith

include h hI TI inI hk ink ht in
/-- **Such a magnet reaches the region and stays there.** -/
theorem into_region {βc : ℝ} (hβ : 0 < βc) (hm : ∀ i, βc * a i ^ 2 ≤ bk)
    (hs' : ∀ n, hh κ Big.wide bk n 1 ≤ hh κ a βc n 1 ∧ hh κ a βc n 1 ≤ hh κ ![1, -1] bI n 1) :
    ∃ N₀, ∀ n, (frame h0 h).In (hh κ a βc (N₀ + n)) := by
  have sI : ∀ n, hh κ ![1, -1] bI (58 + (n + 1)) = step κ (hh κ ![1, -1] bI (58 + n)) := fun n =>
    hh_succ h0 hσ (hs h0 h) _ (Num.rev 2) ising_flip hI.le (58 + n)
  have sk : ∀ n, hh κ Big.wide bk (73 + (n + 1)) = step κ (hh κ Big.wide bk (73 + n)) := fun n =>
    hh_succ h0 hσ (hs h0 h) _ (Num.rev 22) Big.wide_flip hk.le (73 + n)
  obtain ⟨g, ig, hg⟩ := Frame.fixed (rates h0 h) (b := fun n => hh κ ![1, -1] bI (58 + n)) inI sI
  have cI := Frame.to_fixed (rates h0 h) ig hg (b := fun n => hh κ ![1, -1] bI (58 + n)) inI sI
  have ck := Frame.to_fixed (rates h0 h) ig hg (b := fun n => hh κ Big.wide bk (73 + n)) ink sk
  have z := geom_zero (q := (0.985 : ℝ)) (by norm_num) (by norm_num) (rates h0 h).C
  have dI : Tendsto (fun n => nr (pw σ) (hh κ ![1, -1] bI n - g)) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 58]
    refine squeeze_zero (fun n => nr_nonneg (pw_pos hσ)) (fun n => ?_) z
    rw [add_comm n 58]; exact cI n
  have dk : Tendsto (fun n => nr (pw σ) (hh κ Big.wide bk n - g)) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 73]
    refine squeeze_zero (fun n => nr_nonneg (pw_pos hσ)) (fun n => ?_) z
    rw [add_comm n 73]; exact ck n
  obtain ⟨n₁, hn₁⟩ := ((dI.eventually_le_const (show (0 : ℝ) < 0.0000005 by norm_num)).and
    (dk.eventually_le_const (show (0 : ℝ) < 0.0000005 by norm_num))).exists_forall_of_atTop
  have gI := fun n => hh_good h0 (![1, -1] : Fin 2 → ℝ) hI.le n
  have gk := fun n => hh_good h0 Big.wide hk.le n
  have ga := fun n => hh_good h0 a hβ.le n
  have g0 : ∀ l, 0 ≤ g l := by
    intro l
    refine ge_of_tendsto' (f := fun n => hh κ ![1, -1] bI n l) (x := atTop) ?_ fun n => hh_nonneg h0 _ hI.le n l
    have : Tendsto (fun n => hh κ ![1, -1] bI n l - g l) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) dI
      have c := coord (pw_pos hσ) ((gI n).sub (pw_pos hσ) ig.1) l
      have : 1 ≤ pw σ l := by unfold pw; exact one_le_pow₀ hσ
      exact (le_mul_of_one_le_left (abs_nonneg _) this).trans c
    simpa using this.add_const (g l)
  -- the generating functions of the magnet lie between two others that are close to the limit
  have close : ∀ x, 0 < x → x ≤ 0.000001 → ∀ᶠ n in atTop, ∀ s, 0 ≤ s → s ≤ σ →
      |(∑' l, s ^ l * hh κ a βc n l) - ∑' l, s ^ l * g l| ≤ 18 * x := by
    intro x x0 x1
    obtain ⟨N1, H1⟩ := Num.approach h0 h ig hg ![1, -1] (Num.rev 2) ising_flip hI (n₁ := n₁)
      (fun n => (hn₁ _ (Nat.le_add_right _ _)).1) (lo := fun t => bI - t) (hi := fun _ => bI)
      (continuous_const.sub continuous_id) continuous_const (sub_zero _) rfl
      (fun t t0 => ⟨by linarith, Or.inr rfl, by ring⟩) x0 x1
    obtain ⟨N2, H2⟩ := Num.approach h0 h ig hg Big.wide (Num.rev 22) Big.wide_flip hk (n₁ := n₁)
      (fun n => (hn₁ _ (Nat.le_add_right _ _)).2) (lo := fun _ => bk) (hi := fun t => bk + t)
      continuous_const (continuous_const.add continuous_id) rfl (add_zero _)
      (fun t t0 => ⟨by linarith, Or.inl rfl, by ring⟩) x0 x1
    filter_upwards [eventually_ge_atTop (n₁ + N1), eventually_ge_atTop (n₁ + N2),
      dI.eventually_le_const (show (0 : ℝ) < x / 8 by linarith),
      dk.eventually_le_const (show (0 : ℝ) < x / 8 by linarith)] with n n1 n2 e1 e2 s s0 s1
    obtain ⟨m1, rfl⟩ := Nat.exists_eq_add_of_le (show n₁ ≤ n by omega)
    obtain ⟨t, t0, tb, P1, P2⟩ := H1 m1 (by omega)
    obtain ⟨t', t0', tb', Q1, Q2⟩ := H2 m1 (by omega)
    have bl : 0 < bI - t := by linarith
    have bu : 0 < bk + t' := by linarith
    have one : ∀ {f : ℕ → ℝ}, Gd (pw σ) (f - g) → |f 1 - g 1| ≤ nr (pw σ) (f - g) := fun {f} gf => by
      have c := coord (pw_pos hσ) gf 1
      have : 1 ≤ pw σ 1 := by unfold pw; exact one_le_pow₀ hσ
      exact (le_mul_of_one_le_left (abs_nonneg _) this).trans c
    have a1 := abs_le.1 ((one ((gI (n₁ + m1)).sub (pw_pos hσ) ig.1)).trans e1)
    have a2 := abs_le.1 ((one ((gk (n₁ + m1)).sub (pw_pos hσ) ig.1)).trans e2)
    obtain ⟨w1, w2⟩ := hs' (n₁ + m1)
    -- the warm neighbour of the magnet with the spins 1, -1 lies below
    have r1 := rise_of_hump h0.le bl.le hβ.le ![1, -1] a (n₁ + m1) (n₁ + m1)
      (hump_all ![1, -1] a (Num.rev 2) ising_flip τ ht h0 bl.le hβ.le (hump_ising κ a hβ.le bl) (n₁ + m1)) (by linarith)
    -- the cold neighbour of the wide magnet lies above
    have r2 := rise_of_hump h0.le hβ.le bu.le a Big.wide (n₁ + m1) (n₁ + m1)
      (hump_all a Big.wide τ ht (Num.rev 22) Big.wide_flip h0 hβ.le bu.le
        (hump_wide κ a hβ.le bu fun i => (hm i).trans (by linarith)) (n₁ + m1)) (by linarith)
    have l1 := phi_le h0.le bl.le hβ.le ![1, -1] a (n₁ + m1) r1 s0
    have l2 := phi_le h0.le hβ.le bu.le a Big.wide (n₁ + m1) r2 s0
    -- the distance of the two neighbours from the limit
    have dist : ∀ {f : ℕ → ℝ}, Gd (pw σ) f → (∀ l, 0 ≤ f l) → |(∑' l, s ^ l * f l) - ∑' l, s ^ l * g l| ≤ nr (pw σ) (f - g) := by
      intro f gf f0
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
    have gP := hh_good h0 (![1, -1] : Fin 2 → ℝ) bl.le (n₁ + m1)
    have gQ := hh_good h0 Big.wide bu.le (n₁ + m1)
    have d1 := dist gP (hh_nonneg h0 _ bl.le _)
    have d2 := dist gQ (hh_nonneg h0 _ bu.le _)
    have u1 : nr (pw σ) (hh κ ![1, -1] (bI - t) (n₁ + m1) - g) ≤ 17 * x + x / 8 := by
      have t5 := nr_add_le (pw_pos hσ) (gP.sub (pw_pos hσ) (gI (n₁ + m1))) ((gI (n₁ + m1)).sub (pw_pos hσ) ig.1)
      have t6 := nr_sub_comm (pw σ) (hh κ ![1, -1] (bI - t) (n₁ + m1)) (hh κ ![1, -1] bI (n₁ + m1))
      rw [sub_add_sub_cancel] at t5
      linarith
    have u2 : nr (pw σ) (hh κ Big.wide (bk + t') (n₁ + m1) - g) ≤ 17 * x + x / 8 := by
      have t := nr_add_le (pw_pos hσ) (gQ.sub (pw_pos hσ) (gk (n₁ + m1))) ((gk (n₁ + m1)).sub (pw_pos hσ) ig.1)
      rw [sub_add_sub_cancel] at t
      linarith
    have v1 := abs_le.1 (d1.trans u1); have v2 := abs_le.1 (d2.trans u2)
    exact abs_le.2 ⟨by linarith [v1.1], by linarith [v2.2]⟩
  have lim : ∀ s, 0 ≤ s → s ≤ σ → Tendsto (fun n => ∑' l, s ^ l * hh κ a βc n l) atTop (𝓝 (∑' l, s ^ l * g l)) := by
    intro s s0 s1
    rw [Metric.tendsto_atTop']
    intro ε e0
    have m0 : 0 < min 0.000001 (ε / 36) := lt_min (by norm_num) (by linarith)
    obtain ⟨N, hN⟩ := (close _ m0 (min_le_left _ _)).exists_forall_of_atTop
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have := hN n hn.le s s0 s1
    have : min 0.000001 (ε / 36) ≤ ε / 36 := min_le_right _ _
    linarith
  have fin := scheffe hσ (fun n => hh_nonneg h0 a hβ.le n) g0 ga ig.1 lim
  obtain ⟨N₀, hN₀⟩ := (fin.eventually_le_const (show (0 : ℝ) < 0.000001 by norm_num)).exists_forall_of_atTop
  exact ⟨N₀, fun n => (Num.near_in h0 h ig hg (ga _) (hh_zero a βc _) (hN₀ _ (Nat.le_add_right _ _))).1⟩

end
end Dyson.Ord

end

/-! ## 50. NEW. The theorems -/

section

/-! ### The class -/

open Finset Filter Topology
open scoped BigOperators Nat

namespace Dyson.Ord
open Num (frame σ hσ hs)

/-- Few zeros and all other spins of the same size: colder than the wide magnet at the same temperature. -/
theorem rise_wide {ι : Type} [Fintype ι] [Nonempty ι] (κ : ℝ) (a : ι → ℝ) {β A : ℝ} (hβ : 0 < β) (hA : 0 < A)
    (hv : ∀ i, a i = 0 ∨ a i ^ 2 = A) (hm : Fintype.card ι * A ≤ 11 * ∑ i, a i ^ 2) :
    RiseOn (Ps κ a β 0) (Ps κ Big.wide (β * A) 0) := by
  have hb : 0 < β * A := by positivity
  have wd : ∀ l : ℕ, l ≠ 0 → at0 Big.wide (β * A) l = 2 * (β * A) ^ l := wide_atom _
  have ad : ∀ l : ℕ, l ≠ 0 → at0 a β l * A = (∑ i, a i ^ 2) * (β * A) ^ l := by
    intro l hl
    unfold at0; rw [sum_mul, sum_mul]; refine sum_congr rfl fun i _ => ?_
    rcases hv i with e | e
    · rw [e]; simp [hl]
    · rw [e]; ring
  have S0 : 0 ≤ ∑ i, a i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  refine Rise.series (A := at0 a β) (B := at0 Big.wide (β * A)) ?_ (fun l => ?_) (w := fun l => 1 / (2 * l)!)
    (fun l => by positivity) (fun t _ => Ps_pos _ 0 t) (fun t _ => lev0 κ a hβ.le t) (fun t _ => lev0 κ _ hb.le t)
  · intro i j ij
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [Nat.le_zero.1 ij]
    have pj : 0 < (β * A) ^ j := by positivity
    refine le_of_mul_le_mul_right ?_ hA
    rw [wd j hj.ne', mul_right_comm (at0 a β j), ad j hj.ne']
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [at0_zero, at0_zero, Fintype.card_fin]
      have := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 2 * (β * A) ^ j)
      push_cast; nlinarith
    · rw [wd i hi.ne', mul_right_comm (at0 a β i), ad i hi.ne']
      exact le_of_eq (by ring)
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [at0_zero, Fintype.card_fin]; norm_num
    · rw [wd l hl.ne']; positivity

end Dyson.Ord

namespace Dyson
open Num Dyson.Ord

/-- **Universality for a whole class of magnets.** Dyson's hierarchical magnet in dimension three: a block of `2 ^ k` atoms with
the total spin `s` lowers the energy by `κ ^ k / 2 * s ^ 2`, with `κ = 2 ^ (-5 / 3)`. There is one limit law `W`, which is no
Gaussian law, and one exponent `γ`, such that EVERY magnet with the following properties has a phase transition with this `W` and
this `γ`: the spins `a 0, …, a (m - 1)` of one atom are any real numbers, not all zero, that contain with every number its negative,
and either the largest square is at most three times the mean square, or all spins that are not zero have the same size and at least
one spin in eleven is not zero. The critical inverse temperature lies between `1.179 / L`, where `L` is the largest square, and
`1.1791` divided by the mean square. -/
theorem universality_class (κ : ℝ) (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) :
    ∃ (W : ℕ → ℝ) (γ : ℝ), (0.716 < W 1 ∧ W 1 < 0.719 ∧ 2.49 * W 1 ^ 2 < W 2 ∧ W 2 < 2.51 * W 1 ^ 2)
      ∧ (1.299140729 < γ ∧ γ < 1.299140731)
      ∧ ∀ (m : ℕ) (a : Fin m → ℝ), (∃ τ : Fin m ≃ Fin m, ∀ i, a (τ i) = -a i) → (∃ i, a i ≠ 0) →
        ((∀ j, m * a j ^ 2 ≤ 3 * ∑ i, a i ^ 2) ∨ ∃ A, (∀ i, a i = 0 ∨ a i ^ 2 = A) ∧ m * A ≤ 11 * ∑ i, a i ^ 2) →
        ∃ β, 0 < β ∧ (∀ L, (∀ i, a i ^ 2 ≤ L) → 1.179 ≤ β * L) ∧ β * ∑ i, a i ^ 2 ≤ 1.1791 * m ∧ Transition κ a W γ β := by
  obtain ⟨W, γ, hW, hγ, ⟨bI, bI1, bI2, inI⟩, all⟩ := reference h0 h
  obtain ⟨bk, bk1, bk2, ink⟩ := Big.wide_critical h0 h
  have hI : 0 < bI := by linarith
  have hk : 0 < bk := by linarith
  have TI := all (by norm_num) ![1, -1] (rev 2) ising_flip hI 58 inI
  have Tk := all (by norm_num) Big.wide (rev 22) Big.wide_flip hk 73 ink
  refine ⟨W, γ, hW, hγ, fun m a hτ hne hcl => ?_⟩
  obtain ⟨τ, ht⟩ := hτ
  obtain ⟨i₀, hi₀⟩ := hne
  have hm : 0 < m := i₀.pos
  have : Nonempty (Fin m) := ⟨i₀⟩
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  -- the largest square
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun i => a i ^ 2) ⟨i₀, mem_univ i₀⟩
  set L := a j ^ 2 with hL
  have mx : ∀ i, a i ^ 2 ≤ L := fun i => hj i (mem_univ i)
  have L0 : 0 < L := lt_of_lt_of_le (by positivity) (mx i₀)
  set S := ∑ i, a i ^ 2 with hS
  have S0 : 0 < S := lt_of_lt_of_le L0 (single_le_sum (f := fun i => a i ^ 2) (fun i _ => sq_nonneg _) (mem_univ j))
  have p1 : ∀ n, 0 < hh κ ![1, -1] bI n 1 := by
    intro n
    have e := hh_one κ (![1, -1] : Fin 2 → ℝ) bI n
    have u : Monotone fun n => mean κ (![1, -1] : Fin 2 → ℝ) bI n (fun x => spin ![1, -1] n x ^ 2) := monotone_nat_of_le_succ fun n => by
      have d := mean_sq_double (![1, -1] : Fin 2 → ℝ) h0.le hI.le n (κ := κ) (β := bI)
      have : 0 ≤ mean κ (![1, -1] : Fin 2 → ℝ) bI n (fun x => spin ![1, -1] n x ^ 2) := by unfold mean; positivity
      linarith
    have z : (0 : ℝ) < mean κ (![1, -1] : Fin 2 → ℝ) bI 0 (fun x => spin ![1, -1] 0 x ^ 2) := by
      unfold mean
      change (0 : ℝ) < (∑ x : Fin 2, Real.exp (bI * 0) * (![1, -1] : Fin 2 → ℝ) x ^ 2) / ∑ x : Fin 2, Real.exp (bI * 0)
      simp [Fin.sum_univ_two]
    have := z.trans_le (u (Nat.zero_le n))
    have : 0 < bI * κ ^ n * mean κ (![1, -1] : Fin 2 → ℝ) bI n (fun x => spin ![1, -1] n x ^ 2) := by positivity
    linarith
  -- the two critical magnets are in order
  have order : ∀ n, hh κ Big.wide bk n 1 ≤ hh κ ![1, -1] bI n 1 := by
    intro n
    by_contra! hc
    obtain ⟨b, b1, hb⟩ := above h0 hI Big.wide (rev 22) Big.wide_flip hk hc
    have e := (cold_first h0 h ![1, -1] TI hI b1).eventually_gt_atTop 1
    obtain ⟨N, hN⟩ := e.exists_forall_of_atTop
    have c1 := hN (n + (N + 73)) (by omega)
    have c2 := hb (N + 73)
    have c3 := (ink (n + N)).near
    have c4 := coord (pw_pos hσ) (ink (n + N)).sub_good 1
    have c5 : |hh κ Big.wide bk (73 + (n + N)) 1 - bb 1| ≤ 0.00045663 := by
      have : (1 : ℝ) ≤ pw σ 1 := by unfold pw; exact one_le_pow₀ hσ
      exact ((le_mul_of_one_le_left (abs_nonneg _) this).trans c4).trans c3
    have c6 : bb 1 ≤ 0.36 := by
      have k1 : cf bbN 1 * 100 ≤ 36 * ONE := by decide +kernel
      have k2 : (cf bbN 1 : ℝ) * 100 ≤ 36 * ONE := by exact_mod_cast k1
      unfold bb; rw [div_le_iff₀ O]; linarith
    rw [show 73 + (n + N) = n + (N + 73) by omega] at c5
    have := (abs_le.1 c5).2
    norm_num at this c6; linarith
  -- a cold temperature
  set βh := bk / L with hβh
  have bh0 : 0 < βh := div_pos hk L0
  have hmh : ∀ i, βh * a i ^ 2 ≤ bk := fun i => by
    calc βh * a i ^ 2 ≤ βh * L := mul_le_mul_of_nonneg_left (mx i) bh0.le
      _ = bk := div_mul_cancel₀ _ L0.ne'
  have hu : ∀ n, hh κ Big.wide bk n 1 ≤ hh κ a βh n 1 := by
    intro n
    rcases hcl with h3 | ⟨A, hA, h11⟩
    · have b3 : 0 < bk / 3 := by linarith
      have r := rise_ising κ a bh0.le b3 (by
        rw [Fintype.card_fin, hβh, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) L0]
        have := mul_le_mul_of_nonneg_left (h3 j) hk.le
        nlinarith)
      have f := first_of_rise h0.le b3.le bh0.le ![1, -1] a (0 + n) (0 + n)
        (rise_all a ![1, -1] τ ht (rev 2) ising_flip h0 bh0.le b3.le r n)
      rw [zero_add] at f
      exact (order n).trans ((hh_mono h0 _ (rev 2) ising_flip hI.le (by linarith) n 1).trans f)
    · have hAL : A = L := by
        have : a j ^ 2 = A := (hA j).resolve_left fun e => by rw [hL, e] at L0; simp at L0
        rw [← this]
      have r := rise_wide κ a bh0 (hAL ▸ L0 : 0 < A) hA (by rw [Fintype.card_fin]; exact h11)
      have eb : βh * A = bk := by rw [hAL]; exact div_mul_cancel₀ _ L0.ne'
      rw [eb] at r
      have f := first_of_rise h0.le hk.le bh0.le Big.wide a (0 + n) (0 + n)
        (rise_all a Big.wide τ ht (rev 22) Big.wide_flip h0 bh0.le hk.le r n)
      rwa [zero_add] at f
  -- small spins make a warm magnet
  have warm : ∀ β b : ℝ, 0 < β → 0 < b → b < bI → (∀ i, β * a i ^ 2 ≤ b) → ∃ n, hh κ a β n 1 < hh κ Big.wide bk n 1 := by
    intro β b β0 b0 b1 hb
    have r := ising_rise κ a β0.le b0 hb (mul_pos β0 S0)
    have e := (warm_first h0 h ![1, -1] TI b0 b1).eventually_lt_const (show (0 : ℝ) < 0.35 by norm_num)
    obtain ⟨N, hN⟩ := e.exists_forall_of_atTop
    refine ⟨73 + N, ?_⟩
    have f := first_of_rise h0.le β0.le b0.le a ![1, -1] (0 + (73 + N)) (0 + (73 + N))
      (rise_all ![1, -1] a (rev 2) ising_flip τ ht h0 b0.le β0.le r (73 + N))
    rw [zero_add] at f
    have c1 := hN (73 + N) (by omega)
    have c2 := first h0 h (ink N)
    linarith
  obtain ⟨β, l1, l2, l3⟩ := exists_between_first h0 h hI TI hk Tk a τ ht (βl := bI / 2 / L) (βh := βh)
    (by positivity) (div_le_div_of_nonneg_right (by linarith) L0.le) hmh
    (warm (bI / 2 / L) (bI / 2) (by positivity) (by linarith) (by linarith) fun i => by
      calc bI / 2 / L * a i ^ 2 ≤ bI / 2 / L * L := mul_le_mul_of_nonneg_left (mx i) (by positivity)
        _ = bI / 2 := div_mul_cancel₀ _ L0.ne') hu
  have β0 : 0 < β := lt_of_lt_of_le (by positivity) l1
  have hmβ : ∀ i, β * a i ^ 2 ≤ bk := fun i => (mul_le_mul_of_nonneg_right l2 (sq_nonneg (a i))).trans (hmh i)
  obtain ⟨N₀, hN₀⟩ := into_region h0 h hI TI inI hk ink a τ ht β0 hmβ l3
  refine ⟨β, β0, fun L' hL' => ?_, ?_, all hm a τ ht β0 N₀ hN₀⟩
  · by_contra! hc
    have LL : L ≤ L' := hL' j
    have L'0 : 0 < L' := L0.trans_le LL
    obtain ⟨n, hn⟩ := warm β (β * L') β0 (by positivity) (by linarith) fun i => mul_le_mul_of_nonneg_left (hL' i) β0.le
    exact absurd hn (not_lt.2 (l3 n).1)
  · by_contra! hc
    set b := β * S / m with hb
    have b1 : bI < b := by rw [hb, lt_div_iff₀ m0]; nlinarith
    have b0 : 0 < b := hI.trans b1
    have r := rise_ising κ a β0.le b0 (by rw [Fintype.card_fin, hb, div_mul_cancel₀ _ m0.ne'])
    have f := first_of_rise h0.le b0.le β0.le ![1, -1] a 0 0 r
    have q := hh_ratio (![1, -1] : Fin 2 → ℝ) (rev 2) ising_flip h0 hI b1.le 0
    have := p1 0
    have t := (f.trans (l3 0).2)
    nlinarith

/-- the sum of the squares of the spins `N, N - 2, …, -N` -/
theorem spin_squares (N : ℕ) : 3 * ∑ i : Fin (N + 1), ((N : ℝ) - 2 * i) ^ 2 = (N : ℝ) * (N + 1) * (N + 2) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ((N : ℝ) - 2 * i) ^ 2) (N + 1)]
  have key : ∀ m : ℕ, ∀ x : ℝ, 3 * ∑ i ∈ range m, (x - 2 * i) ^ 2 = m * (3 * x ^ 2 - 6 * x * (m - 1) + 2 * (m - 1) * (2 * m - 1)) := by
    intro m x
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
  rw [key]; push_cast; ring

/-- **All spins.** The atoms of the Ising magnet with the spin `N / 2` have the states `N, N - 2, …, -N`. For every `N ≥ 1` this
magnet has a phase transition, with the same limit law and the same exponent for all `N`. -/
theorem every_spin (κ : ℝ) (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) :
    ∃ (W : ℕ → ℝ) (γ : ℝ), (0.716 < W 1 ∧ W 1 < 0.719 ∧ 2.49 * W 1 ^ 2 < W 2 ∧ W 2 < 2.51 * W 1 ^ 2)
      ∧ (1.299140729 < γ ∧ γ < 1.299140731)
      ∧ ∀ N : ℕ, 1 ≤ N → ∃ β : ℝ, 1.179 ≤ β * (N : ℝ) ^ 2 ∧ β * ((N : ℝ) * (N + 2)) ≤ 3.5373
        ∧ Transition κ (fun i : Fin (N + 1) => (N : ℝ) - 2 * i) W γ β := by
  obtain ⟨W, γ, hW, hγ, all⟩ := universality_class κ h0 h
  refine ⟨W, γ, hW, hγ, fun N hN => ?_⟩
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have sq := spin_squares N
  have le : ∀ i : Fin (N + 1), ((N : ℝ) - 2 * i) ^ 2 ≤ (N : ℝ) ^ 2 := fun i => by
    have i1 : (i : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 i.isLt
    have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    nlinarith
  obtain ⟨β, β0, b1, b2, T⟩ := all (N + 1) (fun i => (N : ℝ) - 2 * i) ⟨rev (N + 1), fun i => by
      have hv : ((rev (N + 1) i : Fin (N + 1)) : ℕ) = N - i := by unfold rev; rw [Fin.revPerm_apply, Fin.val_rev]; omega
      have i1 : (i : ℕ) ≤ N := Nat.lt_succ_iff.1 i.isLt
      change (N : ℝ) - 2 * ((rev (N + 1) i : Fin (N + 1)) : ℕ) = -((N : ℝ) - 2 * (i : ℕ))
      rw [hv, Nat.cast_sub i1]; ring⟩
    ⟨0, by simp; linarith⟩ (Or.inl fun j => by
      rw [sq]; push_cast
      have := mul_le_mul_of_nonneg_left (le j) (by positivity : (0 : ℝ) ≤ N + 1)
      nlinarith)
  refine ⟨β, b1 _ le, ?_, T⟩
  have n2 : (0 : ℝ) < N + 1 := by positivity
  have t : β * (3 * ∑ i : Fin (N + 1), ((N : ℝ) - 2 * i) ^ 2) ≤ 3 * (1.1791 * ((N + 1 : ℕ) : ℝ)) := by linarith
  rw [sq] at t; push_cast at t
  refine le_of_mul_le_mul_right ?_ n2
  linarith

/-- **A continuous family.** For every real number `x` the magnet with the spins `1, x, -x, -1` has a phase transition, with the same
limit law and the same exponent for all `x`. -/
theorem four_spins (κ : ℝ) (h0 : 0 < κ) (h : κ ^ 3 = 1 / 32) :
    ∃ (W : ℕ → ℝ) (γ : ℝ), (0.716 < W 1 ∧ W 1 < 0.719 ∧ 2.49 * W 1 ^ 2 < W 2 ∧ W 2 < 2.51 * W 1 ^ 2)
      ∧ (1.299140729 < γ ∧ γ < 1.299140731) ∧ ∀ x : ℝ, ∃ β > 0, Transition κ ![1, x, -x, -1] W γ β := by
  obtain ⟨W, γ, hW, hγ, all⟩ := universality_class κ h0 h
  refine ⟨W, γ, hW, hγ, fun x => ?_⟩
  obtain ⟨β, β0, -, -, T⟩ := all 4 ![1, x, -x, -1] ⟨rev 4, fun i => by fin_cases i <;> simp [rev]⟩ ⟨0, by simp⟩
    (Or.inl fun j => by
      simp only [Fin.sum_univ_four]
      fin_cases j <;> simp <;> nlinarith [sq_nonneg x])
  exact ⟨β, β0, T⟩

end Dyson


end

#print axioms Dyson.universality_class
#print axioms Dyson.every_spin
#print axioms Dyson.four_spins
#print axioms Dyson.kappa
